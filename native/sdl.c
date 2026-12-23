// The only native code. Lean supplies finished RGB24 rasters and stereo S16LE.
#include <lean/lean.h>
#include <SDL.h>

#ifdef __APPLE__
#include <stdlib.h>
// AppKit requires SDL's window and event loop on the original process thread.
// Set the Lean runtime switch before its generated entry point starts.
__attribute__((constructor)) static void cocoa_main_thread(void) {
    setenv("LEAN_MAIN_USE_THREAD", "0", 1);
}
#endif

static SDL_Window *window;
static SDL_Renderer *renderer;
static SDL_Texture *texture;
static SDL_AudioDeviceID device;
static uint32_t width, height, rate;
static uint32_t period_ms;
static uint64_t origin, reserve;
static int playing;

static lean_obj_res ok(int value) {
    return lean_io_result_mk_ok(lean_box(value));
}

static lean_obj_res error(void) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(SDL_GetError())));
}

static void shutdown_sdl(void) {
    if (device) SDL_CloseAudioDevice(device);
    if (texture) SDL_DestroyTexture(texture);
    if (renderer) SDL_DestroyRenderer(renderer);
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    device = 0;
    texture = NULL;
    renderer = NULL;
    window = NULL;
    width = height = playing = origin = 0;
}

LEAN_EXPORT lean_obj_res second_open(uint32_t hz, uint32_t reserve_pairs, uint8_t mute, uint8_t fullscreen) {
    rate = hz;
    reserve = 4ull * reserve_pairs;
    SDL_SetMainReady();
    SDL_SetHint(SDL_HINT_RENDER_SCALE_QUALITY, "nearest");
    if (SDL_Init(SDL_INIT_VIDEO | (mute ? 0 : SDL_INIT_AUDIO)) != 0) goto fail;
    uint32_t flags = SDL_WINDOW_RESIZABLE | SDL_WINDOW_ALLOW_HIGHDPI;
    if (fullscreen) flags |= SDL_WINDOW_FULLSCREEN_DESKTOP;
    window = SDL_CreateWindow("Second Reality  /  Lean", SDL_WINDOWPOS_CENTERED,
                              SDL_WINDOWPOS_CENTERED, 960, 720, flags);
    if (!window) goto fail;
    // The emulated beam is already in the picture. Avoid another tear
    // when the host swaps buffers. The audio and silent clocks still
    // advance at the demo rate even on a slower display.
    renderer = SDL_CreateRenderer(window, -1,
                                  SDL_RENDERER_ACCELERATED | SDL_RENDERER_PRESENTVSYNC);
    if (!renderer) renderer = SDL_CreateRenderer(window, -1, 0);
    if (!renderer) goto fail;
    if (!mute) {
        SDL_AudioSpec spec = {0};
        spec.freq = hz;
        spec.format = AUDIO_S16LSB;
        spec.channels = 2;
        spec.samples = 512;
        SDL_AudioSpec actual;
        device = SDL_OpenAudioDevice(NULL, 0, &spec, &actual, 0);
        if (!device) goto fail;
        period_ms = (1000u * actual.samples + hz - 1) / hz;
    }
    return ok(0);
fail: {
        lean_obj_res failure = error();
        shutdown_sdl();
        return failure;
    }
}

static int paint(void) {
    int w, h;
    if (SDL_GetRendererOutputSize(renderer, &w, &h) < 0) return -1;
    SDL_Rect box = {0, 0, w, h};
    if (w * 3 > h * 4) box.w = h * 4 / 3;
    else box.h = w * 3 / 4;
    box.x = (w - box.w) / 2;
    box.y = (h - box.h) / 2;
    if (SDL_RenderClear(renderer) < 0 || SDL_RenderCopy(renderer, texture, NULL, &box) < 0)
        return -1;
    SDL_RenderPresent(renderer);
    return 0;
}

// Keep the audio device and the silent clock stopped for the same pause.
static int events(void) {
    SDL_Event e;
    uint64_t paused = 0;
    do {
        while (SDL_PollEvent(&e)) {
            if (e.type == SDL_QUIT) return 0;
            if (e.type == SDL_KEYDOWN && !e.key.repeat) {
                switch (e.key.keysym.sym) {
                case SDLK_ESCAPE: return 0;
                case SDLK_f:
                    if (SDL_SetWindowFullscreen(window, SDL_GetWindowFlags(window) &
                        SDL_WINDOW_FULLSCREEN ? 0 : SDL_WINDOW_FULLSCREEN_DESKTOP) < 0)
                        return -1;
                    break;
                case SDLK_SPACE:
                    if (paused) {
                        if (origin) origin += SDL_GetPerformanceCounter() - paused;
                        paused = 0;
                    } else paused = SDL_GetPerformanceCounter();
                    if (device && playing) SDL_PauseAudioDevice(device, paused != 0);
                    break;
                }
            }
            if (paused && e.type == SDL_WINDOWEVENT && texture && paint() < 0) return -1;
        }
        if (paused) SDL_Delay(10);
    } while (paused);
    return 1;
}

// A disconnected device can leave the queue unchanged even when its status
// still reads PLAYING. Measure lack of progress, not the total wait time.
static int wait_for_audio(uint64_t limit) {
    uint32_t previous = SDL_GetQueuedAudioSize(device);
    uint32_t changed = SDL_GetTicks();
    while (previous > limit) {
        if (SDL_GetAudioDeviceStatus(device) != SDL_AUDIO_PLAYING ||
            SDL_GetTicks() - changed >= 1000)
            return SDL_SetError("Audio device stopped consuming samples");
        SDL_Delay(1);
        uint32_t queued = SDL_GetQueuedAudioSize(device);
        if (queued < previous) changed = SDL_GetTicks();
        previous = queued;
    }
    return 0;
}

static uint64_t deadline(uint64_t sample) {
    return origin + sample * SDL_GetPerformanceFrequency() / rate;
}

static uint64_t wait_until(uint64_t sample) {
    uint64_t due = deadline(sample);
    uint64_t now;
    while ((now = SDL_GetPerformanceCounter()) < due) SDL_Delay(1);
    return now;
}

LEAN_EXPORT lean_obj_res second_present(uint64_t first, uint64_t stop, uint32_t w, uint32_t h,
        b_lean_obj_arg rgb, b_lean_obj_arg pcm) {
    size_t size = lean_sarray_size(pcm);
    if (!w || !h || w > 4096 || h > 4096 || lean_sarray_size(rgb) != 3*w*h ||
        first >= stop || size % 4 || size > UINT32_MAX || size / 4 != (device ? stop - first : 0)) {
        SDL_SetError("Invalid raster or PCM length");
        return error();
    }
    int status = events();
    if (status < 0) return error();
    if (!status) return ok(0);
    if (device) {
        // A 60 Hz present can block for longer than a 70 Hz tick.
        // Skip a repaint if this block cannot replenish the reserve.
        uint32_t bytes = (uint32_t)size;
        if (playing && wait_for_audio(reserve) < 0) return error();
        int late = playing && SDL_GetQueuedAudioSize(device) + (uint64_t)bytes < reserve;
        if (SDL_QueueAudio(device, lean_sarray_cptr(pcm), bytes) < 0) return error();
        if (!playing && SDL_GetQueuedAudioSize(device) >= reserve) {
            SDL_PauseAudioDevice(device, 0);
            playing = 1;
        }
        if (late) return ok(1);
    } else {
        if (!origin) origin = SDL_GetPerformanceCounter();
        // A frame expires as soon as the following block is due.
        if (wait_until(first) >= deadline(stop)) return ok(1);
    }
    if (w != width || h != height) {
        if (texture) SDL_DestroyTexture(texture);
        texture = SDL_CreateTexture(renderer, SDL_PIXELFORMAT_RGB24, SDL_TEXTUREACCESS_STREAMING, w, h);
        if (!texture) return error();
        width = w;
        height = h;
    }
    if (SDL_UpdateTexture(texture, NULL, lean_sarray_cptr(rgb), 3*w) < 0) return error();
    if (paint() < 0) return error();
    return ok(1);
}

LEAN_EXPORT lean_obj_res second_finish(uint64_t elapsed) {
    if (device) {
        if (SDL_GetQueuedAudioSize(device)) {
            // A short excerpt may end before reaching the startup reserve.
            if (!playing) SDL_PauseAudioDevice(device, 0);
            if (wait_for_audio(0) < 0) return error();
        }
        // Empty means handed to the driver. Allow its last buffer to play.
        if (elapsed) SDL_Delay(period_ms);
    } else if (origin) {
        wait_until(elapsed);
    }
    return ok(0);
}

LEAN_EXPORT lean_obj_res second_close(void) {
    shutdown_sdl();
    return ok(0);
}
