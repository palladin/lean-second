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
static uint64_t origin;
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

LEAN_EXPORT lean_obj_res second_open(uint32_t hz, uint8_t mute, uint8_t fullscreen) {
    rate = hz;
    SDL_SetMainReady();
    SDL_SetHint(SDL_HINT_RENDER_SCALE_QUALITY, "nearest");
    if (SDL_Init(SDL_INIT_VIDEO | (mute ? 0 : SDL_INIT_AUDIO)) != 0) goto fail;
    uint32_t flags = SDL_WINDOW_RESIZABLE | SDL_WINDOW_ALLOW_HIGHDPI;
    if (fullscreen) flags |= SDL_WINDOW_FULLSCREEN_DESKTOP;
    window = SDL_CreateWindow("Second Reality  /  Lean", SDL_WINDOWPOS_CENTERED,
                              SDL_WINDOWPOS_CENTERED, 960, 720, flags);
    if (!window) goto fail;
    renderer = SDL_CreateRenderer(window, -1, 0);
    if (!renderer) goto fail;
    if (!mute) {
        SDL_AudioSpec spec = {0};
        spec.freq = hz;
        spec.format = AUDIO_S16LSB;
        spec.channels = 2;
        spec.samples = 512;
        device = SDL_OpenAudioDevice(NULL, 0, &spec, NULL, 0);
        if (!device) goto fail;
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
                    SDL_SetWindowFullscreen(window, SDL_GetWindowFlags(window) &
                        SDL_WINDOW_FULLSCREEN ? 0 : SDL_WINDOW_FULLSCREEN_DESKTOP);
                    break;
                case SDLK_SPACE:
                    if (paused) {
                        origin += SDL_GetPerformanceCounter() - paused;
                        paused = 0;
                    } else paused = SDL_GetPerformanceCounter();
                    if (device && playing) SDL_PauseAudioDevice(device, paused != 0);
                    break;
                }
            }
            if (paused && e.type == SDL_WINDOWEVENT && texture) paint();
        }
        if (paused) SDL_Delay(10);
    } while (paused);
    return 1;
}

LEAN_EXPORT lean_obj_res second_present(uint64_t sample, uint32_t w, uint32_t h,
        b_lean_obj_arg rgb, b_lean_obj_arg pcm) {
    if (!w || !h || w > 4096 || h > 4096 || lean_sarray_size(rgb) != 3*w*h ||
        lean_sarray_size(pcm) % 4 || lean_sarray_size(pcm) > UINT32_MAX) {
        SDL_SetError("Invalid raster or PCM length");
        return error();
    }
    if (!events()) return ok(0);
    if (device) {
        // Keep two blocks in reserve. When presentation falls behind, skip
        // a repaint, never a simulation step or an audio block.
        uint32_t bytes = (uint32_t)lean_sarray_size(pcm);
        while (playing && SDL_GetQueuedAudioSize(device) > 2 * bytes) {
            if (SDL_GetAudioDeviceStatus(device) != SDL_AUDIO_PLAYING) {
                SDL_SetError("Audio device stopped");
                return error();
            }
            SDL_Delay(1);
        }
        int late = playing && SDL_GetQueuedAudioSize(device) < bytes;
        if (SDL_QueueAudio(device, lean_sarray_cptr(pcm), bytes) < 0) return error();
        if (!playing && SDL_GetQueuedAudioSize(device) >= 2 * bytes) {
            SDL_PauseAudioDevice(device, 0);
            playing = 1;
        }
        if (late) return ok(1);
    } else {
        if (!origin) origin = SDL_GetPerformanceCounter();
        uint64_t due = origin + sample * SDL_GetPerformanceFrequency() / rate;
        while (SDL_GetPerformanceCounter() < due) SDL_Delay(1);
        if (SDL_GetPerformanceCounter() - due > SDL_GetPerformanceFrequency() / 30)
            return ok(1);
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

LEAN_EXPORT lean_obj_res second_close(void) {
    if (device) {
        SDL_PauseAudioDevice(device, 0);
        while (SDL_GetQueuedAudioSize(device) &&
               SDL_GetAudioDeviceStatus(device) == SDL_AUDIO_PLAYING) SDL_Delay(1);
    }
    shutdown_sdl();
    return ok(0);
}
