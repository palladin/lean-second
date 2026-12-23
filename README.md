# Second Reality in Lean

A Lean 4 port of [Future Crew’s 1993 demo](https://github.com/mtuomi/SecondReality). We revisit this demoscene classic to explore what Lean can bring to real-time graphics and music. Pure functions express the mathematics behind each effect, and dependent types let us compose the visuals and soundtrack on a shared timeline.

<p align="center">
  <img src="docs/lnszoom.png" width="640" alt="A blue lens magnifies one glowing eye of the demon in Second Reality.">
</p>

## Try it on macOS

Use the [pinned Lean toolchain](lean-toolchain), Xcode command line tools, `pkg-config` and SDL2. From the repository root, build the player and try two seconds of the tunnel with sound.

```sh
lake build second
lake exe second --short --part tunneli --ticks 140
```

Run **`lake exe second`** for the full show, about 16 minutes 25 seconds. The music starts over black. The first credit appears about 16 seconds in.

**Space** pauses or resumes, **F** toggles fullscreen and **Esc** exits. Add `--mute` for silent playback or `--fullscreen` to start fullscreen.

| To play or inspect | Command |
| --- | --- |
| Five-scene cut, about 94 seconds | `lake exe second --short` |
| Chapter names, lengths and start ticks | `lake exe second --list` |
| Five seconds of the lens effect | `lake exe second --part lnszoom --ticks 350` |
| Hidden starfield | `lake exe second --part ddstars` |

Each chapter starts with its music in position. One tick is one video refresh at 70.086 Hz. To save the last picture and the audio for an excerpt without opening a window, run

```sh
lake exe second --part lnszoom --ticks 128 --snapshot portrait.ppm --wav portrait.wav
```

## Build the app or run the tests

With Python 3 and the static SDL2 library installed, `lake run app` builds and checks the local macOS app. Launch it with `open ".lake/build/Second Reality.app"`.

Run `lake test` for headless checks of all three playback modes.

## Code and credits

Composing [scenes](Second/Scene.lean) builds the [chapter plan](Second/Show.lean) that also sets the [music cues](Second/Soundtrack.lean). For example, the main track starts four ticks into Glenz. Move the cut and the cue moves with it.

The [playback program](Second/Playback.lean) can pair a picture and an audio block only when their ticks agree. [SDL](Second/SDL.lean) and [headless export](Second/Headless.lean) interpret that same pure program. [Interpreters can also run together](Second/Program.lean), so one pass can collect sound and check that seeking reproduces the picture.

Some effects draw while VGA is reading the screen. Lean [models each scanline](Second/Scanout.lean) using [timings measured in DOSBox Staging](tools/calibrate_scanlines.py) 0.83.1 at 15,000 cycles. A row can therefore show part of the previous picture.

The original art and music are by Future Crew. See the [original notice](notices/FutureCrew-UNLICENSE.txt), [SDL2 notice](notices/SDL2.txt) and [ports studied](PORTS.md#ports-we-studied).
