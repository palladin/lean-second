# Second Reality in Lean

A Lean 4 port of [Future Crew’s 1993 demo](https://github.com/mtuomi/SecondReality). We revisit this demoscene classic to explore what Lean can bring to real-time graphics and music. Pure functions express the mathematics behind each effect, and dependent types let us compose the visuals and soundtrack on a shared timeline.

<p align="center">
  <img src="docs/lnszoom.png" width="640" alt="A blue lens magnifies one glowing eye of the demon in Second Reality.">
</p>

## Run on Linux x86-64

The Linux archive includes the artwork and music. On Debian 12 or Ubuntu 24.04, install the SDL2 runtime and run the player from the directory containing the archive.

```sh
sudo apt install libsdl2-2.0-0
tar -xzf second-reality-0.1.0-linux-x86_64.tar.gz
cd second-reality-0.1.0-linux-x86_64
./second
```

The standalone player accepts the same options as `lake exe second` below.

## Build from source on Linux or macOS

Use the [pinned Lean toolchain](lean-toolchain). On Debian or Ubuntu, install the build dependencies with

```sh
sudo apt install build-essential pkg-config libsdl2-dev python3
```

On macOS, install the Xcode command line tools, `pkg-config` and SDL2. From the repository root on either system, build the player and try two seconds of the tunnel with sound.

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

## Package and test

With Python 3 installed, `lake run app` checks the standalone player outside the source tree. On Linux x86-64 it creates a tarball in `.lake/build/`. On macOS it uses static SDL2 to build a signed app. Launch it with `open ".lake/build/Second Reality.app"`.

To build the Linux archive from another host, use Docker with Linux amd64 support. The build downloads and checks the pinned Lean release and writes the archive to `build/linux-x86_64/`.

```sh
docker build --platform linux/amd64 --output type=local,dest=build/linux-x86_64 .
```

Run `lake test` for headless checks of all three playback modes and `python3 tools/check_sdl.py` to compare SDL audio with WAV exports. To run both in Linux without exporting a build image, use

```sh
docker build --platform linux/amd64 --target test --output type=cacheonly .
```

## Code and credits

Composing [scenes](Second/Scene.lean) builds the [chapter plan](Second/Show.lean) that also sets the [music cues](Second/Soundtrack.lean). For example, the main track starts four ticks into Glenz. Move the cut and the cue moves with it.

The [playback program](Second/Playback.lean) can pair a picture and an audio block only when their ticks agree. [SDL](Second/SDL.lean) and [headless export](Second/Headless.lean) interpret that same pure program. [Interpreters can also run together](Second/Program.lean), so one pass can collect sound and check that seeking reproduces the picture.

Some effects draw while VGA is reading the screen. Lean [models each scanline](Second/Scanout.lean) using [timings measured in DOSBox Staging](tools/calibrate_scanlines.py) 0.83.1 at 15,000 cycles. A row can therefore show part of the previous picture.

The original art and music are by Future Crew. See the [original notice](notices/FutureCrew-UNLICENSE.txt), [SDL2 notice](notices/SDL2.txt) and [ports studied](PORTS.md#ports-we-studied).
