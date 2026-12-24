# Second Reality in Lean

A Lean 4 port of [Future Crew’s 1993 demo](https://github.com/mtuomi/SecondReality). We revisit this demoscene classic to explore what Lean can bring to real-time graphics and music. Pure functions express the mathematics behind each effect, and dependent types let us compose the visuals and soundtrack on a shared timeline.

<p align="center">
  <img src="docs/lnszoom.png" width="640" alt="A blue lens magnifies one glowing eye of the demon in Second Reality.">
</p>

## Download

Both packages in [v0.1.0](https://github.com/palladin/lean-second/releases/tag/v0.1.0) include the artwork and music. You can download them without a GitHub account.

**[macOS 15+ on Apple silicon](https://github.com/palladin/lean-second/releases/download/v0.1.0/second-reality-macos-arm64.zip)** · Unzip the app and open **Second Reality**. SDL2 is bundled. The app is signed ad hoc and has no Apple notarization.

**[Linux x86-64](https://github.com/palladin/lean-second/releases/download/v0.1.0/second-reality-0.1.0-linux-x86_64.tar.gz)** · Install the SDL2 runtime and run the player from the directory containing the archive. On Ubuntu 24.04, use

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

On macOS, install the Xcode command line tools. To use the same static SDL2 build as CI, run these commands from the repository root. The script verifies the source archive and installs SDL2 under `.lake/sdl2`.

```sh
brew install pkgconf
bash tools/build_sdl2_macos.sh
export PKG_CONFIG_PATH="$PWD/.lake/sdl2/lib/pkgconfig"
```

From the repository root on either system, build the player and try two seconds of the tunnel with sound.

```sh
lake --reconfigure build second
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

The [CI workflow](.github/workflows/ci.yml) builds and tests Linux x86-64 and macOS arm64 on pull requests and pushes to `main`. You can also start it manually.

With Python 3 installed, `lake run app` checks the standalone player outside the source tree. On Linux x86-64 it creates a tarball in `.lake/build/`. On macOS it uses static SDL2 to build a signed app. Launch it with `open ".lake/build/Second Reality.app"`.

To build the Linux archive from another host, use Docker with Linux amd64 support. The build downloads and checks the pinned Lean release and writes the archive to `build/linux-x86_64/`.

```sh
docker build --platform linux/amd64 --output type=local,dest=build/linux-x86_64 .
```

Lean proves that seeking and splitting preserve every stereo sample. Given the tracker’s eight voice inputs, [`Player.sampleAt_spec`](Second/Audio/Player.lean) also proves that the mixer follows [integer equations](Second/Audio/MixSpec.lean) for gain, panning, clipping and interpolation. The tracker supplies the same bytes and volumes to both sides of that proof.

`lake test` checks the full, short and hidden shows against this port’s video and audio hashes. Each tick contributes the frame dimensions, RGB24 pixels and stereo PCM bytes. The hashes use the pinned Lean toolchain’s `ByteArray.hash` and `mixHash`. To measure fidelity to the DOS demo, [compare the audio](tools/compare_audio.py) with a separate SRAV recording.

Run `python3 tools/check_sdl.py` to compare SDL audio with WAV exports. To run both checks on Linux without exporting a build image, use

```sh
docker build --platform linux/amd64 --target test --output type=cacheonly .
```

## Credits

Original demo, artwork and music by Future Crew.

[MIT License](LICENSE) · [Future Crew notice](notices/FutureCrew-UNLICENSE.txt) · [SDL2 notice](notices/SDL2.txt) · [Ports we studied](PORTS.md#ports-we-studied)
