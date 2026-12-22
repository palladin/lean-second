# Second Reality references

[Future Crew’s 1993 demo](https://github.com/mtuomi/SecondReality) is the source of the artwork, motion tables and tracker music in [assets](assets). The [original notice](notices/FutureCrew-UNLICENSE.txt) accompanies those files.

## Ports we studied

| Project | What we looked at |
| --- | --- |
| [Second Reality++](https://github.com/XorJS/SecondRealityPlusPlus/tree/4079ed0b07bdbc8728b01f29b1e36f21ca3e3e0c) | Tunnel clipping, portrait sampling and audio timing on modern hardware |
| [second-reality-js](https://github.com/covalichou/second-reality-js) | Describing effects as readable functions and aligning scenes with music |
| [SecondRealityRust](https://github.com/waffleking32/SecondRealityRust/tree/906a8a31442a4ee9bc80cd6ff740f297ebb18b3c) by Eric Webster | Tick rate, tunnel shading, particle motion and chapter selection |
| [SecondRealityW32](https://github.com/ConspiracyHu/SecondRealityW32) by Conspiracy | Early native reconstruction, tracker playback and the origins of the C++ port |

## Playing the Lean port

With the pinned [Lean toolchain](lean-toolchain), a C compiler, `pkg-config` and SDL2 installed, run `lake exe second`. The first build embeds the artwork and music. The player opens straight into the show. Music starts over black and the first credit fades in after about 16 seconds.

The full show runs for 69,005 refreshes at 70.086 Hz, about **16 minutes 25 seconds**. Space pauses playback, F toggles fullscreen and Esc exits. Use `--mute` for the silent clock. The five-scene cut is still available with `--short`. The separate starfield has no natural ending, so `--part ddstars` uses the reference player's 8,000-refresh window.

```sh
lake exe second --list
lake exe second --fullscreen
lake exe second --part u2e
lake exe second --part ddstars
lake exe second --short
```

For a headless run, `--check` renders the selected interval and reports its frame count, stereo sample count and peak level. `--snapshot` saves the last frame at its native resolution. `--wav` saves the audio for the same interval. Both switches imply `--check`.

```sh
lake exe second --check
lake exe second --part glenz --ticks 2108 --snapshot glass.ppm
lake exe second --part plzpart --ticks 4036 --snapshot cube.ppm --wav plasma.wav
lake test
```

## Show order

The [timeline](Second/Show.lean) places all 19 chapters on the same clock. A part selected with `--part` starts with the music already in position.

| Part | First tick | What appears |
| --- | ---: | --- |
| [alku](Second/Effects/Alku.lean) | 0 | Opening titles and scrolling landscape |
| [u2a](Second/Effects/Landing.lean) | 5,539 | Landing pad and approach |
| [pam](Second/Effects/Pam.lean) | 7,094 | Explosion and palette flashes |
| [beglogo](Second/Effects/Logo.lean) | 7,473 | Second Reality title |
| [glenz](Second/Effects/Glenz.lean) | 7,648 | Bouncing glass solids and checkerboard |
| [tunneli](Second/Effects/Tunnel.lean) | 10,722 | Tunnel of points |
| [techno](Second/Effects/Techno.lean) | 11,783 | Interference rings, [rotating bars](Second/Effects/Bars.lean) and troll |
| [panicend](Second/Effects/PanicEnd.lean) | 15,789 | CRT collapse |
| [mntscrl](Second/Effects/Scroll.lean) | 16,229 | Text moving over the forest |
| [lnszoom](Second/Effects/Lens.lean) | 18,253 | Refracting lens and [rotating portrait](Second/Effects/Zoom.lean) |
| [plzpart](Second/Effects/Plasma.lean) | 21,438 | Plasma and [texture-mapped cube](Second/Effects/Cube.lean) |
| [minvball](Second/Effects/Balls.lean) | 26,156 | Bouncing particles |
| [rayscrl](Second/Effects/Scroll.lean) | 28,728 | Text projected over water |
| [sinfld](Second/Effects/Terrain.lean) | 30,802 | Rolling wave field |
| [jplogo](Second/Effects/Ice.lean) | 32,862 | Ice Kingdom spring animation |
| [u2e](Second/Effects/City.lean) | 33,647 | City flythrough and 3D lettering |
| [endlogo](Second/Effects/City.lean) | 37,559 | Closing logo |
| [cred](Second/Effects/Credits.lean) | 38,189 | 21 illustrated credit cards |
| [endscrl](Second/Effects/Credits.lean) | 45,955 | Scrolling credits and final fade |

## Timing and playback

A [scene](Second/Scene.lean) with `n` frames has `n + 1` state boundaries. Frame `t` consumes `State t.castSucc` and produces `State t.succ`. The [timeline](Second/Timeline.lean) keeps only the active scene’s state. A cut starts the next scene at local zero. Seeking jumps directly to a drawing or replays just the active simulation up to the requested boundary.

The [particles](Second/Effects/Balls.lean) spend 130 refreshes on the lead-in. Each simulated step then widens the allowed velocity range by three units of the stored integer. The [city](Second/Effects/City.lean) can reuse a displayed page when its pose matches the next frame. The [bars](Second/Effects/Bars.lean) write one page while scanning another. The [page types](Second/Display.lean) track the drawing, ready and displayed phases and preserve the write address through rasterization.

The [clocks](Second/Clock.lean) distinguish video refreshes, tracker ticks, DMA bytes, source stereo pairs and output stereo pairs. Each clock has separate types for an instant and a duration. At video tick `t` the output boundary is `⌊48000000 × t / 70086⌋`. A [block](Second/Time.lean) contains exactly the difference between adjacent boundaries. This keeps fractional samples from accumulating at cuts. A complete pass produces **47,259,652 stereo sample pairs** at 48 kHz.

| Ticks, end excluded | Music |
| --- | --- |
| 0–7,648 | `MUSIC0.S3M` at 120 BPM, already playing at the first picture |
| 7,648–7,652 | Four silent refreshes as Glenz begins |
| 7,652–33,653 | `MUSIC1.S3M` at 130 BPM |
| 33,653–33,657 | Four silent refreshes during the transition into the city |
| 33,657–69,005 | `MUSIC0.S3M` from order 18, including the jump back to order 33, fade and 20 silent refreshes |

The [tracker](Second/Audio/Player.lean) reads the eight channels in Lean. The opening uses the retail player's 120 BPM override of the 125 BPM file header. The [starfield](Second/Effects/Stars.lean) starts at order 70 of `MUSIC0.S3M`. The short cut uses the continuous sample clock and plays only `MUSIC1.S3M`.

The [mixer](Second/Audio/Mixer.lean) models the stereo Sound Blaster path for the full show and the starfield. It mixes four voices per side, saturates to eight bits and interpolates to 48 kHz. The [DMA clock](Second/Audio/DMA.lean) expresses the recording mixer’s 44.1 kHz rate as a Q18 step on the 48 kHz output clock. Seeking and streaming use the same conversion. The bars use it to pick the first refresh after each group of eight tracker rows. Their period must span a positive, whole number of stereo pairs. At 130 BPM those 24 tracker ticks span 18,456 DMA bytes, or 9,228 pairs.

The [score](Second/Soundtrack.lean) places the first picture 2,212 source pairs past the DMA origin. The tracker changes modules after 5,248 and 19,299 ticks of the respective outgoing modules. Each change preserves the unfinished 64-byte buffer cell. Each [cue](Second/Audio/Score.lean) checks that the song covers its interval. The score and video must end at the same tick.

[Playback](Second/Playback.lean) builds a pure [program](Second/Program.lean) indexed by its start and stop ticks. Each step pairs a frame with its audio block. [SDL](Second/SDL.lean) handles devices, input and pacing. The [headless interpreter](Second/Headless.lean) runs the same program for tests and exports. The [tests](Tests.lean) compare each chapter's audio with the corresponding slice of a continuous render and check frame and sample agreement across selected cuts.

## Compiled assets

The [build tool](CompileAssets.lean) reads all source formats. It expands the tracker patterns, graphic packets, fonts, projection maps, lens passes, lookup tables and both 3D routes. [Source](AssetCompiler/Source.lean) and [Media](AssetCompiler/Media.lean) belong to the compiler. Lake links the resulting `ShowAssets` module into the player.

The compiler emits [typed records](Second/Assets.lean) and columns of values with shared bounds. [Column constructors](Second/Embedded.lean) check literal lengths and ranges at build time with `native_decide`. At startup, the player constructs Lean vectors from these literals. Only the compiler reads the original files.

Each [flight mesh](Second/Flight/Model.lean) has a normal for every Gouraud corner, a palette ramp whose brightest shade fits in eight bits and nine permutations of its own faces. The [decoder](AssetCompiler/Flight.lean) resolves missing-normal markers and compressed matrix deltas before a mesh can be rendered.

## Landing and city

The [scheduler](Second/Flight/Schedule.lean) tracks the producer, the next display interrupt and the release time of each of four video pages. The display waits for both a finished page and the previous page’s minimum hold. If drawing finishes after interrupt `C` and the current page started at `L` with a hold of `H`, the next page becomes visible at `max(C + 1, L + H)`. The old page becomes writable at the following interrupt.

The [landing](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/VISU/C/U2A.C#L327-L336) averages signed lateness before imposing a one-refresh minimum. The [city](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/VISU/C/U2E.C#L433-L445) advances a pose for every two ticks of lateness, rounding up. A pose can be drawn repeatedly or skipped.

The timing tables contain one digit per draw, covering [114 landing draws](timing/U2A.txt) and [2,059 city draws](timing/U2E.txt). Each digit estimates how many video interrupts elapsed while drawing, excluding waits for a free page. The [timing compiler](AssetCompiler/Timing.lean) checks the lengths and range. The scheduler computes the poses and swap times from these inputs.

The recording shows when pictures change. CPU completion times are inferred. Calibration compared successive recorded pictures with the rendered poses and searched for draw durations that reproduced the observed changes under the four-page rules. Where several sequences fit, the search favored short landing draws and city draws close to two refreshes. The last indistinguishable city poses use two refreshes each.

[Transforms](Second/Geometry.lean) distinguish model, world and camera coordinates. Points include translation. Normals use signed word coefficients and Q14 rotation. The [renderer](Second/Flight/Render.lean) divides only camera points at or beyond the near plane. The [scan converter](Second/Flight/Raster.lean) clips vertically before horizontally, preserves the first shade at coincident intersections and follows both sides until either turns upward. It uses Q16.16 edge positions and Q8.8 shades. The original routines for [transformation](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/VISU/ACALC.ASM), [clipping](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/VISU/ADRAWCLP.ASM), [edge traversal](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/VISU/ADRAW.ASM) and [filling](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/VISU/AVIDFILL.ASM) document the hardware behavior.

### Comparison with the calibration run

The comparison uses the first picture at 5.102676 seconds as the origin and rounds each timestamp to the nearest 70.086 Hz tick. The counts below include every complete frame in each chapter. Each chapter had one partial scan during its video mode change, excluded here. Displayed pixels are compared in six-bit RGB after palette lookup.

| Chapter | Complete frames | Exact pictures | Different displayed pixels |
| --- | ---: | ---: | ---: |
| Landing, including the handoff from the landscape | 1,554 | 1,550 | 59 of 104,128,000 |
| City, including the opening and flash | 3,911 | 3,911 | 0 of 255,168,000 |

These results measure agreement with the DOSBox run used for calibration. Other machines can draw at different speeds. The landing differences occur on three refreshes during the page conversion and one at the end of the approach. Unused palette entries can differ even when displayed colors agree.

## Source material

The 96 files in [assets](assets) total 3,318,140 bytes. The local project archive supplied the source data. The retail DOSBox run in `SRReference.zip` supplied timing measurements for the scene changes, illustrated credit pauses and audio clock. Lean computes the frames and music during playback. Neither archive is required at runtime.

The recording represents one machine configuration. Some differences remain where the original updated the screen while it was being scanned, especially in the glass solids and plasma. The closing scroll holds each row for two refreshes at 70.086 Hz. Near the end, the slightly faster DOSBox refresh can put the nearest recorded frame one tick ahead.

The [portrait decoder](AssetCompiler/PBM.lean) reads the artist’s `LENS/LENSPIC.BBK` directly. Its 320 × 200 indexed image matches the retail recording, including the pentagram on the forehead. The development file `LENS.EXB` has the same palette and differs at 2,058 pixels. The reveal, refraction and rotating zoom all use the same decoded portrait.

| Original directories | Data used |
| --- | --- |
| `MAIN`, `MAIN/DATA` | Both S3M files, `ENDSCROL.TXT` and data sections from CRED, ENDSCRL and PLZPART stored as sparse `.srd` files |
| `ALKU`, `BEG`, `PAM`, `END` | Opening font, landscape, title, explosion packets, palette and closing logo |
| `VISU/C`, `VISU/C/SCENE` | Landing background, three U2A models, 42 U2E models, scene directories and 521 and 1,801 poses respectively |
| `GLENZ`, `TUNNELI` | Platform, tunnel texture and path |
| `DDSTARS`, `TECHNO` | EGA quadrants, starfield text and troll picture. The mask in `CIRCLE2.EGA` comes from `_CIRCLE2.OBK` |
| `FOREST`, `WATER` | Both backgrounds, text strips and six projection maps |
| `LENS`, `PLZPART` | Portrait, path, refraction tables, wave tables and spline coefficients |
| `COMAN`, `JPLOGO` | Two height fields and the Ice Kingdom picture |
