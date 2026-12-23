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

## Building the macOS app

From a clean checkout, use the Lean version in [lean-toolchain](lean-toolchain), the Xcode command line tools, Python 3, `pkg-config` and SDL2 with `libSDL2.a`. Run these commands in the repository root.

```sh
lake run app
open ".lake/build/Second Reality.app"
```

The [Lake script](lakefile.lean) builds the same player as `lake exe second`. The [packaging tool](tools/package_macos.py) takes its version from Lake, checks that every linked library is a macOS system library and signs the bundle ad hoc for local use. It verifies a copy in a temporary directory with only system commands on the search path. It checks both chapter lists, invalid arguments, playback with dummy SDL devices, a portrait snapshot and a stereo WAV. The previous app stays in place until the checks pass.

The whole `.app` can move to another folder. The executable at `Contents/MacOS/second` includes the Lean runtime, SDL2, the artwork and the music. It accepts the same command-line options as `lake exe second`. The resources include [Future Crew’s notice](notices/FutureCrew-UNLICENSE.txt), [SDL2’s notice](notices/SDL2.txt) and the Lean toolchain’s license files. The ports listed above are references.

The player targets the build Mac’s major and minor OS version by default. This build is arm64 with a macOS 27.2 deployment target and the 27.3 SDK. On this Mac the clean build and the incremental build produced identical bundle file contents. A relocated copy launched with no source tree beside it. Space, F and Escape worked, and the 128-tick `lnszoom` snapshot and 87,664 stereo pairs matched the direct player’s exports. The local signature carries no Developer ID or notarization.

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
| 33,657–68,928 | `MUSIC0.S3M` from order 18, including the jump back to order 33 |
| 68,928–68,987 | Fade from 127/128, ending after 242 output pairs of the last block |
| 68,987–69,005 | 18 complete silent refreshes |

The [tracker](Second/Audio/Player.lean) reads the eight channels in Lean. The opening uses the retail player's 120 BPM override of the 125 BPM file header. The [starfield](Second/Effects/Stars.lean) starts at order 70 of `MUSIC0.S3M`. The short cut uses the continuous sample clock and plays only `MUSIC1.S3M`.

The [mixer](Second/Audio/Mixer.lean) models the stereo Sound Blaster path for the full show and the starfield. It mixes four voices per side, saturates to eight bits and interpolates to 48 kHz. The [DMA clock](Second/Audio/DMA.lean) expresses the recording mixer’s 44.1 kHz rate as a Q18 step on the 48 kHz output clock. Seeking and streaming use the same conversion. The bars use it to pick the first refresh after each group of eight tracker rows. Their period must span a positive, whole number of stereo pairs. At 130 BPM those 24 tracker ticks span 18,456 DMA bytes, or 9,228 pairs.

The [score](Second/Soundtrack.lean) places the first picture 2,212 source pairs past the DMA origin. The tracker changes modules after 5,248 and 19,299 ticks of the respective outgoing modules. Each change preserves the unfinished 64-byte buffer cell. Each [cue](Second/Audio/Score.lean) checks that the song covers its interval. The score and video must end at the same tick.

The [driver](Second/Audio/DMA.lean) estimates one buffer refill per captured refresh. Most tracker events round up to the next 32-pair cell with a two-byte guard. At a refill the first cell can already see a write on that edge. The recording’s scan period is approximately 14.2680645 ms. The model rounds the scan time plus 80 µs down to a guest millisecond, adds 7.46 ms of queued sound and rounds up to a cell. It uses Q14 for both the mixer clock and the source step. The two offsets are estimates fitted to audible changes near cell boundaries. The guest’s internal buffer pointers were outside the capture.

The tracker preserves vibrato speed and depth independently. On a continued row the previous pitch lasts through tick zero. Glides and pitch slides start at that audible pitch, while fresh notes reset the bend. An initial offset beyond the sample end cuts the voice. A retrigger rewinds its cursor and keeps the fractional position. On the DMA path a retriggered one-shot still expires at a refill after its original run. Looped instruments keep playing.

The DMA path stores a 16-bit period for pitch slides. It clamps the divisor to 64–32,767 when computing the playback rate. Volume slides start from a six-bit level. A new note can fade in from zero, as five notes in `MUSIC1` do. A slide on its own leaves a silent voice off.

[Playback](Second/Playback.lean) builds a pure [program](Second/Program.lean) indexed by its start and stop ticks. Each step pairs a frame with its audio block. [SDL](Second/SDL.lean) handles devices, input and pacing. The [headless interpreter](Second/Headless.lean) runs the same program for tests and exports.

Run `lake test` without the recording. The [tests](Tests.lean) compare each chapter’s audio with its slice of a continuous render. At the first, middle and last tick of every chapter they compare a fresh seek with the running video, including native dimensions, pixel indices and all 256 palette entries. This covers both sides of each cut across the full show, the five-scene cut and the hidden starfield.

### Scene boundaries and arithmetic

The [credit cards](Second/Effects/Credits.lean) use `Scene.series` to add up the durations of 21 scenes. Each owns a setup pause, 102 ticks of entry, a 200-tick still and 59 ticks of exit. With the four trailing blank ticks the type must reduce to `Scene 7766`. The [text projector](Second/Effects/Scroll.lean) takes a tick in `Fin layout.draws`. Its lead-in and final hold have no projection writes.

| Operation | Rule in the player |
| --- | --- |
| Signed projection | The [ripple](Second/Effects/Techno.lean) rounds down on an arithmetic shift, then divides the scaled wave by 15 toward zero. [BoundedFixed](Second/Fixed.lean) carries the unit, fractional precision and interval through both steps. |
| Intentional wrap | The [starfield](Second/Effects/Stars.lean) keeps the high product bits for coordinates and feeds the low 32 bits back into the generator. Depth wraps in a byte. The [terrain](Second/Effects/Terrain.lean) uses swapped Q16 words with fractional carry and 16-bit wave addresses. |
| Saturation | [Particle](Second/Effects/Balls.lean) and [portrait](Second/Effects/Zoom.lean) flashes clamp each DAC channel at 63. Forest text adds color indices modulo 256. |
| Scan address | The [display](Second/Display.lean) wraps at 64 KiB in linear mode and 256 KiB across four planes. Unused addresses inside the aperture return index zero. |
| Clipping and absence | The [tunnel](Second/Effects/Tunnel.lean) retains different erase addresses for clipped rows and columns. A [cached logo row](Second/Effects/Ice.lean) is empty, visible or cleared. An [opening caption](Second/Effects/Alku.lean) and a tracker event can genuinely be absent. |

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
| Landing, including the handoff from the landscape | 1,554 | 1,554 | 0 of 104,128,000 |
| City, including the opening and flash | 3,911 | 3,911 | 0 of 255,168,000 |

These results measure agreement with the DOSBox run used for calibration. Other machines can draw at different speeds. The [landing](Second/Effects/Landing.lean) preserves plane three in the last 16 rows for three refreshes during the page conversion. Its final clear reaches that plane one refresh after the other three. Unused palette entries can differ even when displayed colors agree.

## Glenz

The [motion model](Second/Glenz/Model.lean) projects the two 24-face solids on the animation clock. The [original main loop](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/GLENZ/MAIN.C#L400-L637) advances the simulation for each elapsed refresh and draws the resulting pose once. This matters when a draw takes two refreshes. The intermediate pose never acquires palette banks.

The [schedule](Second/Glenz/Schedule.lean) gives each front-facing glass triangle one of 15 banks. The low nibble selects the floor or ruby color. A zero-area face keeps its bank. Turning away releases it immediately in mesh order. The first draw in a new bank uses a different light value from a retained bank, following the [word arithmetic and DAC writes](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/GLENZ/VEC.ASM#L412-L511). Lean checks that the complete schedule fits, assignments are exclusive and every front-facing glass triangle has a bank.

The [original span writer](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/GLENZ/NEW.ASM#L66-L145) compares the previous and current XOR spans before touching video memory. The [Lean renderer](Second/Glenz/Raster.lean) keeps the completed page for the next draw and shows the bytes available as each 50-row band is read. The new palette can already be visible while the old geometry is still on screen.

A draw spans another refresh at 1,875 projected edge crossings, or 1,700 when catching up. The [band timing](timing/GLENZ.txt) gives the number of changed bytes visible in each band in increasing address order. The value 16,000 allows every change through. A completed page becomes the input to the next merge even when scanout misses the last few writes.

All 2,155 active refreshes match the entire six-bit palette. They contain 1,589 draws and 566 completion refreshes. The entire chapter matches the displayed colors and indices of all 3,073 complete pictures and all 300 recorded rows at tick 8,160.

## Cuts and flashes

The [explosion](Second/Effects/Pam.lean) starts its flash at local tick 195. Packet decoding and the DAC have separate latches. The first page becomes visible at 200 and the palette changes at 201. The next two swaps land at 205 and 208. The [title](Second/Effects/Logo.lean) holds the explosion's near-white palette through local tick 32 before changing to white. Its first 400-line frame is at 37.

The last pan of the [interference rings](Second/Effects/Techno.lean) moves the viewport down one line after the overlay stops. The renderer reconstructs the exposed row from earlier byte-aligned writes to plane three. The [rotating bars](Second/Effects/Bars.lean) coalesce duplicate corners between clipping passes, so a rectangle that collapses to a line contributes no XOR span. The [shutdown](Second/Effects/PanicEnd.lean) wraps at four 64 KiB VGA planes. Display stride and row doubling change on different retraces. After collapse, only the point's DAC entry follows the [original cosine](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/PANIC/SHUTDOWN.C#L57-L137).

The [spring scaler](Second/Effects/Ice.lean) retains its last source row and width when it clears a line. On rebound the same key can leave the line blank, as in the [original loop](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/JPLOGO/JP3.C#L68-L102). The [credit handoff](Second/Effects/Credits.lean) shows the first caption's odd font rows during the last three refreshes of the closing logo. The compiler typesets both fields from the same font. In the final scroll the first font row briefly appears at address zero, and returning to text mode exposes the cursor for eight refreshes.

## Plasma and the cube

The [Plasma loop](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/PLZPART/PLZ.C#L62-L121) writes each field in four passes. Each pass latches one set of [oscillator phases](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/PLZPART/COPPER.ASM#L145-L181) and keeps it through a vertical interrupt. The [writer](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/PLZPART/ASMYT.ASM#L26-L72) makes 21 four-byte stores on each of 140 alternate lines. A new phase can reach part of a line while the rest still shows the previous pass.

The [Lean schedule](Second/Plasma/Schedule.lean) estimates the number of completed stores when each 100-line band is read. Each [timing row](timing/PLZPART.txt) gives the work completed in one refresh and the work that fits in 200 lines of active scanning. Units are the time for one store, including the wave calculation. The writer begins 20 stores into pass three. Rewinding takes five units, and the final band allows 251 units for interrupt service. The [renderer](Second/Effects/Plasma.lean) selects phases at those boundaries and computes the indices from the three original wave tables. Palette changes retain the low bytes of the old fade.

The [calibration tool](tools/calibrate_plasma.py) compares the neighboring oscillator phases with the recorded indices. A changed index bounds the writer's position from one side or the other. When both phases agree, that pixel gives no constraint. The tool selects the nearest compatible rate to 4,834 units per 200 lines and interpolates between ambiguous positions. These timings describe the supplied recording. The same recording is used for comparison, so the result measures calibration on that run. To reproduce the two columns from the archive and wave tables, run

```sh
python3 -B tools/calibrate_plasma.py ~/Downloads/SRReference.zip | cmp - timing/PLZPART.txt
```

The [cube](Second/Effects/Cube.lean) begins at tick 24,152. Its [texture sine](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/PLZPART/PLZFILL.C#L25-L33) scales to 127 before truncation. An unsigned displacement can carry into the next row of the packed texture address. The [span loop](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/PLZPART/PLZA.ASM#L107-L173) writes each sampled byte into the same register that holds the horizontal texture step. This changes later fractional carries. The Lean model preserves the order of these operations and bounds the visible-face cache to three entries.

All **2,713 complete Plasma pictures** and **2,004 cube pictures** match at every displayed pixel. Tick 21,514 has only 150 of 200 rows, and all 150 match separately. All 2,588 active fields and 2,000 rotating cube pictures also match the raw indices. Across the chapter, 76 white frames and two black transfers have different underlying indices that display identically.

## Particles and tunnel trails

The [particle loop](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/DOTS/MAIN.C#L91-L123) shuffles 512 slots. Its [launch cursor](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/DOTS/MAIN.C#L196-L215) has no explicit initial value in the published C. Below the first 50 lines, 484,882 pixels across the sequence had two competing writes from different slots with distinguishable results. Of 512 possible starting positions, only 189 agreed with all those results. The [Lean simulation](Second/Effects/Balls.lean) starts there and keeps the original gravity, damping and projection.

Each slot remembers the addresses of its previous shadow and body. Launching a particle replaces its motion and preserves these addresses. The [draw loop](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/DOTS/ASM.ASM#L113-L216) restores the old shadow, draws the new one, restores three four-byte rows and draws the ball. A later erase can remove a neighbor's pixels. On a rejected projection, the last background word read becomes the next shadow address. For reads beyond the floor, the model uses the capture's apparent fill byte `0xBB`. This accounts for a repeatable erase at address `0xBBBB`.

The [tunnel](Second/Effects/Tunnel.lean) first draws a ring at local tick 26. The retail recording uses depths 74 through 4, while the [published Pascal loop](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/TUNNELI/TUN10.PAS#L148-L205) starts at 80. The last two rings still erase pixels when fully clipped. The horizontal test runs before adding the row offset, so a rejected column is itself the next erase address. A clipped row selects memory beyond the display. The trail history preserves that distinction for every point.

### Measuring scanout

The [writer](Second/Scanout.lean) tracks two pages. One holds all completed writes for the next draw. The other shows what the display saw as it read each band of 50 rows. For the particles and the tunnel only the first band can catch a write in progress. A particle has eight store positions and a tunnel point has two. Bytes of the same word or dword share a position.

The [calibration tool](tools/calibrate_dots.py) runs the same Lean drawing functions with a [store recorder](tools/Frames.lean) that ignores the timing profiles. For each refresh it finds the latest store boundary consistent with all 16,000 recorded indices in the first band. Sometimes several boundaries produce the same image. The [particle](timing/MINVBALL.txt) and [tunnel](timing/TUNNELI.txt) profiles store one bounded count per refresh. The player computes all positions, colors and erases in Lean. To reproduce the profiles from the repository root, run

```sh
python3 -B tools/calibrate_dots.py ~/Downloads/SRReference.zip --part minvball | cmp - timing/MINVBALL.txt
python3 -B tools/calibrate_dots.py ~/Downloads/SRReference.zip --part tunneli | cmp - timing/TUNNELI.txt
```

All **2,571 complete particle pictures** and **1,061 tunnel pictures** match the displayed colors, raw indices and full palettes of the calibration run. The 300 recorded rows at tick 26,157 also match. These measurements describe the supplied DOSBox configuration. The short cut uses the same timing and finishes with eight additional black refreshes.

### Measuring the glass, projected text and lens

The [band calibration tool](tools/calibrate_bands.py) compares the original indices to the untimed Lean writers. It rejects a scan if no prefix of the writes can produce it. A deadline selects how far the renderer has progressed when the display reads a band. The files contain counts only. All colors and addresses come from the renderer. These measurements describe the same capture used to check the results.

| Profile | Rows | Meaning of one row |
| --- | ---: | --- |
| [Glenz](timing/GLENZ.txt) | 2,155 | Four independent counts of changed bytes, one per band. |
| [Forest](timing/MNTSCRL.txt) | 1,866 | Store positions at the ends of the first and second bands, up to 5,210 per pass. |
| [Water](timing/RAYSCRL.txt) | 1,399 | The same two boundaries, up to 8,537 stores per pass. |
| [Lens](timing/LNSZOOM.txt) | 715 | First-band boundary in a 13,986-slot sequence. Both bytes of an aligned word share a slot. |

The [projector](Second/Effects/Scroll.lean) updates one map per refresh. Each zero texel restores its underlying background pixel. The [lens](Second/Effects/Lens.lean) follows the [outside-in row order](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/LENS/MAIN.C#L49-L77). Its [core pass](https://github.com/mtuomi/SecondReality/blob/5ac51c69f590535c0b937c77a6d2e18654b453ea/LENS/ASM.ASM#L22-L90) aligns an odd starting address with a byte write, copies the words right to left and handles a trailing byte. Slots for clipped rows stay empty. The zoom doubles columns four refreshes before it doubles rows.

```sh
python3 -B tools/calibrate_bands.py ~/Downloads/SRReference.zip --part glenz | cmp - timing/GLENZ.txt
python3 -B tools/calibrate_bands.py ~/Downloads/SRReference.zip --part mntscrl | cmp - timing/MNTSCRL.txt
python3 -B tools/calibrate_bands.py ~/Downloads/SRReference.zip --part rayscrl | cmp - timing/RAYSCRL.txt
python3 -B tools/calibrate_bands.py ~/Downloads/SRReference.zip --part lnszoom | cmp - timing/LNSZOOM.txt
```

## Measuring the soundtrack

Run the [audio comparison](tools/compare_audio.py) from the project root with Python 3, NumPy and the `zstd` command available.

```sh
python3 -B tools/compare_audio.py ~/Downloads/SRReference.zip
```

The tool builds the player and exports a full stereo WAV. Pass `--wav show.wav` to reuse an export. Add `--excerpts clips` to save three pairs of one-second clips for listening. The tool selects the largest RMS errors with start times at least three seconds apart.

The recording starts the show at frame 356, 5.102676 seconds into the archive. The nearest stereo pair is 225,028. The tool compares 43,419,806 pairs from there at 44.1 kHz. It linearly interpolates the 48 kHz WAV at absolute positions `i × 160 / 147`, rounding to the nearest 16-bit PCM value. The comparison keeps the original gain and a single time origin across both module changes.

Each cell gives left and right channel results. RMS error uses 16-bit PCM units. The level difference is the player's RMS level relative to the recording in dB.

| Segment | Pearson correlation | RMS error | Level difference (dB) |
| --- | ---: | ---: | ---: |
| Opening `MUSIC0` | 0.999576 / 0.999562 | 215.6 / 219.7 | −0.007 / −0.008 |
| `MUSIC1` | 0.998245 / 0.998938 | 460.1 / 344.1 | −0.030 / −0.019 |
| `MUSIC0` reprise | 0.999217 / 0.999080 | 386.5 / 398.6 | −0.014 / −0.017 |
| **Full show** | **0.998966 / 0.999080** | **401.8 / 362.4** | **−0.018 / −0.017** |
| Full show at `840ae23` | 0.978471 / 0.987141 | 1,834.1 / 1,355.4 | +0.009 / +0.002 |

Both mixes reach −32,768 and +32,512. Across both channels the capture hits these limits 50,775 and 33,438 times. The resampled player hits them 43,360 and 28,625 times. Interpolation can smooth peaks. The largest one-second errors begin at 875, 545 and 690 seconds. Short differences remain around percussion and other sharp attacks.

### Music and picture timing

At all 14 audible landmarks, the best stereo alignment was zero samples. The tool searches ±20 ms around each one-second window and reports the offset without applying it. The four silent refreshes at ticks 7,648 and 33,653 lie inside longer gaps. Both mixes resume at pair 4,825,485 after the first gap. After the second, the player resumes at 21,178,260 and the capture at 21,178,261. Both gap starts agree within one pair.

The reprise starts at order 18. The jump command and the first row of order 33 fall just before refreshes 59,102 and 59,111 respectively. The fade starts at 68,928. Both mixes reach final silence at pair 43,408,072, partway through refresh 68,986.

The recorded picture timestamps run ahead of the nominal 70.086 Hz schedule by 4.049 ms at the reprise, 7.110 ms at the jump and 8.292 ms at the fade. A double interval between scans 68,989 and 68,990 leaves the final scan 5.967 ms late. These measurements cover the exported soundtrack and the recording used to tune the buffer schedule. Live SDL device latency remains unmeasured.

## Live playback on macOS

The [Lean interpreter](Second/SDL.lean) asks for three refreshes of audio in reserve. The absolute clock gives 2,054 stereo pairs at 48 kHz. Multiplying one block by three gives either 2,052 or 2,055, which can postpone startup by one refresh. The [SDL bridge](native/sdl.c) submits each block and skips a repaint if the queue would still be below the reserve. A 60 Hz display cannot present every 70.086 Hz refresh.

Lean gives SDL the start and end of each block. With sound enabled, SDL checks the PCM length against that interval. With `--mute` the performance counter sets the pace and each picture expires when the next block is due. Both clocks stop during a pause.

On completion, the interpreter starts any excerpt shorter than the reserve, drains the queue and allows one more device buffer time for the last samples. Muted playback waits for the end of the last block. Cancellation closes the device directly, so Escape during a pause cannot restart the music. A queue that needs to drain but makes no progress for one second raises a device error.

Run the optional [SDL checks](tools/check_sdl.py) with Python 3 and an SDL2 build that includes the dummy video and disk audio drivers.

```sh
python3 -B tools/check_sdl.py
```

The checks play the first 35 ticks of each chapter in both cuts, the hidden starfield and excerpts of one, two and three ticks. They compare SDL's raw stereo output against the headless WAV exports, allowing silent padding at either end and requiring an uninterrupted match inside each interval. They also check muted pacing and a stalled audio device. These tests run without a display, speakers or reference archive.

### Measurements on the target Mac

The full windowed run used SDL 2.32.10 with Cocoa, Metal and CoreAudio on Apple silicon. The 60 Hz display gave SDL a 1,920 × 1,440 drawable. A temporary diagnostic build recorded performance counters at the SDL boundary, queue depth immediately before each submission and calls to `SDL_RenderPresent`. Preparation covers the Lean work between successive calls to the bridge, including conversion to RGB and PCM. The regular player has no tracing code.

| Full show | Measurement |
| --- | ---: |
| Fresh process to first completed presentation | 477 ms |
| Wall time including startup and shutdown | 985.26 s |
| Process CPU time, user plus system | 243.19 s |
| Peak resident memory / peak footprint | 428.7 / 480.4 MiB |
| Frame preparation, median / 99th percentile / maximum | 2.20 / 5.25 / 9.78 ms |
| Repaints submitted / skipped | 63,204 / 5,801 |
| Longest repaint interval across the 18 cuts | 24.39 ms |
| Smallest observed queue after startup | 655 stereo pairs |

All 69,005 steps submitted their expected audio in order. The queue drained the final 2,564 pairs and closed after 47,259,652 pairs in total. Every queue reading after startup and before the final drain showed data remaining. The consumed count stayed aligned to 512-pair device buffers. These observations cover SDL's queue. They cannot detect a fault further downstream or measure the exact moment the speakers emit a sample. Likewise a presentation call can be coalesced with another before display.

No preparation exceeded the 14.27 ms interval. Metal presentation could block for a refresh or more. At most two consecutive repaints were skipped. On the original two-block reserve, the terrain test ran short by three pairs. With three blocks, repeat runs of 1,450 ticks each in terrain and the city kept at least 561 and 641 pairs queued respectively. In a separate test a 105 ms stall exhausted the simulated queue. Playback recovered after two skipped repaints and submitted every block.

The full run preceded the final muted deadline and PCM length checks. A subsequent 500-tick terrain run submitted all 342,436 pairs. A 350-tick muted run took 4.999 s against a 4.994 s target. In separate runs, SDL events exercised Space, F, Escape and window close. Pausing preserved the queued samples, and quitting while paused left the device paused. Reading back the renderer confirmed centered 4:3 output to the nearest pixel with black borders in wide, tall and fullscreen windows.

## Repeating the video comparison

From the project root, run the [comparison tool](tools/compare.py) with Python 3, NumPy and the `zstd` command available. The [optional Lean interpreter](tools/Frames.lean) streams the normal show or the selected chapter. Neither the player nor `lake test` needs these comparison dependencies.

```sh
python3 tools/compare.py ~/Downloads/SRReference.zip --part glenz
python3 tools/compare.py ~/Downloads/SRReference.zip --part plzpart --split-at 24152
python3 tools/compare.py ~/Downloads/SRReference.zip
```

The [chapter table](ROADMAP.md#visual-measurements) uses frame order. The tool also reports the nearest timestamp on the nominal playback clock. With `--part`, `--split-at` starts a second measurement at the specified global tick. The example above separates the fields from the cube. Partial scans advance time and report the displayed differences on captured rows separately.

`Lit` restricts the comparison to pixels with color in either picture. `Error >3` counts pixels differing by more than three DAC levels in any channel. `Indices` and `DAC` count exact raw buffers and complete palettes, respectively. `Updates` counts palette replacements during a scan. `Sizes` counts complete pictures with different native dimensions before integer scaling.

## Source material

The 96 files in [assets](assets) total 3,318,140 bytes. The local project archive supplied the source data. The retail DOSBox run in `SRReference.zip` supplied timing measurements for the scene changes, illustrated credit pauses and audio clock. Lean computes the frames and music during playback. Neither archive is required at runtime.

The full show matches every displayed pixel in refresh order, including all captured rows of partial scans. The [measurement table](ROADMAP.md#visual-measurements) distinguishes displayed RGB from the original indices and DAC state. With nearest-timestamp pairing, 4,502 pictures differ from ticks 59,303 through 68,305 in the closing scroll. Its two-refresh row hold is intact. The slightly faster capture clock selects the next picture during part of the scroll, giving 99.75115% mean agreement across the full show.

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
