# Second Reality in Lean — finish checklist

**Estimated readiness for 1.0 is 99%.** All 19 chapters match the supplied recording in refresh order at every displayed pixel we can compare. The [soundtrack comparison](PORTS.md#measuring-the-soundtrack) covers both modules and the final fade. The [live run](PORTS.md#measurements-on-the-target-mac) completed all 69,005 ticks on the target Mac. The [local app](PORTS.md#building-the-macos-app) builds from a clean checkout. Release preparation remains open.

This plan targets a faithful, maintainable Lean port on the current macOS and SDL2 setup. Keep rendering and mixing pure, give effects typed inputs, and keep device I/O in the interpreters. Byte-for-byte proof, cycle-accurate PC emulation and additional platforms are outside this milestone.

## How the estimate works

The weights reflect the importance of each area to this port. The estimate rose from 85% at `0ecb12d` to 92% after the visual corrections at `437f509`, 94% after the type review at `840ae23`, 96% after the soundtrack checks at `6b7161a` and 98% after live playback and performance checks at `902152f`. Packaging adds one point. The final point covers release preparation. The score cannot predict hours left.

| Area | Earned | Weight | Evidence | Open items |
| --- | ---: | ---: | --- | --- |
| Show and composition | 20 | 20 | All chapters, five-scene cut and hidden starfield play. Scene boundaries and audio blocks share the indexed timeline. | — |
| Lean model and assets | 20 | 20 | Build-time asset decoding, typed arithmetic and clipping, bounded scene clocks, page states and checked glass bank ownership. | — |
| Visual fidelity and scheduling | 25 | 25 | All 68,993 complete pictures and every recorded row of 12 partial scans match in refresh order. All 18 cuts checked. | — |
| Music and synchronization | 15 | 15 | Both modules and the reprise measured against the recording. The 47,259,652 output pairs preserve chapter audio, module changes and the final cutoff. | — |
| Regression testing | 10 | 10 | Clean build, malformed input checks, full headless runs, 75 video seeks, chapter audio comparisons and repeatable video measurements. | — |
| Live player and delivery | 9 | 10 | Full run on Metal and CoreAudio, control and timing checks, SDL output comparisons and a standalone app built from a clean checkout. | 15 |
| **Total** | **99** | **100** | | **1 open** |

## Checklist in recommended order

### Visual fidelity

- [x] **1. Make the comparison repeatable.** The [optional comparison](tools/compare.py) streams the full show or a chapter. It reports both timing methods, row counts, raster sizes, palette updates and index matches. The archive stays out of normal builds and tests.
- [x] **2. Encode [Glenz palette ownership](Second/Glenz/Schedule.lean).** All 1,589 draws fit within the 15 banks. Lean checks exclusive ownership and face visibility. Tests cover release, reuse, a peak of 13 live banks during traversal and exhaustion on a synthetic sixteenth face.
- [x] **3. Correct the glass solids.** Fixed checkerboard sampling, page writes, palette timing and two-refresh draws. Tick 9,309 now matches exactly. Tests cover winding, signed arithmetic, shading and XOR edges. The [band measurements](PORTS.md#glenz) in item 7 resolve the last 494 pictures.
- [x] **4. Correct [Plasma](Second/Effects/Plasma.lean) and the [cube](Second/Effects/Cube.lean).** [Calibrated](PORTS.md#plasma-and-the-cube) the four passes against scanout. Fixed the split and the cube's texture quantization and register carries. Tests cover pan, palette carry, row repeats and the join at tick 24,152. Both halves match every complete picture and all 150 recorded rows at tick 21,514.
- [x] **5. Correct particles and tunnel trails.** Fixed the [launch order and erases](Second/Effects/Balls.lean), [tunnel depth range and clipping](Second/Effects/Tunnel.lean) and [first-band timing](PORTS.md#measuring-scanout). Both chapters match every displayed pixel, raw index and palette entry in all complete captures, including the union of lit areas. All 300 recorded rows at tick 26,157 match.
- [x] **6. Fix visible cuts and flashes.** Aligned page swaps and palette latches in the explosion and title. Fixed the CRT aperture, pulse, video mode switches and credit setup. Checked all 18 chapter boundaries. The [cuts and flashes](PORTS.md#cuts-and-flashes) now match all 100 recorded rows at tick 15,792 and all 300 at tick 38,188.
- [x] **7. Review the remaining chapter differences.** Compared all pictures frame by frame. A headless replay paced at 70.086 Hz covered 7,902 refreshes, including all 4,529 previously differing pictures, the two differing partial scans and all 18 cuts. The six previously matching chapters stayed exact. The [timing measurements](PORTS.md#measuring-the-glass-projected-text-and-lens) reproduce from the untimed writers. Only the alternative timestamp pairing shows a visible difference, detailed below.

### Lean design

- [x] **8. Finish the type and composition review.** [Documented](PORTS.md#scene-boundaries-and-arithmetic) arithmetic, wrapping, clamping and clipping. The credits compose scenes of unequal lengths. Projection writes use a bounded clock, and the tunnel and ice cache distinguish real states. Asset parsing stays in [AssetCompiler](CompileAssets.lean) and device calls stay outside scenes. Native video output was unchanged across 69,005 ticks.

### Audio and regression coverage

- [x] **9. Check tracker and mixer fidelity against the recording.** [Compared](tools/compare_audio.py) 43,419,806 stereo pairs at 44.1 kHz from one origin. Auditioned the largest errors and corrected vibrato, pitch and volume slides, sample offsets, retriggers and buffer timing. [Tests](Tests.lean) cover delays, loops, clipping, panning and resampling.
- [x] **10. Verify music-to-picture timing.** Measured both restart gaps, the reprise at order 18, the jump to order 33 and the final fade. At 14 audible landmarks the best local alignment was zero whole samples. The recording’s video timestamps gain 8.3 ms by the fade on the nominal 70.086 Hz clock. Final silence begins at the same pair on the comparison clock.
- [x] **11. Extend [automated checks](Tests.lean).** Compared dimensions, indices and palettes after seeking with sequential playback at each chapter’s first, middle and last tick. This covers both sides of every cut in 57 checks for the full show, 15 for the short cut and three for the starfield. The suite also checks arithmetic, display wrap, scene composition, audio splices and malformed assets without the reference archive.

### Live playback and delivery

- [x] **12. Exercise the [SDL player](native/sdl.c) on real devices.** Played the full show with sound. Checked the muted clock, pause and resume, resize, fullscreen, 4:3 borders, early exit and final drain. The [SDL tests](tools/check_sdl.py) check every chapter start, very short clips, the starfield and a stalled device.
- [x] **13. Measure performance on the target Mac.** [Measured](PORTS.md#measurements-on-the-target-mac) startup, memory, frame times, skipped repaints and queue depth. Increased the reserve to three refreshes after a shortage in terrain. Both the full show and the terrain and city repeats kept audio queued. A simulated stall recovered without losing any simulation or audio steps.
- [x] **14. Reproduce the app from a clean checkout.** [`lake run app`](PORTS.md#building-the-macos-app) builds, signs and checks the bundle. The relocated copy passed controls, chapter lists, invalid arguments, snapshot, WAV and 28 SDL audio comparisons. Verified system-only dynamic dependencies and included the original Future Crew, Lean and SDL2 notices.
- [ ] **15. Close out the release.** Keep the [README](README.md) placeholder until release preparation. Then add concise build, run and control instructions. Update [PORTS.md](PORTS.md) with the final measurements and known limits. Run `lake build second tests`, `lake test` and the real-device checks on the same revision. Record the revision and results.

## Visual measurements

**68,993 of 68,993 complete pictures match every displayed pixel in refresh order.** The 12 partial scans also match on every recorded row. These figures measure six-bit RGB after palette lookup and integer scaling. Matching colors can come from different pixel indices, unused palette entries or raster dimensions.

The original measurement at `0ecb12d` had 55,295 exact pictures. The glass, Plasma, cube, particle and tunnel corrections brought this to 64,464 at `966d102`. The final visual pass resolved the remaining 4,529. The table counts complete pictures only. The last two numeric columns count identical native index buffers and complete palettes, respectively.

| Chapter | Exact displayed / compared | Indices | DAC | What the comparison covers |
| --- | ---: | ---: | ---: | --- |
| `alku` | 5,539 / 5,539 | 5,405 | 5,419 | Lettering fade endpoints, scrolling credits and final pan. |
| `u2a` | 1,554 / 1,554 | 1,552 | 1,485 | Landscape transfer, last VGA plane and ship clear. |
| `pam` | 379 / 379 | 378 | 379 | Alternating explosion pages and independently timed palette writes. |
| `beglogo` | 174 / 174 | 167 | 0 | Near-white hold, white flash and row doubling. |
| `glenz` | 3,073 / 3,073 | 3,073 | 2,669 | Four bands of span writes, checkerboard and DAC bank reuse. |
| `tunneli` | 1,061 / 1,061 | 1,061 | 1,061 | Depth 74 entry, clipped erases and first-band timing. |
| `techno` | 4,005 / 4,005 | 3,981 | 24 | Last ring pan, collapsed rectangles and troll handoff. |
| `panicend` | 439 / 439 | 439 | 439 | VGA memory wrap, stride, line squeeze and fading point. |
| `mntscrl` | 2,024 / 2,024 | 2,010 | 2,022 | Three projection passes, last held page and mid-scan clear. |
| `lnszoom` | 3,185 / 3,185 | 1,188 | 1,186 | Retail portrait, outside-in lens rows and delayed line doubling. |
| `plzpart` | 4,717 / 4,717 | 4,639 | 4,716 | All 2,713 Plasma and 2,004 cube pictures, including their join. |
| `minvball` | 2,571 / 2,571 | 2,571 | 2,571 | Shuffled launch order, overlapping erases and first-band writes. |
| `rayscrl` | 2,074 / 2,074 | 2,046 | 2,045 | Water map offset and timing of the three passes. |
| `sinfld` | 2,059 / 2,059 | 2,045 | 0 | Terrain cadence and outgoing mode switch. |
| `jplogo` | 785 / 785 | 785 | 0 | Spring reversals, cached rows and city handoff. |
| `u2e` | 3,911 / 3,911 | 3,911 | 3,886 | Four-page schedule, clipping and final flash. |
| `endlogo` | 628 / 628 | 619 | 627 | Odd field of the first caption during the mode switch. |
| `cred` | 7,766 / 7,766 | 7,766 | 7,561 | All 21 illustrations, captions and measured pauses. |
| `endscrl` | 23,049 / 23,049 | 23,049 | 0 | First font row, two-refresh scroll and text cursor. |
| **Total** | **68,993 / 68,993** | **66,685** | **36,090** | **19 chapters** |

### Measurement method and limits

Run `python3 tools/compare.py ~/Downloads/SRReference.zip` from the repository root with NumPy and the `zstd` executable installed. Append `--part glenz` to measure a single chapter. The [video interpreter](tools/Frames.lean) uses the player's timeline and renders frames without SDL.

- Pair Lean tick zero with video record 356 at 5.102676 seconds. Preserve all 69,005 records and exclude the 12 partial scans from whole-picture scores. All 640,000 displayed pixels in their recorded rows agree. The missing 1,750 rows cannot be checked.
- Apply 34 recorded palette replacements before their specified rows. Compare displayed colors after repeating pixels by integer factors where needed. There are 2,005 complete pictures with different raster sizes, including 1,996 zoom pictures. Agreement over the union of lit areas is also 100%.
- Pairing by nearest timestamp at 70.086 Hz gives **99.75115%** mean pixel agreement. From ticks **59,303–68,305**, this pairing selects a different visible row on 4,502 pictures of the final scroll. The slightly faster recording clock crosses half a refresh of drift. Each row still lasts two refreshes in both sequences, so the player retains its nominal clock.
- The recording supplied [flight estimates](timing), [Plasma timing](tools/calibrate_plasma.py), [particle and tunnel timing](tools/calibrate_dots.py) and [band deadlines](tools/calibrate_bands.py). This measures the same DOSBox configuration used for calibration. A separate capture can differ. The short cut and the 8,000-refresh hidden starfield are outside this full-show comparison.

**Ready for 1.0** means the checklist is closed, all three playback modes pass, the complete show runs smoothly with synchronized audio on the target Mac, and remaining visible differences are understood and documented. Exact equality with every pixel of one recording is optional.
