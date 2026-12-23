# Second Reality in Lean — finish checklist

**Estimated readiness for 1.0 is 90%.** All 19 chapters play. The explosion accounts for about 39% of the remaining difference in mean pixel agreement. The biggest unverified part of the player is an uninterrupted run on a real display and audio device.

This plan targets a faithful, maintainable Lean port on the current macOS and SDL2 setup. Keep rendering and mixing pure, give effects typed inputs, and keep device I/O in the interpreters. Byte-for-byte proof, cycle-accurate PC emulation and additional platforms are outside this milestone.

## How the estimate works

The weights reflect the importance of each area to this port. The estimate rose from 85% at `0ecb12d` to 88% after the comparison tool and Glenz changes, to 89% after Plasma and the cube, and to 90% after particles and the tunnel. Each open item below accounts for one remaining point. The items vary in effort, so the score cannot predict hours left.

| Area | Earned | Weight | Evidence | Open items |
| --- | ---: | ---: | --- | --- |
| Show and composition | 20 | 20 | All chapters, five-scene cut and hidden starfield play. Scene boundaries and audio blocks share the indexed timeline. | — |
| Lean model and assets | 19 | 20 | Original formats are decoded at build time. Typed assets, bounded arithmetic, coordinate spaces, page states and checked glass bank ownership reach the renderer. | 8 |
| Visual fidelity and scheduling | 23 | 25 | The particles, tunnel, Plasma and cube, terrain, city and illustrated credits match every complete captured picture. The glass palette matches throughout the active drawing loop. | 6–7 |
| Music and synchronization | 13 | 15 | Both modules play. Chapter audio matches continuous playback. The full show produces 47,259,652 stereo pairs at 48 kHz. | 9–10 |
| Regression testing | 9 | 10 | Clean build, rejection tests for malformed inputs, full headless runs, selected splice tests and repeatable video comparisons. | 11 |
| Live player and delivery | 6 | 10 | Local app, controls, chapter selection, snapshot and WAV export exist. SDL smoke tests passed with dummy devices. | 12–15 |
| **Total** | **90** | **100** | | **10 open** |

## Checklist in recommended order

### Visuals and Lean design

- [x] **1. Make the comparison repeatable.** The [optional comparison](tools/compare.py) streams the full show or a chapter. It reports both timing methods, row counts, raster sizes, palette updates and index matches. The archive stays out of normal builds and tests.
- [x] **2. Encode [Glenz palette ownership](Second/Glenz/Schedule.lean).** All 1,589 draws fit within the 15 banks. Lean checks exclusive ownership and face visibility. Tests cover release, reuse, a peak of 13 live banks during traversal and exhaustion on a synthetic sixteenth face.
- [x] **3. Correct the glass solids.** Fixed checkerboard sampling, page writes, palette timing and two-refresh draws. Tick 9,309 now matches exactly. Tests cover winding, signed arithmetic, shading and XOR edges. The [scanout estimate](PORTS.md#glenz) leaves 494 pictures with small timing differences.
- [x] **4. Correct [Plasma](Second/Effects/Plasma.lean) and the [cube](Second/Effects/Cube.lean).** [Calibrated](PORTS.md#plasma-and-the-cube) the four passes against scanout. Fixed the split and the cube's texture quantization and register carries. Tests cover pan, palette carry, row repeats and the join at tick 24,152. Both halves match every complete picture and all 150 recorded rows at tick 21,514.
- [x] **5. Correct particles and tunnel trails.** Fixed the [launch order and erases](Second/Effects/Balls.lean), [tunnel depth range and clipping](Second/Effects/Tunnel.lean) and [first-band timing](PORTS.md#measuring-scanout). Both chapters match every displayed pixel, raw index and palette entry in all complete captures, including the union of lit areas. All 300 recorded rows at tick 26,157 match.
- [ ] **6. Fix visible cuts and flashes.** Focus on the explosion, title, CRT collapse and video mode changes. Compare page contents separately from palette writes. Review all 18 chapter boundaries and investigate the two differing partial scans at ticks 15,792 and 38,188.
- [ ] **7. Review the remaining chapter differences.** Use the table below to check each residual at normal speed and frame by frame. Fix reproducible algorithm or timing errors. Record the tick range, effect and reason for any accepted capture-specific difference. Keep the matching chapters stable.
- [ ] **8. Finish the type and composition review.** Plasma stages, pan, per-row store counts and the cube’s visible-face rank now have finite types. Review the remaining effects for intentional word wrap, exact arithmetic, clamping and sentinel values. Preserve meaningful absence such as an off-screen point or a missing tracker event. Keep source parsing in [AssetCompiler](CompileAssets.lean) and device calls outside scenes.

### Audio and regression coverage

- [ ] **9. Check tracker and mixer fidelity against the recording.** Compare both modules at a common sample rate with one documented origin. Cover note delays, retriggers, pitch and volume slides, loop boundaries, stereo balance, clipping and resampling. Listen to the largest differences and add small tests for confirmed errors.
- [ ] **10. Verify music-to-picture timing.** Check the two module restarts, reprise at order 18, jump to order 33, major visual beats, final fade and silence. Measure drift at the beginning, middle and end. Keep the nominal playback clock and recording timestamps explicit.
- [ ] **11. Extend [automated checks](Tests.lean).** Compare video after seeking with sequential playback at every chapter start, both sides of each cut and representative mid-scene states. Retain the existing audio splice and malformed-asset tests. Exercise the short cut and hidden starfield independently. Add focused tests for the fixes above without requiring the reference archive.

### Live playback and delivery

- [ ] **12. Exercise the [SDL player](native/sdl.c) on real devices.** Run the full show with audio and check muted timing, pause and resume, resize, fullscreen, aspect ratio, chapter starts, early exit and normal shutdown. Check that the last queued audio plays and no transition freezes.
- [ ] **13. Measure performance on the target Mac.** Record cold startup, peak memory, frame times, skipped repaints and audio underruns. Investigate sustained misses against the 14.27 ms refresh interval. Repeat on the heaviest scenes and verify that playback recovers without losing simulation or audio steps.
- [ ] **14. Reproduce the app from a clean checkout.** Document or script the package build. Launch outside the source directory without the source assets or reference archive. Verify dependencies, app signature, controls, `--list`, invalid arguments, snapshot and WAV output. Include the [original notice](notices/FutureCrew-UNLICENSE.txt) and review attribution.
- [ ] **15. Close out the release.** Keep the [README](README.md) placeholder until release preparation. Then add concise build, run and control instructions. Update [PORTS.md](PORTS.md) with the final measurements and known limits. Run `lake build second tests`, `lake test` and the real-device checks on the same revision. Record the revision and results.

## Visual measurements

**99.95900%** average pixel agreement by refresh order. **64,464 of 68,993** complete pictures match at every displayed pixel (93.44%). These measurements describe the picture only. They do not measure music quality, code quality or release readiness.

At `0ecb12d`, agreement was 99.26% with 55,295 exact pictures. Glenz added 1,216 exact pictures, then Plasma and the cube added 4,579. At `113698b`, agreement reached 99.91464% with 61,090 exact pictures. The particle and tunnel changes added 3,374 more. All other chapters kept their exact-picture counts.

The last numeric column gives a global, zero-based tick with the highest differing pixel fraction in that chapter. A dash means every compared picture matched.

| Chapter | Exact / compared | Mean pixel match | Inspect tick | Follow-up |
| --- | ---: | ---: | ---: | --- |
| `alku` | 5,022 / 5,539 | 99.90% | 2,494 | Check caption fades and the last pan. In 513 of 517 differing frames the pixel indices already agree. |
| `u2a` | 1,550 / 1,554 | >99.99% | 5,613 | Check the mode change and final page clear. Only 59 pixels differ across four frames. |
| `pam` | 360 / 379 | 97.07% | 7,289 | Align the explosion’s page flips and flashes. Some differing frames have identical indices. |
| `beglogo` | 173 / 174 | 99.43% | 7,505 | Check the white hold and the first visible title during the resolution change. |
| `glenz` | 2,579 / 3,073 | 99.97% | 10,564 | Residuals occur between ticks 8,632 and 10,664 where scanout catches a span in progress. At worst 658 of 64,000 pixels differ. |
| `tunneli` | 1,061 / 1,061 | 100% | — | Preserve depth 74 entry, clipped erase addresses and scanout. Lit agreement rose from 79.63% to 100%. |
| `techno` | 3,989 / 4,005 | 99.96% | 13,041 | Inspect the 16 differing frames around the bars, ring updates and handoff. |
| `panicend` | 86 / 439 | 99.42% | 15,790 | Inspect the first three frames at ticks 15,789–15,791, then the fading point. |
| `mntscrl` | 155 / 2,024 | 99.94% | 18,240 | Check the order of the three passes, text placement and final fade over the forest. |
| `lnszoom` | 3,114 / 3,185 | 99.98% | 19,441 | Keep the verified portrait. Review 70 lens frames and the single differing zoom frame. |
| `plzpart` | 4,717 / 4,717 | 100% | — | Plasma improved from 127 to 2,713 exact pictures. The cube improved from 11 to 2,004. Keep the four-pass timing and texture carry tests. |
| `minvball` | 2,571 / 2,571 | 100% | — | Preserve the shuffled launch cursor, shadow and body restore order and tripled rows at entry. |
| `rayscrl` | 984 / 2,074 | 99.83% | 30,365 | Check the water map’s one-column offset, layer order and text cadence. |
| `sinfld` | 2,059 / 2,059 | 100% | — | Preserve the three-refresh terrain cadence and check the outgoing mode switch. |
| `jplogo` | 701 / 785 | 99.98% | 33,074 | Check spring extremes, edge sampling and the display inherited by the city. |
| `u2e` | 3,911 / 3,911 | 100% | — | Preserve the calibrated four-page schedule, clipping and final flash. |
| `endlogo` | 626 / 628 | >99.99% | 38,187 | Inspect the two differing frames at the cut into illustrated credits. |
| `cred` | 7,766 / 7,766 | 100% | — | Preserve all 21 cards, captions and measured pauses. |
| `endscrl` | 23,040 / 23,049 | >99.99% | 45,957 | Review nine differing frames at the ends. Separate clock drift from the two-refresh row hold. |

### Measurement method and limits

Run `python3 tools/compare.py ~/Downloads/SRReference.zip` from the repository root with NumPy and the `zstd` executable installed. Append `--part glenz` to measure a single chapter. The [video interpreter](tools/Frames.lean) uses the player's timeline and renders frames without SDL.

- Pair Lean tick zero with video record 356 at 5.102676 seconds in the supplied DOSBox capture. Compare 69,005 records starting there, preserving the positions of 12 partial scans and excluding them from whole-picture scores.
- Compare the recorded rows of partial scans separately. Ten match exactly. At tick 15,792 the CRT collapse differs at 3,744 of 32,000 displayed pixels. At tick 38,188 the closing logo differs at 2,249 of 96,000.
- Apply 34 palette replacements before their specified rows. Compare six-bit RGB after palette lookup. Repeat pixels by integer factors to compare equivalent display sizes. There were 2,046 differing raster sizes, including 2,000 zoom pictures. Equal displayed colors can come from different underlying buffers.
- Compute each picture’s matching fraction, then average the fractions. Counting only the union of colored regions gives 99.89% agreement. The long final scroll contributes 23,049 complete pictures. Before the illustrated credits the mean is 99.93%.
- Pairing by the nearest timestamp at 70.086 Hz gives 99.71% mean pixel agreement. The two pairings diverge late in the scroll. Track both to separate the rendered image from clock drift.
- The recording supplied the [flight timing estimates](timing), informed the [Glenz cost model](Second/Glenz/Raster.lean) and was used to calibrate the [Plasma writer](tools/calibrate_plasma.py) and [dot scanout](tools/calibrate_dots.py). It measures one DOSBox configuration. The short cut and the 8,000-refresh hidden starfield are outside this full-show comparison.

**Ready for 1.0** means the checklist is closed, all three playback modes pass, the complete show runs smoothly with synchronized audio on the target Mac, and remaining visible differences are understood and documented. Exact equality with every pixel of one recording is optional.
