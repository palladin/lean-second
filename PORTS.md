# Second Reality references

[Future Crew’s 1993 demo](https://github.com/mtuomi/SecondReality) is the source of the artwork, motion tables and tracker music in [assets](assets). The [original notice](notices/FutureCrew-UNLICENSE.txt) accompanies those files.

## Ports we studied

| Project | What we looked at |
| --- | --- |
| [Second Reality++](https://github.com/XorJS/SecondRealityPlusPlus/tree/4079ed0b07bdbc8728b01f29b1e36f21ca3e3e0c) | Tunnel clipping, portrait sampling and audio timing on modern hardware |
| [second-reality-js](https://github.com/covalichou/second-reality-js) | Describing effects as readable functions and aligning scenes with music |
| [SecondRealityRust](https://github.com/waffleking32/SecondRealityRust/tree/906a8a31442a4ee9bc80cd6ff740f297ebb18b3c) by Eric Webster | Tick rate, tunnel shading, particle motion and chapter selection |
| [SecondRealityW32](https://github.com/ConspiracyHu/SecondRealityW32) by Conspiracy | Early native reconstruction, tracker playback and the origins of the C++ port |

## The Lean implementation

[Scenes](Second/Scene.lean) compose by adding their durations. The [clock](Second/Time.lean) assigns each frame an exact interval of stereo samples. [Playback](Second/Playback.lean) sends those frames and samples to either SDL2 or a headless interpreter.

The [tunnel](Second/Effects/Tunnel.lean) computes the visible rings from their ages. The [particle scene](Second/Effects/Balls.lean) joins four launch sequences and computes the camera angle directly from the local tick. The [tracker](Second/Audio/Player.lean) mixes the original module in Lean.
