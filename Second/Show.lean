import Second.Effects.Balls
import Second.Effects.Logo
import Second.Effects.Tunnel
import Second.Effects.Zoom
import Second.Playback

namespace Second

structure Visuals where
  opening : Logo.Picture
  tunnel : Scene 1061 Tunnel.State
  zoom : Scene 2000 Unit
  closing : Logo.Picture

def Visuals.timeline (s : Visuals) :=
  let opening : Scene 534 Unit := Logo.reveal s.opening 42
  let closing : Scene 440 Unit := Logo.reveal s.closing 47
  let balls := Balls.scene.map fun t frame =>
    if t.val < 32 then frame.tint (.blend .white (128 - 4*t.val)) else frame
  Timeline.part "beglogo" (opening.fadeOut 48)
    |>.seq (.part "tunneli" s.tunnel)
    |>.seq (.part "lnszoom" s.zoom)
    |>.seq (.part "minvball" balls)
    |>.seq (.part "endlogo" (closing.fadeOut 64))

/-- The selected tracker rows must cover the entire composed timeline. -/
structure Show extends Visuals where
  song : Audio.Song 1636
  covered : toVisuals.timeline.samples ≤ song.duration

end Second
