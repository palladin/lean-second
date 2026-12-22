import Second.Effects.Alku
import Second.Effects.Landing
import Second.Effects.Pam
import Second.Effects.Balls
import Second.Effects.Glenz
import Second.Effects.City
import Second.Effects.Credits
import Second.Effects.Lens
import Second.Effects.Scroll
import Second.Effects.Terrain
import Second.Effects.PanicEnd
import Second.Effects.Plasma
import Second.Effects.Techno
import Second.Effects.Tunnel
import Second.Effects.Zoom
import Second.Playback

namespace Second

structure Visuals where
  landscape : Scene 5539 Unit
  approach : Scene 1555 Unit
  impact : Scene 379 Pam.State
  title : Logo.Picture
  glenz : Scene 3074 Glenz.State
  tunnel : Scene 1061 Tunnel.State
  techno : Scene 4006 Bars.State
  panic : Scene 440 PanicEnd.Memory
  portrait : Zoom.Portrait
  plasma : Scene 4718 (Unit × Cube.State)
  ice : Scene 785 Unit
  city : Scene 3912 City.State
  logo : Logo.Picture

namespace Visuals

private def shortBalls := Balls.scene.map fun t frame =>
  if t.val < 32 then frame.tint (.blend .white (128 - 4*t.val)) else frame

def timeline (s : Visuals) :=
  Timeline.draw "alku" s.landscape
    |>.seq (.draw "u2a" s.approach)
    |>.seq (.part "pam" s.impact)
    |>.seq (.draw "beglogo" (Logo.title s.title))
    |>.seq (.part "glenz" s.glenz)
    |>.seq (.part "tunneli" s.tunnel)
    |>.seq (.part "techno" s.techno)
    |>.seq (.part "panicend" s.panic)
    |>.seq (.draw "mntscrl" Scroll.forest)
    |>.seq (.draw "lnszoom" (Lens.scene s.portrait))
    |>.seq (.part "plzpart" s.plasma)
    |>.seq (.part "minvball" Balls.complete)
    |>.seq (.draw "rayscrl" Scroll.water)
    |>.seq (.part "sinfld" Terrain.scene)
    |>.seq (.draw "jplogo" s.ice)
    |>.seq (.part "u2e" s.city)
    |>.seq (.draw "endlogo" (City.closing s.logo))
    |>.seq (.draw "cred" Credits.credits)
    |>.seq (.draw "endscrl" Credits.roll)

/-- The original five-part cut fades the title directly into the tunnel. -/
def short (s : Visuals) :=
  let opening : Scene 534 Unit := Logo.reveal s.title 42
  let closing : Scene 440 Unit := Logo.reveal s.logo 47
  Timeline.draw "beglogo" (opening.fadeOut 48)
    |>.seq (.part "tunneli" s.tunnel)
    |>.seq (.draw "lnszoom" (Zoom.scene s.portrait))
    |>.seq (.part "minvball" shortBalls)
    |>.seq (.draw "endlogo" (closing.fadeOut 64))

end Visuals
end Second
