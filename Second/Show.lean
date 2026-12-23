import Second.Effects.Alku
import Second.Effects.Landing
import Second.Effects.Pam
import Second.Effects.Balls
import Second.Effects.Glenz
import Second.Effects.City
import Second.Effects.Credits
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
  landscape : Scene 5539
  approach : Scene 1555
  impact : Scene 379
  title : Logo.Picture
  glenz : Scene 3074
  tunnel : Scene 1061
  techno : Scene 4006
  panic : Scene 440
  portrait : Zoom.Portrait
  plasma : Scene 4718
  balls : Scene 2580
  ice : Scene 785
  city : Scene 3912
  logo : Logo.Picture

namespace Visuals

private def shortBalls (s : Visuals) := s.balls.map fun t frame =>
  if t.val < 32 then frame.tint (.blend .white (128 - 4*t.val)) else frame

def timeline (s : Visuals) :=
  Timeline.part "alku" s.landscape
    |>.seq (.part "u2a" s.approach)
    |>.seq (.part "pam" s.impact)
    |>.seq (.part "beglogo" (Logo.title s.title))
    |>.seq (.part "glenz" s.glenz)
    |>.seq (.part "tunneli" s.tunnel)
    |>.seq (.part "techno" s.techno)
    |>.seq (.part "panicend" s.panic)
    |>.seq (.part "mntscrl" Scroll.forest)
    |>.seq (.part "lnszoom" (Lens.scene s.portrait))
    |>.seq (.part "plzpart" s.plasma)
    |>.seq (.part "minvball" (s.balls.take 2572))
    |>.seq (.part "rayscrl" Scroll.water)
    |>.seq (.part "sinfld" Terrain.scene)
    |>.seq (.part "jplogo" s.ice)
    |>.seq (.part "u2e" s.city)
    |>.seq (.part "endlogo" (City.closing s.logo))
    |>.seq (.part "cred" Credits.credits)
    |>.seq (.part "endscrl" Credits.roll)

/-- The original five-part cut fades the title directly into the tunnel. -/
def short (s : Visuals) :=
  let opening : Scene 534 := Logo.reveal s.title 42
  let closing : Scene 440 := Logo.reveal s.logo 47
  Timeline.part "beglogo" (opening.fadeOut 48)
    |>.seq (.part "tunneli" s.tunnel)
    |>.seq (.part "lnszoom" (Zoom.scene s.portrait))
    |>.seq (.part "minvball" s.shortBalls)
    |>.seq (.part "endlogo" (closing.fadeOut 64))

end Visuals
end Second
