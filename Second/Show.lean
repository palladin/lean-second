import Second.Timeline
import Second.Effects.City
import Second.Effects.Credits
import Second.Effects.Glenz
import Second.Effects.Lens
import Second.Effects.Pam
import Second.Effects.Techno
import Second.Effects.Scroll
import Second.Effects.Terrain
import Second.Effects.Zoom

namespace Second

structure Visuals where
  arrival : Landing.Arrival
  explosion : Pam.Art
  title : Logo.Picture
  platform : Platform
  glassScan : Glenz.Timing
  tunnel : Scene 1061
  rings : Techno.Maps
  troll : Logo.BankedPicture
  barPeriod : Period .source
  portrait : Zoom.Portrait
  plasma : Scene 4718
  balls : Scene 2580
  finale : City.Finale

namespace Visuals

/-- Inputs shared across a cut have a single binding in the edit. -/
def impact (s : Visuals) := Pam.scene s.explosion s.arrival
def glenz (s : Visuals) := Glenz.scene s.title s.platform s.glassScan
def techno (s : Visuals) := Techno.scene s.rings s.troll.toPicture s.barPeriod
def panic (s : Visuals) := PanicEnd.scene s.troll

private def shortBalls (s : Visuals) := s.balls.map fun t frame =>
  if t.val < 32 then frame.tint (.blend .white (128 - 4*t.val)) else frame

def timeline (s : Visuals) :=
  Timeline.part .alku s.arrival.landscape
    |>.seq (.part .u2a s.arrival.approach)
    |>.seq (.part .pam s.impact)
    |>.seq (.part .beglogo (Logo.title s.title))
    |>.seq (.part .glenz s.glenz)
    |>.seq (.part .tunneli s.tunnel)
    |>.seq (.part .techno s.techno)
    |>.seq (.part .panicend s.panic)
    |>.seq (.part .mntscrl Scroll.forest)
    |>.seq (.part .lnszoom (Lens.scene s.portrait))
    |>.seq (.part .plzpart s.plasma)
    |>.seq (.part .minvball (s.balls.take 2572))
    |>.seq (.part .rayscrl Scroll.water)
    |>.seq (.part .sinfld Terrain.scene)
    |>.seq (.part .jplogo s.finale.ice)
    |>.seq (.part .u2e s.finale.city)
    |>.seq (.part .endlogo s.finale.endLogo)
    |>.seq (.part .cred Credits.credits)
    |>.seq (.part .endscrl Credits.roll)

/-- The full edit plays every tunnel frame, starting at its first tick. -/
theorem tunnel_shown (s : Visuals) : s.timeline.Shows 10722 s.tunnel := by
  unfold timeline
  repeat first | exact .right .whole | apply Timeline.Shows.left

/-- The original five-part cut fades the title directly into the tunnel. -/
def short (s : Visuals) :=
  let opening : Scene 534 := Logo.reveal s.title 42
  let closing : Scene 440 := Logo.reveal s.finale.logo 47
  Timeline.part .beglogo (opening.fadeOut 48)
    |>.seq (.part .tunneli s.tunnel)
    |>.seq (.part .lnszoom (Zoom.scene s.portrait))
    |>.seq (.part .minvball s.shortBalls)
    |>.seq (.part .endlogo (closing.fadeOut 64))

/-- All choices of artwork for this edit share one static plan. -/
private def planOf {p : Plan n} (_ : Visuals → Timeline p) := p

def fullPlan := planOf timeline
def shortPlan := planOf short

/-- Looking up any local tick by the chapter name gives that same picture. -/
theorem tunnel_frameAt (s : Visuals) (t : Fin 1061) :
    s.timeline.video.frameAt (fullPlan.cue .tunneli t.val
      (fits := Nat.lt_of_lt_of_le t.isLt (by decide +kernel))) = s.tunnel.frameAt t :=
  s.tunnel_shown.frameAt t

end Visuals
end Second
