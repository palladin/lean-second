import ShowAssets
import Second.Soundtrack
import Second.Show
import Second.Effects.Stars

namespace Second

/-- Each effect receives embedded data with its own checked dimensions. -/
def visuals : Visuals where
  landscape := Alku.scene Embedded.opening
  approach := Landing.scene Embedded.hangar Embedded.pad Embedded.lights
    Embedded.landingCosts (Alku.horizon Embedded.opening)
  impact := Pam.scene Embedded.explosion ⟨320,200,Embedded.pad,Embedded.lights⟩
  title := Embedded.title
  glenz := Glenz.scene Embedded.title Embedded.platform Embedded.glassScan
  tunnel := Tunnel.scene Embedded.tunnel Embedded.tunnelScan
  techno := Techno.scene Embedded.rings Embedded.troll Soundtrack.barPeriod
  panic := PanicEnd.scene Embedded.troll
  portrait := Embedded.portrait
  plasma := Plasma.scene Embedded.plasma Embedded.plasmaCosts
  balls := Balls.scene Embedded.ballScan
  ice := Ice.scene Embedded.ice
  city := City.scene Embedded.ice
  logo := Embedded.logo

def demo := Show.mk visuals.timeline Soundtrack.full
private def shortFade {n : Nat} (t : Fin n) : Audio.Fade :=
  .ofScaled (min 128 (n - 1 - t.val) : Nat)

def shortDemo := Show.mk visuals.short (.cue 0 _ Embedded.song (gain := shortFade))

def hidden := Show.mk (Timeline.part "ddstars" Stars.scene) (.cue 0 _ (Embedded.Hidden.song.onDMA {}))

end Second
