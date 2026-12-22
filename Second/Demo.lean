import Second.Prologue
import Second.Soundtrack
import Second.Show
import Second.Effects.Stars

namespace Second

/-- Each effect receives embedded data with its own checked dimensions. -/
def visuals : Visuals where
  landscape := Alku.scene Prologue.opening
  approach := Landing.scene Prologue.hangar Prologue.pad Embedded.lights
  impact := Pam.scene Prologue.explosion ⟨320,200,Prologue.pad,Embedded.lights⟩
  title := Embedded.title
  glenz := Glenz.scene Embedded.title Embedded.platform Embedded.platformPalette
  tunnel := Tunnel.scene Embedded.path Embedded.tunnel
  techno := Techno.scene Embedded.rings Embedded.mask Embedded.troll Soundtrack.barPeriod
  panic := PanicEnd.scene Embedded.troll
  portrait := Embedded.portrait
  plasma := Plasma.scene {
    narrow := Plasma.wave Embedded.narrow
    broad := Plasma.wave Embedded.broad
    phase := Plasma.levels Embedded.phase 128
    ramp := Plasma.levels Embedded.ramp 64 } Embedded.spline
  ice := Ice.scene Embedded.ice
  city := City.scene Embedded.ice
  logo := Embedded.logo

def demo := Show.mk visuals.timeline Soundtrack.full
private def shortFade {n : Nat} (t : Fin n) : Audio.Fade :=
  .ofScaled (min 128 (n - 1 - t.val) : Nat)

def shortDemo := Show.mk visuals.short (.cue 0 _ Embedded.song (gain := shortFade))

def hidden := Show.mk (Timeline.part "ddstars" Stars.scene) (.cue 0 _ (Embedded.Hidden.song.onDMA {}))

end Second
