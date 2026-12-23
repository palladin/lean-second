import ShowAssets
import Second.Playback
import Second.Show
import Second.Soundtrack
import Second.Effects.Balls
import Second.Effects.Ice
import Second.Effects.Plasma
import Second.Effects.Stars
import Second.Effects.Tunnel

namespace Second

/-- Each effect receives embedded data with its own checked dimensions. -/
def visuals : Visuals where
  arrival := Landing.prepare Embedded.opening Embedded.hangar Embedded.pad
    Embedded.lights Embedded.landingCosts
  explosion := Embedded.explosion
  title := Embedded.title
  platform := Embedded.platform
  glassScan := Embedded.glassScan
  tunnel := Tunnel.scene Embedded.tunnel Embedded.tunnelScan
  rings := Embedded.rings
  troll := Embedded.troll
  barPeriod := Soundtrack.barPeriod
  portrait := Embedded.portrait
  plasma := Plasma.scene Embedded.plasma Embedded.plasmaScan
  balls := Balls.scene Embedded.ballScan
  finale := City.finale (Ice.prepare Embedded.ice) Embedded.logo

def demo := Show.mk visuals.timeline Soundtrack.full

private def shortFade {n : Nat} (t : Fin n) : Audio.Fade :=
  .ofScaled (min 128 (n - 1 - t.val) : Nat)

def shortDemo := Show.mk visuals.short ⟨.cue 0 _ Embedded.song (gain := shortFade)⟩

def hidden := Show.mk (Timeline.part .ddstars Stars.scene) ⟨.cue 0 _ (Embedded.Hidden.song.onDMA {})⟩

end Second
