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

def shortDemo := Show.mk visuals.short Soundtrack.short

def hidden := Show.mk (Timeline.part .ddstars Stars.scene) Soundtrack.hidden

end Second
