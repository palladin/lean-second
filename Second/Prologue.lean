import ShowAssets
import Second.Effects.Alku
import Second.Flight.Model
import Second.Effects.Pam

namespace Second.Prologue

open Embedded

def opening := Alku.prepare (pixels sky) skyPalette (pixels font)
def explosion := Pam.prepare Embedded.explosion fire

def pad : Pixels 320 200 := pixels landing

def hangar := Flight.Decode.prepare .landing
  #v[Flight.Decode.model model1, Flight.Decode.model model2, Flight.Decode.model model3]
  objects scenes flight

end Second.Prologue
