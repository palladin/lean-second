import Second.Fixed

namespace Second.Trig

abbrev Sine := BoundedFixed .scalar 8 (-256) 256
abbrev Rotation := BoundedFixed .scalar 14 (-16384) 16384

/-- Rotate a unit vector by 1/1024 turn in Q26, then truncate to Q8.
    Both the camera and the tracker vibrato use the same table. -/
private def table : Vector Sine 1024 := Id.run do
  let scale : Int := 2^26
  let round (v : Int) := (v + scale/2) / scale
  let (c, s) : Int × Int := (67107601, 411772)
  let mut x := scale
  let mut y := (0 : Int)
  let mut values := Vector.replicate 1024 (BoundedFixed.ofScaled 0 : Sine)
  for h : i in [:1024] do
    let value := BoundedFixed.constant (u := .scalar) (f := 8) ((y*256).tdiv scale)
    values := values.set i (value.clip (-256) 256)
    let next := round (c*x - s*y)
    y := round (s*x + c*y)
    x := next
  return values

def sin (a : Angle) : Sine := table.get a.phase
def cos (a : Angle) : Sine := sin (a + .literal 256)
def coefficient (v : Sine) : Rotation := v.up 14

def oscillate (a : Angle) (peak : Int) : Int :=
  let amplitude := BoundedFixed.constant (u := .scalar) (f := 0) peak
  (amplitude.scale (sin a)).trunc.whole

end Second.Trig
