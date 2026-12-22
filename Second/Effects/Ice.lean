import Second.Effects.PanicEnd
import Second.Trig

namespace Second.Ice

private abbrev Height := Fixed .pixel 4

private structure Spring where
  top : Height := .literal 0
  bottom : Height := .literal (399*16)
  topSpeed : Height := .literal 500
  bottomSpeed : Height := .literal 500

private def rest : Height := .literal (400*16)

private def eighths (x : Height) (n : Int) : Height :=
  let value := x.scale (.literal (f := 3) n)
  if value < .literal 0 then -((-value).down 4) else value.down 4

/-- Two endpoints with gravity, a spring between them, and a damped floor. -/
private def advance (s : Spring) (i : Nat) : Spring :=
  let gravity : Height := .literal 16
  let top := s.top + s.topSpeed
  let contact := rest < s.bottom + s.bottomSpeed
  let bottom := if contact then s.bottom - gravity else s.bottom + s.bottomSpeed
  let error := bottom - top - rest
  -- The spring starts extended. Damp the first compression as well as
  -- later crossings of the rest length.
  let compressed := i != 0 && decide (s.bottom - s.top < rest)
  let flipped := decide (error < .literal 0) != compressed
  let push := eighths error 1
  let v := s.topSpeed + gravity
  let w := s.bottomSpeed + gravity
  let rebound := if contact then eighths (-w) (if i == 0 then 1 else 4) else w
  if i > 90 then
    let base := if bottom < rest - gravity then bottom else rest
    ⟨base-rest, base, .literal 0, if base == rest then .literal 0 else .literal 8⟩
  else
    ⟨top, bottom, (if flipped then eighths v 7 else v) + push, rebound - push⟩

private def motion : Vector Spring 129 := Id.run do
  let mut spring : Spring := {}
  let mut path := Vector.replicate 129 spring
  for h : i in [:129] do
    spring := advance spring i
    path := path.set i spring h.upper
  return path

private def bounds (t : Nat) : Int × Int :=
  if t < 87 then
    let elapsed := t-2
    let offset : Int := (25600 - 64*elapsed - 3*elapsed*(elapsed-1) : Nat) / 64
    (-offset, 400-offset)
  else
    let age := min 511 (t-86)
    let a := motion.get ⟨age/4, by omega⟩
    let b := motion.get ⟨age/4+1, by omega⟩
    let mix (l r : Height) :=
      let f : Int := (age%4 : Nat)
      let scaled (x : Height) := ((x.scale (Fixed.ofWhole (u := .scalar) 16)).down 0).whole
      ((scaled l*(3-f)+scaled r*f).tdiv 3).tdiv 16
    (mix a.top b.top, mix a.bottom b.bottom)

private def deform (picture : Logo.Picture) (top bottom : Int) : Pixels 320 400 := Id.run do
  let height := (bottom-top).toNat
  let compression := (400 - (bottom-top)).tdiv 8
  let mut pixels := Vector.replicate (320*400) (0 : UInt8)
  for hy : y in [:400] do
    have : y < 400 := hy.upper
    let row := (y : Int) - top
    if h : 0 ≤ row ∧ row.toNat < height then
      let v := Logo.rescale 400 (⟨row.toNat, h.2⟩ : Fin height)
      let phase := v.val*32/25
      let wave := if phase == 256 then 255 else Trig.oscillate (.ofSteps phase) 256
      let width := (184 + (4*compression*wave+128).tdiv 256).toNat
      let radius := min 127 (width/2)
      let left := 160-radius
      let span := 2*radius+1
      for hx : x in [:span] do
        have : x < span := hx.upper
        let u := min 184 ((x*185+radius)/span)
        let ink := if u == 184 then 65 else
          let c := picture.pixels.atXY ⟨70 + u, by omega⟩ v
          if c == 0 then 64 else c
        pixels := pixels.set (320*y + left + x) ink (by omega)
  return pixels

def hold (picture : Logo.Picture) : Logo.Picture :=
  ⟨deform picture 0 400, (PanicEnd.colors picture).set 64 .black⟩

def scene (picture : Logo.Picture) : Scene 785 Unit :=
  let still := hold picture
  Scene.draw fun t =>
    let (a, b) := bounds t.val
    let pixels := if a == 0 && b == 400 then still.pixels else deform picture a b
    ⟨320, 400, pixels, still.palette⟩

end Second.Ice
