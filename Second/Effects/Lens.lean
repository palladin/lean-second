import ShowAssets
import Second.Effects.Zoom

namespace Second.Lens

private abbrev Page := Pixels 320 200

private def highlights (palette : Palette) (age : Nat) : Palette :=
  let fade := 31 - (age-32)/2
  Vector.ofFn fun i =>
    let c := palette[i]
    if i.val < 64 then c else
      let base := palette[i.val%64]
      let mix (a b : Fin 64) := Color.dac (a.val-b.val*fade/31)
      ⟨mix c.r base.r,mix c.g base.g,mix c.b base.b⟩

/-- The diagonal wipe runs across a linear page in 1/64-pixel steps. -/
private def reveal (page : Page) (t : Nat) : Page := Id.run do
  let mut out : Page := .replicate _ 0
  if t == 0 then return out
  let elapsed : Int := (6*t : Nat) - (1:Int)
  for y in [:200] do
    let centre : Int := (320*y+170 : Nat)*64 + 50*(100-(y:Int))
    let left := (30+(199-y)/5)/8*8
    let right := (23+y/5)/8*8
    let a := ((centre-elapsed*left)/64).toNat
    let b := ((centre+elapsed*right)/64).toNat + 1
    for hx : i in [a:min 64000 b] do
      have : i < min 64000 b := hx.upper
      out := out.set i page[i]
  return out

private def refract (p : Zoom.Portrait) (source : Vector UInt8 65536) (i : Fin 715) : Page := Id.run do
  let x := (p.lensPath.get i).1.toInt - 76
  let y := (p.lensPath.get i).2.toInt - 58
  let mut out := p.page
  for h : r in [:116] do
    let offset := x + (y+r)*320
    if offset < 0 || offset > 64000 then continue
    let pos := offset.toNat.toUInt16
    for sample in Embedded.lens[r] do
      let dest := (pos + sample.write).toNat
      if fits : dest < 64000 then
        let pixel := source.get (pos + sample.read).toFin
        out := out.set dest (pixel ||| sample.bank) fits
  return out

def scene (p : Zoom.Portrait) : Scene 3185 :=
  let palette := p.tinted
  -- The segment tail holds a second copy of the last 1,536 visible pixels.
  let source := p.page ++ p.page.extract 62464 64000
  let rotation := Zoom.scene p
  Scene.draw fun t =>
    if t.val < 462 then ⟨320,200,if t.val < 80 then reveal p.page t.val else p.page,palette⟩
    else if t.val < 1185 then
      let i : Fin 715 := ⟨min 714 (t.val - 462),by omega⟩
      ⟨320,200,refract p source i,highlights palette i.val⟩
    else rotation.frameAt ⟨t.val-1185, by omega⟩

end Second.Lens
