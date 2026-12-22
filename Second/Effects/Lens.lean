import Media
import Second.Data
import Second.Effects.Zoom

namespace Second.Lens

private abbrev Page := Pixels 320 200

private structure Refraction where
  read : UInt16
  write : UInt16
  bank : UInt8

private abbrev Lens := Vector (Array Refraction) 116

/-- Each row contains four drawing passes. The middle two supply explicit
    pairs of addresses, the last restores the rim of the portrait. -/
private def decode (layers : Vector ByteArray 4) : Option Lens :=
  Vector.ofFnM fun row => do
    let mut samples := #[]
    for layer in List.finRange 4 do
      let src := layers[layer]
      let read (p : Nat) := (Data.word src).run' p
      let start ← read (4*row.val)
      let count ← read (4*row.val+2)
      if count == 0 || (layer == 0 && count < 4) then continue
      guard (start ≥ 480)
      let base ← read start
      let paired := layer == 1 || layer == 2
      for i in [:count] do
        let p := start+2+i*(if paired then 4 else 2)
        let fromPixel ← read (if paired then p+2 else p)
        let toPixel ← if layer == 0 then pure i else read p
        samples := samples.push ⟨(base+fromPixel).toUInt16,(base+toPixel).toUInt16,
                                (64*(layer.val+1)).toUInt8⟩
    return samples

private def tables := #v[Media.lensCore.data, Media.lensGlass.data,
                          Media.lensEdge.data, Media.lensRestore.data]
private def lens := (decode tables).get (by native_decide)

private def tint (base : Palette) (header : Bytes 215)
    (_ : header.word 0 = 152 ∧ header.word 2 = 116 := by native_decide) : Palette :=
  Vector.ofFn fun i =>
    let c := base[i.val%64]
    if h : i.val < 64 then c else
      let add (j : Fin 3) (v : Fin 64) :=
        Color.dac (v.val + (header.get ⟨4 + 3*(i.val/64-1) + j.val,by omega⟩).toNat)
      ⟨add 0 c.r,add 1 c.g,add 2 c.b⟩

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
  let x := p.lensPath.signed (4*i.val) - 76
  let y := p.lensPath.signed (4*i.val+2) - 58
  let mut out := p.page
  for h : r in [:116] do
    let offset := x + (y+r)*320
    if offset < 0 || offset > 64000 then continue
    let pos := offset.toNat.toUInt16
    for sample in lens[r] do
      let dest := (pos + sample.write).toNat
      if fits : dest < 64000 then
        let pixel := source.get (pos + sample.read).toFin
        out := out.set dest (pixel ||| sample.bank) fits
  return out

def scene (p : Zoom.Portrait) : Scene 3185 Unit :=
  let palette := tint p.palette Media.lensHeader
  -- The segment tail holds a second copy of the last 1,536 visible pixels.
  let source := p.page ++ p.page.extract 62464 64000
  let rotation := Zoom.scene p
  Scene.draw fun t =>
    if t.val < 462 then ⟨320,200,if t.val < 80 then reveal p.page t.val else p.page,palette⟩
    else if t.val < 1185 then
      let i : Fin 715 := ⟨min 714 (t.val - 462),by omega⟩
      ⟨320,200,refract p source i,highlights palette i.val⟩
    else (rotation.step ⟨t.val-1185, by omega⟩ ()).1

end Second.Lens
