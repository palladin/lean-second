import ShowAssets
import Second.Scanout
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

/-- Align with one byte if needed, visit the words from right to left,
    then write the trailing byte. Both bytes of a word share one clock. -/
private def order (head stop k : Nat) (hk : k < count) (fits : stop ≤ count) :
    Fin count × Fin count :=
  if h : head ≤ k ∧ k < stop then
    let lane := (k-head)%2
    let sample := stop-2-2*((k-head)/2)+lane
    (⟨sample, by omega⟩,⟨k-lane, by omega⟩)
  else (⟨k,hk⟩,⟨k,hk⟩)

/-- The segment tail holds a second copy of the last 1,536 visible pixels. -/
def segment (p : Zoom.Portrait) : Vector UInt8 65536 :=
  p.page ++ p.page.extract 62464 64000

def paint (p : Zoom.Portrait) (source : Vector UInt8 65536) (i : Fin 715)
    (writer : Scanout.Writer stores σ) : StateM σ Unit := do
  let x := (p.lensPath.get i).1.toInt - 76
  let y := (p.lensPath.get i).2.toInt - 58
  for row in Embedded.lens.rows.toArray do
    let offset := x + (y+row.y.val)*320
    if offset < 0 || offset > 64000 then continue
    let pos := offset.toNat.toUInt16
    have := row.fits
    let head := if h : 0 < row.core then
        (pos + Embedded.lens.samples[row.start].write).toNat%2
      else 0
    let stop := row.core - (row.core-head)%2
    for hk : k in [:row.count] do
      let (j,slot) := order head stop k (count := row.count) hk.upper (by omega)
      let sample := Embedded.lens.samples[row.start+j.val]
      let pixel := source.get (pos + sample.read).toFin
      writer.write ⟨row.start+slot.val,by omega⟩ (pos + sample.write).toNat (pixel ||| sample.bank)

private def lens (p : Zoom.Portrait) : Scene 723 :=
  let source := segment p
  Scene.stateful p.page fun t page =>
    if h : t.val < 715 then
      let i : Fin 715 := ⟨t.val,h⟩
      let writer := Scanout.scan Embedded.lensScan[i]
      let (_,pages) := (paint p source i writer).run ⟨page,page⟩
      (⟨320,200,pages.visible,highlights p.tinted i.val⟩,pages.memory)
    else (⟨320,200,page,p.tinted⟩,page)

def scene (p : Zoom.Portrait) : Scene 3185 :=
  let wipe : Scene 462 := Scene.draw fun t =>
    ⟨320,200,if t.val < 80 then reveal p.page t.val else p.page,p.tinted⟩
  (wipe.seq (lens p)).seq (Zoom.scene p)

end Second.Lens
