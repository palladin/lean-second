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
  let mut out : Page := .fill 0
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
private def order (head stop : Nat) (k : Fin count) (fits : stop ≤ count) :
    Fin count × Fin count :=
  if h : head ≤ k.val ∧ k.val < stop then
    let lane := (k.val-head)%2
    let sample := stop-2-2*((k.val-head)/2)+lane
    (⟨sample, by omega⟩,⟨k.val-lane, by omega⟩)
  else (k,k)

/-- The segment tail holds a second copy of the last 1,536 visible pixels. -/
def segment (p : Zoom.Portrait) : Vector UInt8 65536 :=
  p.page.data ++ p.page.data.extract 62464 64000

def paint (plan : Plan) (p : Zoom.Portrait) (source : Vector UInt8 65536) (i : Fin 715) :
    Scanout.Paint stores Unit := do
  let x := (p.lensPath.get i).1.toInt - 76
  let y := (p.lensPath.get i).2.toInt - 58
  for row in plan.rows.toArray do
    let offset := x + (y+row.y.val)*320
    if offset < 0 || offset > 64000 then continue
    let pos := offset.toNat.toUInt16
    have := row.fits
    let head := if h : 0 < row.core then
        (pos + plan.samples[row.start].write).toNat%2
      else 0
    let stop := row.core - (row.core-head)%2
    Scanout.Paint.each row.count fun k =>
      let (j,slot) := order head stop k (by omega)
      let sample := plan.samples[row.start+j.val]
      let pixel := source.get (pos + sample.read).toFin
      Scanout.Paint.write ⟨row.start+slot.val,by omega⟩ (pos + sample.write).toNat (pixel ||| sample.bank)

def refraction (plan : Plan) (p : Zoom.Portrait) (timing : Scanout.Timing stores 715) : Scene 723 :=
  let source := segment p
  Scene.stateful (⟨p.page⟩ : Scanout.Memory) fun t page =>
    if h : t.val < 715 then
      let i : Fin 715 := ⟨t.val,h⟩
      let (_,pages) := timing[i].run page (paint plan p source i)
      (⟨320,200,pages.visible.pixels,highlights p.tinted i.val⟩,pages.memory)
    else (⟨320,200,page.pixels,p.tinted⟩,page)

theorem refraction_stateAt (plan : Plan) (p : Zoom.Portrait)
    (a b : Scanout.Timing stores 715) (t : Fin 724) :
    (refraction plan p a).stateAt t = (refraction plan p b).stateAt t := by
  unfold refraction
  dsimp only
  apply Scene.stateful_stateAt_congr
  intro i page
  split
  · apply Scanout.Sweep.memory_eq
  · rfl

def scene (p : Zoom.Portrait) : Scene 3185 :=
  let wipe : Scene 462 := Scene.draw fun t =>
    ⟨320,200,if t.val < 80 then reveal p.page t.val else p.page,p.tinted⟩
  (wipe.seq (refraction Embedded.lens p Embedded.lensScan)).seq (Zoom.scene p)

end Second.Lens
