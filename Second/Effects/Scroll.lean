import Media
import Second.Data
import Second.Scene

namespace Second.Scroll
open Data

/-- The window slides one column each time all three projection maps
    have been displayed. Water starts one column into each scanline. -/
structure Layout where
  ticks : Nat
  start : Nat
  height : Nat
  width : Nat
  window : Nat
  margin : Nat
  last : Nat
  water : Bool

def hills : Layout := ⟨2024,136,31,640,237,104,640,false⟩
def lake : Layout := ⟨2074,675,34,400,158,159,390,true⟩

private def Layout.travel (l : Layout) := (l.ticks - 1 - l.start) / 3

private structure Tap (l : Layout) where
  row : Fin l.height
  column : Fin (l.window+1)
  screen : Fin (320*200)

private def decode (l : Layout) (src : ByteArray) : Option (Array (Tap l)) := parse src do
  let mut result := #[]
  for cell in [:l.height*l.window] do
    let row := (cell - l.water.toNat)/l.window
    let y ← liftM (bounded l.height row)
    let x ← liftM (bounded (l.window+1) (cell-row*l.window))
    let count ← word src
    for _ in [:count] do
      let i ← liftM (bounded (320*200) (← word src))
      result := result.push (⟨y,x,i⟩ : Tap l)
  return result

private def pass (l : Layout) (src : Bytes n)
    (ok : (decode l src.data).isSome := by native_decide) :=
  (decode l src.data).get ok

private abbrev Strip (l : Layout) := Pixels (l.window + 1 + l.travel) l.height

/-- The left gap and the repeated last column are part of the strip.
    On the hill the final column spills over into the next line. -/
private def ribbon (l : Layout) (src : Bytes (l.width*l.height)) : Strip l :=
  let stride := l.window+1+l.travel
  Vector.ofFn fun i =>
    let x := i.val%stride
    let p := i.val/stride * l.width + min l.last (x-l.margin)
    if h : x ≥ l.margin ∧ p < l.width*l.height then
      let ink := src.get ⟨p,h.2⟩
      if ink == 0 || l.water then ink else ink + 128
    else 0

private def shade (water : Bool) (t : Nat) (colors : Palette) : Palette :=
  Vector.ofFn fun i =>
    let c := colors[i]
    if water then
      let f (red : Bool) (v : Fin 64) :=
        let step (k : Nat) := if red && i.val > 0 then 2*k+1 else k
        Color.dac (if t < 30 then 0 else if t ≥ 2009 then v.val-step (t-2009)
                   else min v.val (step (min 62 ((t-30)/2))))
      ⟨f true c.r, f false c.g, f false c.b⟩
    else
      let rise := if i.val%128 < 32 then min 62 ((t-137)/2) else t-1
      -- The decrement loop stops at one. Only the mode switch clears
      -- the remaining glow, twelve refreshes before the portrait.
      c.map fun v => Color.dac (
        if t ≥ 2012 then 0
        else if t ≥ 1936 then max (min 1 v.val) (v.val-(t-1936))
        else min v.val rise)

private def project (l : Layout) (back : Pixels 320 200) (colors : Palette)
    (strip : Strip l) (passes : Vector (Array (Tap l)) 3) : Scene l.ticks Unit :=
  Scene.draw fun t => Id.run do
    let mut image := back
    for phase in List.finRange 3 do
      if l.start + phase.val ≤ t.val then
        let shift := (t.val - l.start - phase.val)/3
        have limit : shift ≤ l.travel := by unfold Layout.travel; omega
        for tap in passes[phase] do
          let ink := strip.atXY ⟨tap.column.val+shift,by omega⟩ tap.row
          if ink != 0 then
            let pixel := if l.water then ink else back.get tap.screen + ink
            image := image.set tap.screen.val pixel tap.screen.isLt
    return ⟨320,200,image,shade l.water t.val colors⟩

private def background (b : Bytes 64778)
    (_ : b.dword 0 = 0x33584952 ∧ b.word 4 = 320 ∧ b.word 6 = 200 := by native_decide) :
    Pixels 320 200 := Embedded.pixels (b.slice 778 64000)

def forest : Scene 2024 Unit :=
  project hills (background Media.hills) (Media.hills.slice 10 768).colors
    (ribbon hills (Media.forestText.slice 778 (640*31)))
    #v[pass hills Media.forestA,pass hills Media.forestB,pass hills Media.forestC]

def water : Scene 2074 Unit :=
  project lake (background Media.water) (Media.waterText.slice 10 768).colors
    (ribbon lake (Media.waterText.slice 778 (400*34)))
    #v[pass lake Media.waterA,pass lake Media.waterB,pass lake Media.waterC]

end Second.Scroll
