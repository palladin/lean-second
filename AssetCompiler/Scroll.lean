import AssetCompiler.Data
import AssetCompiler.Media
import AssetCompiler.Emit

namespace AssetCompiler.Scroll
open Second Second.Scroll Second.Data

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

private def background (b : Bytes 64778)
    (_ : b.dword 0 = 0x33584952 ∧ b.word 4 = 320 ∧ b.word 6 = 200 := by native_decide) :
    Pixels 320 200 := Embedded.pixels (b.slice 778 64000)

private def emitArt (name layout : String) (l : Layout) (back : Pixels 320 200)
    (colors : Palette) (strip : Strip l) (passes : Vector (Array (Tap l)) 3) : String :=
  let v := passes.toArray.flatten
  let ys := Emit.values (v.map (·.row))
  let xs := Emit.values (v.map (·.column))
  let targets := Emit.values (v.map (·.screen))
  let tiles := name ++ "Map"
  s!"private def {tiles} := taps Scroll.{layout} {ys} {xs} {targets}\n" ++
    s!"def {name} : Scroll.Art Scroll.{layout} := ⟨{Emit.pixels back}, {Emit.palette colors}, " ++
    s!"{Emit.pixels strip}, {Emit.rows tiles passes}, by native_decide⟩\n"

def emit : String :=
  emitArt "forest" "hills" hills (background Media.hills) (Media.hills.slice 10 768).colors
    (ribbon hills (Media.forestText.slice 778 (640*31)))
    #v[pass hills Media.forestA,pass hills Media.forestB,pass hills Media.forestC] ++
  emitArt "water" "lake" lake (background Media.water) (Media.waterText.slice 10 768).colors
    (ribbon lake (Media.waterText.slice 778 (400*34)))
    #v[pass lake Media.waterA,pass lake Media.waterB,pass lake Media.waterC]

end AssetCompiler.Scroll
