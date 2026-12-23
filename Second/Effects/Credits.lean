import ShowAssets
import Second.Scene

namespace Second.Credits

private def cards := Embedded.cards

/-- During setup the 400-line display sees the odd field of the caption
    at the old page address. The writer visits each glyph column top to
    bottom. These are its line, column and row at the three retraces. -/
def entry (tick : Fin 3) : Frame := Id.run do
  let stops : Vector (Fin 3 × Fin 320 × Fin 16) 3 := #v[(0,166,0),(1,117,11),(2,88,8)]
  let (line, col, row) := stops[tick]
  let mut page : Pixels 320 400 := .replicate _ 0
  for l in List.finRange 3 do
    let y := 8+21*l.val
    for x in List.finRange 320 do
      for k in List.finRange 16 do
        if l < line || (l == line && (x < col || (x == col && k < row))) then
          let i := 320*(y+k.val)+x.val
          -- The next line's clear overwrites the wrapped end of this row.
          if k.val < 15 && (k.val < 14 || x.val+64 < 320) then
            page := page.set (67264+i) Embedded.entryText[i] (by omega)
  return ⟨320,400,page,cards[0].colors⟩

private def distance (age : Nat) : Nat :=
  if age < 102 then (List.range age).foldl (fun x _ => x*12/13) 25600
  else 15*(age-302)*(age-303)/2

/-- Slide the illustration in from the right and lift its caption. After
    the hold the caption drops and the illustration exits to the left. -/
private def slide (card : Card) (age : Nat) : Frame := Id.run do
  let d := distance age
  let x := if age < 102 then 80+d/80 else 80-d/80
  let skip := if age < 102 then 0 else d/80-80
  let top := min 200 (100+(d/128+1)/2)
  let mut out : Pixels 320 200 := .replicate _ 0
  for hy : y in [:100] do
    have : y < 100 := hy.upper
    for hj : j in [:min (160-skip) (320-x)] do
      have : j < min (160-skip) (320-x) := hj.upper
      out := out.set (320*y+x+j) card.picture[160*y+skip+j] (by omega)
  for hi : i in [:320*(200-top)] do
    have : i < 320*(200-top) := hi.upper
    have : 100 ≤ top := by unfold top; omega
    out := out.set (320*top+i) card.caption[i] (by omega)
  return ⟨320,200,out,card.colors⟩

private def still := cards.map (slide · 102)

/-- Preparing the picture and setting its caption takes a different number
    of retraces per card. These blank intervals follow the retail run. -/
private def setup : Vector Nat 21 :=
  #v[7,10,10,6,9,8,8,8,8,10,10,10,8,8,8,11,8,9,8,8,9]

private def cardTicks := 361

def credits : Scene (setup.toList.sum + 21*cardTicks + 4) := Scene.draw fun t => Id.run do
  let mut age := t.val
  for i in List.finRange 21 do
    if age < setup[i] then return .black 320 200
    age := age - setup[i]
    if age < cardTicks then
      return if 102 ≤ age && age < 302 then still[i] else slide cards[i] age
    age := age - cardTicks
  return .black 320 200

private def lines := Embedded.lines
private def gray : Palette := Vector.ofFn fun i =>
  if i.val < 16 then .gray (Color.dac (20*min 3 i.val)) else .black

private def cursor : Frame :=
  let p : Pixels 640 400 := Vector.ofFn fun i =>
    if 13 ≤ i.val/640 && i.val/640 < 15 && i.val%640 < 8 then 7 else 0
  ⟨640,400,p,.set (.replicate _ .black) 7 (.gray 42)⟩

/-- The first font row is written at address zero before the viewport
    latches. It then enters at the bottom and scrolls every two ticks.
    Returning to text mode briefly exposes the blinking underline. -/
def roll : Scene 23050 := Scene.draw fun t =>
  if t.val < 2 then .black 320 200
  else if t.val == 2 then
    let p : Pixels 640 400 := Vector.ofFn fun i =>
      if i.val < 640 then lines[399*640+i.val] else 0
    ⟨640,400,p,gray⟩
  else if h : 3 ≤ t.val ∧ t.val < 22967 then
    let offset := 640*((t.val-3)/2)
    let window := lines.toArray.extract offset (offset+640*400)
    have size : window.size = 640*400 := by
      simp only [window, Array.size_extract, Vector.size_toArray]
      omega
    ⟨640,400,⟨window,size⟩,gray⟩
  else if 23037 ≤ t.val && t.val < 23045 then cursor
  else .black 640 400

end Second.Credits
