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

/-- Signed displacement from the resting position. The visible crop
    and the caption's vertical offset both follow the same motion. -/
private def slide (card : Card) (distance : Int) : Frame := Id.run do
  let left := 80 + distance.tdiv 80
  let x := left.toNat
  let skip := (-left).toNat
  let top := min 200 (100+(distance.natAbs/128+1)/2)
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

/-- Preparing the picture and setting its caption takes a different number
    of retraces per card. These blank intervals follow the retail run. -/
private def setup : Vector Nat 21 :=
  #v[7,10,10,6,9,8,8,8,8,10,10,10,8,8,8,11,8,9,8,8,9]

private def duration (i : Fin 21) := setup[i] + (102 + 200 + 59)

private def cardScene (i : Fin 21) : Scene (duration i) :=
  let draw := slide cards[i]
  let enter : Scene 102 := Scene.draw fun t =>
    draw (Nat.repeat (fun d => d*12/13) t.val 25600)
  let leave : Scene 59 := Scene.draw fun t =>
    draw (-((15*t.val*(t.val-1)/2 : Nat) : Int))
  let motion := (enter.seq (.hold 200 (draw 0))).seq leave
  (Scene.hold setup[i] (.black 320 200)).seq motion

def credits : Scene 7766 :=
  (Scene.series duration cardScene (List.finRange 21)).seq (.hold 4 (.black 320 200))

private def lines := Embedded.lines
private def gray : Palette := Vector.ofFn fun i =>
  if i.val < 16 then .gray (Color.dac (20*min 3 i.val)) else .black

private def cursor : Frame :=
  let p : Pixels 640 400 := Vector.ofFn fun i =>
    if 13 ≤ i.val/640 && i.val/640 < 15 && i.val%640 < 8 then 7 else 0
  ⟨640,400,p,.set (.replicate _ .black) 7 (.gray 42)⟩

private def viewport (row : Fin (11881-400+1)) : Frame :=
  let offset := 640*row.val
  let window := lines.toArray.extract offset (offset+640*400)
  have size : window.size = 640*400 := by
    simp only [window, Array.size_extract, Vector.size_toArray]
    omega
  ⟨640,400,⟨window,size⟩,gray⟩

/-- The first row is written at address zero before entering at the
    bottom. Each row then lasts two ticks. The text cursor blinks once. -/
def roll : Scene 23050 :=
  let first : Pixels 640 400 := Vector.ofFn fun i =>
    if i.val < 640 then lines[399*640+i.val] else 0
  let moving : Scene ((11881-400+1)*2) := Scene.draw fun t => viewport ⟨t.val/2, by omega⟩
  let blank := Frame.black 640 400
  Scene.hold 2 (.black 320 200)
    |>.seq (.hold 1 ⟨640,400,first,gray⟩)
    |>.seq moving
    |>.seq (.hold 70 blank)
    |>.seq (.hold 8 cursor)
    |>.seq (.hold 5 blank)

end Second.Credits
