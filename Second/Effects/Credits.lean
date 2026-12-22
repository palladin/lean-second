import ShowAssets
import Second.Scene

namespace Second.Credits

private def cards := Embedded.cards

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

/-- Tick three reveals the first scanline. Each following line stays on
    screen for two ticks before the 640×400 viewport moves up one row. -/
def roll : Scene 23050 := Scene.draw fun t =>
  if t.val < 2 then .black 320 200
  else if h : 3 ≤ t.val ∧ t.val < 22967 then
    let offset := 640*((t.val-3)/2)
    let window := lines.toArray.extract offset (offset+640*400)
    have size : window.size = 640*400 := by
      simp only [window, Array.size_extract, Vector.size_toArray]
      omega
    ⟨640,400,⟨window,size⟩,gray⟩
  else .black 640 400

end Second.Credits
