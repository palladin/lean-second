import Media
import Second.Font
import Second.Scene

namespace Second.Credits

private def gallery := Data.regions 426384 Media.cards
private def closing := Data.regions 135424 Media.roll

private structure Card where
  picture : Pixels 160 100
  caption : Pixels 320 100
  colors : Palette

private def caption (face : Font.Face 1500 32) (start : Nat) : Option (Pixels 320 100) := do
  let text ← gallery.atOffset start 128
  let mut out : Pixels 320 100 := .replicate _ 0
  let mut line := #[]
  let mut top := 8
  for c in text.data do
    if c != 0 then line := line.push c
    else
      if line.isEmpty && top > 8 then return out
      let row ← Font.line 320 16 2 face line
      if fits : top+16 ≤ 100 then
        for hi : i in [:320*16] do
          have : i < 320*16 := hi.upper
          out := out.set (320*top+i) row[i] (by omega)
      else failure
      top := top+21
      line := #[]
  failure

private def readCards : Option (Vector Card 21) := do
  let source : Pixels 1500 32 := Embedded.pixels (gallery.slice 0x29f0 48000)
  let face ← Font.read source (gallery.slice 0x675b6 47) 8
  Vector.ofFnM fun i => do
    let record := 0x193a+27*i.val
    let title ← caption face (0x67520 + gallery.word (record+2))
    let pic ← gallery.atOffset (16*gallery.word (record+5)) 16784
    guard (pic.word 0 == 0xfcfc && pic.word 2 == 160 && pic.word 4 == 100)
    let data := pic.slice 784 16000
    guard (data.data.data.all (· < 240))
    let bitmap : Pixels 160 100 := Embedded.pixels data
    let pal := pic.slice 16 768
    if h : ∀ i, (pal.get i).toNat < 64 then
      let colors := pal.colors h
      let adjusted := Vector.ofFn fun j : Fin 256 =>
        if j.val < 10 then Color.gray (Color.dac (7*j.val))
        else if j.val < 16 then colors[j] else colors[j.val-16]
      return ⟨bitmap.map (· + 16), title, adjusted⟩
    else failure

private def cards := readCards.get (by native_decide)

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

def credits : Scene (setup.toList.sum + 21*cardTicks + 4) Unit := Scene.draw fun t => Id.run do
  let mut age := t.val
  for i in List.finRange 21 do
    if age < setup[i] then return .black 320 200
    age := age - setup[i]
    if age < cardTicks then
      return if 102 ≤ age && age < 302 then still[i] else slide cards[i] age
    age := age - cardTicks
  return .black 320 200

-- A spacing command consumes exactly two bytes. A one-digit command
-- consumes the line feed as the second byte, as in the original player.
private def gap (line : Array UInt8) : Option Nat := do
  let tens ← line[1]?
  let units := line[2]?.getD 10
  let height := 10*(tens.toNat-48) + units.toNat - 48
  guard (height > 0 && height < 100)
  return height

private def typeset : Option (Bytes (640*11881)) := do
  let source : Pixels 1550 25 := Embedded.pixels (closing.slice 0x112e0 38750)
  -- The sheet has one trailing glyph outside the character map.
  let face ← Font.read source (closing.slice 0x1c942 80) 16 (unused := 1)
  let blank (n : Nat) := ByteArray.mk (Array.replicate (640*n) 0)
  let mut rows := blank 399
  let mut line := #[]
  for c in Media.text.data do
    if c == 13 then continue
    if c != 10 then line := line.push c
    else
      match line[0]?.map UInt8.toNat with
      | some 37 =>
        if h : rows.size = 640*11881 then return ⟨rows,h⟩
        else failure
      | some 91 => rows := rows ++ blank (← gap line)
      | _ =>
        let text ← Font.line 640 25 1 face line
        rows := rows ++ ByteArray.mk text.toArray
      line := #[]
  failure

private def lines : Pixels 640 11881 := Embedded.pixels (typeset.get (by native_decide))
private def gray : Palette := Vector.ofFn fun i =>
  if i.val < 16 then .gray (Color.dac (20*min 3 i.val)) else .black

/-- Tick three reveals the first scanline. Each following line stays on
    screen for two ticks before the 640×400 viewport moves up one row. -/
def roll : Scene 23050 Unit := Scene.draw fun t =>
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
