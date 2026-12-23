import AssetCompiler.Font
import AssetCompiler.Media
import AssetCompiler.Emit

namespace AssetCompiler.Credits
open Second Second.Credits

private def gallery := Data.regions 426384 Media.cards
private def closing := Data.regions 135424 Media.roll

private def caption (face : Font.Face 1500 32) (start : Nat) (field : Fin 2) :
    Option (Pixels 320 100) := do
  let text ← gallery.atOffset start 128
  let mut out : Pixels 320 100 := .replicate _ 0
  let mut line := #[]
  let mut top := 8
  for c in text.data do
    if c != 0 then line := line.push c
    else
      if line.isEmpty && top > 8 then return out
      let row ← Font.line 320 16 2 face line field
      if fits : top+16 ≤ 100 then
        for hi : i in [:320*16] do
          have : i < 320*16 := hi.upper
          out := out.set (320*top+i) row[i] (by omega)
      else failure
      top := top+21
      line := #[]
  failure

private def readCards : Option (Pixels 320 100 × Vector Card 21) := do
  let source : Pixels 1500 32 := Embedded.pixels (gallery.slice 0x29f0 48000)
  let face ← Font.read source (gallery.slice 0x675b6 47) 8
  let entry ← caption face (0x67520 + gallery.word 0x193c) 1
  let cards ← Vector.ofFnM (n := 21) fun i => do
    let record := 0x193a+27*i.val
    let title ← caption face (0x67520 + gallery.word (record+2)) 0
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
      return (⟨bitmap.map (· + 16), title, adjusted⟩ : Card)
    else failure
  return (entry, cards)

private def cards := readCards.get (by native_decide)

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
        let text ← Font.line 640 25 1 face line 0
        rows := rows ++ ByteArray.mk text.toArray
      line := #[]
  failure

private def lines : Pixels 640 11881 := Embedded.pixels (typeset.get (by native_decide))

def emit : String :=
  let card (c : Card) := s!"⟨{Emit.pixels c.picture}, {Emit.pixels c.caption}, {Emit.palette c.colors}⟩"
  s!"def entryText : Pixels 320 100 := {Emit.pixels cards.1}\n" ++
    s!"def cards : Vector Credits.Card 21 := {Emit.vector (cards.2.toArray.map card)}\n" ++
    s!"def lines : Pixels 640 11881 := {Emit.pixels lines}\n"

end AssetCompiler.Credits
