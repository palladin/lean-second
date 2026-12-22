import Second.Scene
import Second.Font

namespace Second.Alku

private abbrev Strip := Pixels 1500 30
private abbrev Screen := Pixels 320 400
private abbrev Landscape := Pixels 640 150

private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXabcdefghijklmnopqrstuvwxyz0123456789!?,.:".toList

private inductive Line where
  | text (y : Nat) (words : String)
  | emblem (y : Nat) (half : Fin 2)

private def cards : Vector (List Line) 7 := #v[
  [.text 120 "A", .text 160 "Future Crew", .text 200 "Production"],
  [.text 160 "First Presented", .text 200 "at Assembly 93"],
  [.text 120 "in", .emblem 160 0, .emblem 179 1],
  [.text 150 "Graphics", .text 190 "Marvel", .text 230 "Pixel"],
  [.text 150 "Music", .text 190 "Purple Motion", .text 230 "Skaven"],
  [.text 130 "Code", .text 170 "Psi", .text 210 "Trug", .text 248 "Wildfire"],
  [.text 150 "Additional Design", .text 190 "Abyss", .text 230 "Gore"]]

private abbrev Ink := Array (Fin (320*400 - 16) × UInt8)

private def typeset (font : Strip) : Option (Vector Ink 7) := do
  let glyphs := Font.spans font
  guard (glyphs.size == 76)
  let glyph (c : Char) : Option (Font.Glyph 1500) := do
    if c == ' ' then return ⟨1480,16,by decide⟩
    let i := alphabet.idxOf c
    guard (i < alphabet.length)
    glyphs[i]?
  Vector.ofFnM fun slot => do
    let mut ink := #[]
    for line in cards[slot] do
      let (top, letters) ← match line with
        | .text y words => do pure (y, ← words.toList.mapM glyph)
        | .emblem y half => do pure (y, [← glyphs[74 + half.val]?])
      let width := letters.foldl (fun w g => w + g.width + 2) 0
      let mut left := (if slot.val < 3 then 160 else 162) - width/2
      for g in letters do
        guard (left + g.width + (if slot.val < 3 then 0 else 16) ≤ 320)
        for hy : y in [:29] do
          have : y < 29 := hy.upper
          for hx : x in [:g.width] do
            have : x < g.width := hx.upper
            let i : Fin 1500 := ⟨g.left+x, by have := g.fits; omega⟩
            let shade := font.atXY i ⟨y, by omega⟩
            if shade != 0 then
              let pos := 320*(top+y) + left+x
              if h : pos < 320*400 - 16 then ink := ink.push (⟨pos, h⟩, shade <<< 6)
              else failure
        left := left + g.width + 2
    return ink

structure Art where
  private sky : Landscape
  private colors : Palette
  private ink : Vector Ink 7

def prepare (sky : Landscape) (colors : Palette) (font : Strip)
    (_sky : sky.toArray.all (· < 64) = true := by native_decide)
    (_font : font.toArray.all (· < 4) = true := by native_decide)
    (fits : (typeset font).isSome := by native_decide) : Art :=
  ⟨sky, colors, (typeset font).get fits⟩

private def panStart := 2656

/-- Hold each column for nine refreshes. The last window coincides with
    the landing background. -/
private def pan (t : Nat) : Fin 321 := ⟨min 320 ((t-panStart)/9), by omega⟩

private def skyPage (sky : Landscape) (t : Nat) : Screen := Id.run do
  let offset := (pan t).val
  let mut out := Vector.replicate (320*400) (0 : UInt8)
  for hy : y in [:150] do
    have : y < 150 := hy.upper
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let p := sky.get ⟨640*y+offset+x, by omega⟩
      let i := 320*(50+2*y)+x
      out := out.set i p (by omega)
      out := out.set (i+320) p (by omega)
  if t == 5536 then
    for hx : x in [:224] do
      have : x < 224 := hx.upper
      out := out.set (399*320+96+x) (sky.get ⟨offset+x, by omega⟩) (by omega)
  return out

private def compact (sky : Landscape) (linear : Bool) : Pixels 320 200 :=
  Vector.ofFn fun i =>
    let y := i.val / 320
    let x := i.val % 320
    let p := if h : 25 ≤ y ∧ y < 175 then sky.get ⟨(y-25)*640 + 320 + x, by omega⟩ else 0
    if linear then p ||| 192 else p

private def level (bank : Nat) : Nat :=
  match bank with | 0 => 0 | 1 => 10 | 2 => 30 | _ => 63

private def dac (n : Nat) : Fin 64 := ⟨min 63 n, by omega⟩

/-- Bits 0–5 address the landscape. Bits 6–7 select a bank of lettering. -/
private def palette (art : Art) (t light : Nat) : Palette := Vector.ofFn fun i =>
  let k := i.val%64
  let opacity := level (i.val/64)
  if t < panStart then .gray (dac (opacity * light / 64)) else
  let sky := if 1 ≤ k && k ≤ 3 then Color.gray (dac (level k)) else art.colors[k]
  sky.map fun v =>
    let ink := if opacity == 0 then v.val else (opacity*63 + v.val*(63-opacity))/64
    let fade := min 128 (t-panStart)
    if fade < 128 then dac (v.val * fade / 128)
    else dac (((64-light)*v.val + light*ink)/64)

private def titleStarts := #v[1126,1687,2129]
private def creditStarts := #v[3223,3781,4339,4897]

private def caption (t : Nat) : Option (Fin 7 × Fin 17 × Nat) := Id.run do
  for i in List.finRange 3 do
    let start := titleStarts[i]
    if start ≤ t && t < start + 427 then
      let age := t-(start+1)
      return some (⟨i.val, by omega⟩, 0, min 63 (min age (428-age)))
  for i in List.finRange 4 do
    let start := creditStarts[i]
    if start ≤ t && t < start + 512 then
      let drift := 16 - 2*((t-start)/18)
      let age := t-(start+162)
      return some (⟨i.val+3, by omega⟩, ⟨drift, by omega⟩, min 64 (min age (343-age)))
  return none

private def draw (art : Art) (t : Fin 5539) : Frame := Id.run do
  if t.val ≥ 5537 then
    return ⟨320, 200, compact art.sky (t.val == 5538), palette art t.val 0⟩
  let mut out := skyPage art.sky t.val
  let mut light := 0
  if let some (slot, dx, brightness) := caption t.val then
    light := brightness
    for (point, mask) in art.ink[slot] do
      let i : Fin (320*400) := ⟨point.val+dx.val, by omega⟩
      out := out.set i.val (out.get i ||| mask) i.isLt
  return ⟨320, 400, out, palette art t.val light⟩

def scene (art : Art) : Scene 5539 Unit := Scene.draw (draw art)

end Second.Alku
