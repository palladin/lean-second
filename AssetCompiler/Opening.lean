import AssetCompiler.Artwork
import AssetCompiler.Font
import AssetCompiler.Source
import AssetCompiler.Emit

namespace AssetCompiler.Opening
open Second

/-- The intro's two unpacked rasters use the older FC header. -/
private def sheet (w h : Nat) (raw : Bytes (784+w*h))
    (_header : raw.word 0 = 0xfcfc ∧ raw.word 2 = w ∧ raw.word 4 = h := by native_decide) :=
  raw.slice 784 (w*h)

def sky := (sheet 640 200 Source.horizon).slice 0 (640*150)
def font := sheet 1500 30 Source.font
def horizon := palette (Source.horizon.slice 16 768) (by native_decide)
def fire := palette Source.fire (by native_decide)

private def background : Bitmap := ⟨Source.landing, by native_decide, by native_decide⟩

-- The first 192 entries come from the scene. The remaining 64 are
-- the landscape colors shared with ALKU.
private def joint : Bytes 768 :=
  let a := Source.objects.slice 16 576
  let b := background.data.slice 16 192
  ⟨a.data ++ b.data, by rw [ByteArray.size_append, a.size_eq, b.size_eq]⟩

def landing := background.data.slice 784 64000
def lights := palette joint (by native_decide)

open Alku Pam

private abbrev Strip := Pixels 1500 30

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

def openingArt (sky : Landscape) (colors : Palette) (font : Strip)
    (_sky : sky.toArray.all (· < 64) = true := by native_decide)
    (_font : font.toArray.all (· < 4) = true := by native_decide)
    (fits : (typeset font).isSome := by native_decide) : Alku.Art :=
  ⟨sky, colors, (typeset font).get fits⟩

/-- Each packet edits the page displayed two pictures ago. A negative
    count skips unchanged pixels. A zero command ends a complete page. -/
private def unpack (src : ByteArray) : Option Packets := do
  let mut frames := #[]
  let mut runs := #[]
  let mut input := 0
  let mut offset := 0
  for _ in [:src.size] do
    if input ≥ src.size then break
    let op := (← src[input]?).toNat
    input := input+1
    if op == 0 then
      guard (offset == 320*200)
      frames := frames.push runs
      runs := #[]
      offset := 0
      input := (input+15)/16*16
    else if op ≥ 128 then
      offset := offset + (256-op)
    else if fits : offset + op ≤ 320*200 then
      let color ← src[input]?
      runs := runs.push (⟨offset, op, color, fits⟩ : Stroke)
      input := input+1
      offset := offset+op
    else failure
  guard (offset == 0 && input ≥ src.size)
  if h : frames.size = 42 then some ⟨frames,h⟩ else none

def explosionArt (src : Bytes 324625) (colors : Palette)
    (complete : (unpack src.data).isSome := by native_decide) : Pam.Art :=
  ⟨(unpack src.data).get complete, colors⟩

def opening := openingArt (Embedded.pixels sky) horizon (Embedded.pixels font)
def explosion := explosionArt Source.packets fire

def emit : String :=
  let dots := opening.ink.toArray.flatten
  let runs := explosion.packets.toArray.flatten
  let ink := Emit.bytes ⟨dots.map Prod.snd⟩
  let starts := Emit.column 64001 (runs.map (·.start))
  let stops := Emit.column 64001 (runs.map fun r => r.start+r.count)
  let inks := Emit.bytes ⟨runs.map (·.color)⟩
  String.join [
    s!"private def dots := Vector.zip {Emit.values (dots.map Prod.fst)} (pixels (w := 1) (h := {dots.size}) ({ink}))\n",
    s!"def opening : Alku.Art := ⟨{Emit.pixels opening.sky}, {Emit.palette horizon}, {Emit.rows "dots" opening.ink}⟩\n",
    s!"private def runs := strokes {starts} {stops} ({inks})\n",
    s!"def explosion : Pam.Art := ⟨{Emit.rows "runs" explosion.packets}, {Emit.palette fire}⟩\n",
    s!"def pad : Pixels 320 200 := pixels ({Emit.bytes landing.data})\n",
    s!"def lights : Palette := {Emit.palette lights}\n"]
