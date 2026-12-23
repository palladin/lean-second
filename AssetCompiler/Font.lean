import Second.Video
import AssetCompiler.Data

namespace Second.Font

structure Glyph (pitch : Nat) where
  left : Nat
  width : Nat
  fits : left + width ≤ pitch

/-- Blank columns separate the letters on a font sheet. Include a final
    blank column so the last letter can end at the edge of the sheet. -/
def spans (sheet : Pixels w h) : Array (Glyph w) := Id.run do
  let mut result := #[]
  let mut first := 0
  for hx : x in [:w+1] do
    have : x < w+1 := hx.upper
    let mut ink := false
    if fits : x < w then
      for hy : y in [:h] do
        if sheet.atXY ⟨x, fits⟩ ⟨y, hy.upper⟩ != 0 then
          ink := true
          break
    if !ink then
      if nonempty : first < x then
        result := result.push ⟨first, x-first, by omega⟩
      first := x+1
  return result

structure Face (w h : Nat) where
  pixels : Pixels w h
  glyphs : Vector (Glyph w) 256

def read (sheet : Pixels w h) (alphabet : Bytes n) (gap : Nat) (unused : Nat := 0) : Option (Face w h) := do
  let glyphs := spans sheet
  if h : glyphs.size = n+unused then
    let mut lookup : Vector (Glyph w) 256 := .replicate _ ⟨0,0,by omega⟩
    for hi : i in [:n] do
      have : i < n := hi.upper
      let c := alphabet.get ⟨i,this⟩
      lookup := lookup.set c.toNat (glyphs[i]'(by omega)) c.toNat_lt
    if fits : gap ≤ w then return ⟨sheet,lookup.set 32 ⟨0,gap,by omega⟩⟩
    else failure
  else failure

/-- Lay out a centered line. Credit captions use every second scanline. -/
def line (width height step : Nat) (face : Face w h) (codes : Array UInt8)
    (phase : Fin step) :
    Option (Pixels width height) := do
  let size := codes.foldl (fun x c => x + (face.glyphs.get c.toFin).width + 2) 0
  guard (size ≤ width && (step == 2 || size < width))
  let mut x := if step == 2 then width/2 - size/2 else (width-1-size)/2
  let mut out : Pixels width height := .replicate _ 0
  for c in codes do
    let glyph := (face.glyphs.get c.toFin)
    if c != 32 then
      guard (step == 1 || glyph.width > 0)
      for hy : y in [:height] do
        let src ← Data.bounded h (y*step + phase.val)
        for hk : k in [:glyph.width] do
          have : k < glyph.width := hk.upper
          let ink := face.pixels.atXY ⟨glyph.left+k,by have := glyph.fits; omega⟩ src
          if fits : width*y+x+k < width*height then out := out.set (width*y+x+k) ink fits
          else failure
    x := x + glyph.width + 2
  return out

end Second.Font
