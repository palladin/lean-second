import Second.Asset
import Second.Scene

namespace Second.Logo

structure Picture where
  pixels : Pixels 320 400
  palette : Palette

/-- Each row has its own byte count. A run must fit in that row in both
    the encoded stream and the output raster. -/
private def row (src : ByteArray) (out : Array UInt8) : Decode (Array UInt8) := do
  let endPos := out.size + 320
  let mut pixels := out
  let mut run := 0
  for byte in src do
    if run > 0 then
      for _ in [:run] do pixels := pixels.push byte
      run := 0
    else if byte < 128 then pixels := pixels.push byte
    else if byte == 128 then throw "empty logo run"
    else run := byte.toNat - 128
    if pixels.size + run > endPos then throw "logo run crosses scanline"
  unless run == 0 && pixels.size == endPos do throw "short logo scanline"
  return pixels

def decode (data : ByteArray) : Decode Picture := do
  let header ← region data 0 16
  unless header.word 0 == 0xfcfd && header.word 2 == 320 && header.word 4 == 400 &&
         header.word 6 == 256 && header.word 8 == 49 do throw "expected a 320×400 FC logo"
  let palette ← (← region data 16 768).palette
  let mut pixels := Array.emptyWithCapacity (320*400)
  let mut pos := 784
  for _ in [:400] do
    let size := (← region data pos 2).word 0
    pixels ← row (← region data (pos+2) size).data pixels
    pos := pos + 2 + size
  unless pos == data.size do throw "trailing logo data"
  if h : pixels.size = 320*400 then return ⟨⟨pixels, h⟩, palette⟩
  throw "incomplete logo"

def reveal (picture : Picture) (lead : Nat) : Scene ticks Unit :=
  let frame : Frame := ⟨320, 400, picture.pixels, picture.palette⟩
  Scene.draw fun t => frame.tint (Color.blend .white (128 - (t.val - lead)))

end Second.Logo
