import AssetCompiler.Data
import Second.Embedded

open Second

namespace AssetCompiler.PBM

open Second.Data

/-- Only indices 0–63 are available to the portrait. The lens supplies
    the upper two bits to select a highlight palette. -/
structure Picture where
  pixels : Pixels 320 200
  colors : Palette
  inBank : pixels.toArray.all (· < 64) = true

private def bigEndian (src : ByteArray) (count : Nat) : Read Nat := do
  let mut value := 0
  for _ in [:count] do value := 256*value + (← byte src)
  return value

/-- ByteRun1 packets end at scanline boundaries. A control byte of
    128 is a no-op, so bound the loop by input bytes consumed. -/
private def expand (body : ByteArray) : Option (Pixels 320 200) := parse body do
  let mut out := ByteArray.emptyWithCapacity 64000
  for y in [:200] do
    let stop := 320*(y+1)
    for _ in [:body.size] do
      if out.size == stop then break
      let code ← byte body
      if code == 128 then continue
      let n := if code < 128 then code+1 else 257-code
      guard (out.size+n ≤ stop)
      if code < 128 then out := out ++ (← take body n).data
      else
        let color := (← byte body).toUInt8
        for _ in [:n] do out := out.push color
    guard (out.size == stop)
  if h : out.size = 320*200 then return Embedded.pixels ⟨out,h⟩
  else failure

private def colors (cmap : Bytes 768) : Palette :=
  Vector.ofFn fun i =>
    let channel (c : Fin 3) : Fin 64 :=
      let v := cmap.get ⟨3*i.val+c.val, by omega⟩
      ⟨v.toNat/4, by have := v.toNat_lt; omega⟩
    ⟨channel 0,channel 1,channel 2⟩

/-- Read the artist's packed IFF bitmap. Skip animation metadata and the
    thumbnail by their declared sizes, including the even-byte padding. -/
def decode (file : Bytes n) : Option Picture := parse file.data do
  let src := file.data
  let tag := (·.data) <$> take src 4
  guard ((← tag) == "FORM".toUTF8 && (← bigEndian src 4) + 8 == n && (← tag) == "PBM ".toUTF8)
  let mut header := false
  let mut pal := none
  let mut image := none
  for _ in [:n/8] do
    if (← get) == n then break
    let name ← tag
    let size ← bigEndian src 4
    if name == "BMHD".toUTF8 then
      guard (!header && size == 20)
      guard ((← bigEndian src 2) == 320 && (← bigEndian src 2) == 200)
      discard <| take src 4
      guard ((← byte src) == 8 && (← byte src) == 0 && (← byte src) == 1)
      discard <| take src 9
      header := true
    else if name == "CMAP".toUTF8 then
      guard (pal.isNone && size == 768)
      pal := some (colors (← take src 768))
    else if name == "BODY".toUTF8 then
      guard (header && image.isNone)
      image := some (← liftM (expand (← take src size).data))
    else discard <| take src size
    if size%2 == 1 then discard <| byte src
  let pixels ← liftM image
  let palette ← liftM pal
  if h : pixels.toArray.all (· < 64) = true then return ⟨pixels,palette,h⟩
  else failure

end AssetCompiler.PBM
