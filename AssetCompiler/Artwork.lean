import Second.Bytes
import Second.Effects.Logo

open Second

namespace AssetCompiler

abbrev SixBit (b : Bytes 768) := ∀ i, (b.get i).toNat < 64

private def palette (b : Bytes 768) (bounds : SixBit b) : Palette :=
  Vector.ofFn fun i =>
    let channel (c : Fin 3) : Fin 64 :=
      let j : Fin 768 := ⟨3*i.val + c.val, by omega⟩
      ⟨(b.get j).toNat, bounds j⟩
    ⟨channel 0, channel 1, channel 2⟩

structure LensTrack where
  data : Bytes (4 + 2*1430 + 8*2000)
  valid : data.word 2 = 1430

def LensTrack.motion (t : LensTrack) : Bytes (8*2000) :=
  t.data.slice (4 + 2*1430) (8*2000)

structure Portrait where
  data : Bytes (16 + 768 + 320*200)
  header : data.word 0 = 0x6855 ∧ data.word 4 = 320 ∧ data.word 6 = 200
  channels : SixBit (data.slice 16 768)

def Portrait.colors (p : Portrait) := palette (p.data.slice 16 768) p.channels

def Portrait.texture (p : Portrait) : Pixels 256 256 :=
  let source := p.data.slice 784 64000
  Vector.ofFn fun i =>
    let x := i.val % 256 + 32
    let row := i.val / 256 * 10 / 11 - 18
    let y : Fin 200 := if h : row < 200 then ⟨row, h⟩ else 0
    source.get ⟨y.val*320 + x, by omega⟩

namespace Raster

structure Line where
  runs : Array (Nat × UInt8) := #[]
  pending : Option Nat := none

def expand (line : Line) : Array UInt8 :=
  line.runs.flatMap fun (n, color) => Array.replicate n color

abbrev Complete (line : Line) :=
  line.pending = none ∧ (line.runs.all fun r => r.1 > 0) = true ∧ (expand line).size = 320

private def splitRuns (src : ByteArray) : Line := Id.run do
  let mut runs := #[]
  let mut pending := none
  for b in src do
    match pending with
    | some count =>
      runs := runs.push (count, b)
      pending := none
    | none =>
      if b < 128 then runs := runs.push (1, b)
      else pending := some (b.toNat - 128)
  return ⟨runs, pending⟩

/-- Advance by the declared lengths, including the two-byte count on each line.
    Exact final coverage rules out short headers, short payloads and trailing data. -/
def scan (src : ByteArray) : Vector Line 400 × Nat :=
  let lines : StateM Nat (Vector Line 400) := Vector.ofFnM fun _ => do
    let offset ← get
    let start := offset + 2
    let len := (src.extract offset start).data.foldr (fun b n => b.toNat + 256*n) 0
    set (start + len)
    return splitRuns (src.extract start (start + len))
  lines.run 784

abbrev Valid (src : ByteArray) :=
  let (lines, stop) := scan src
  stop = src.size ∧ ∀ i, Complete (lines.get i)

def pixels (src : ByteArray) (valid : Valid src) : Pixels 320 400 :=
  let lines := (scan src).1
  let rows : Vector (Vector UInt8 320) 400 :=
    Vector.ofFn fun i => ⟨expand (lines.get i), (valid.2 i).2.2⟩
  rows.flatten

end Raster

structure LogoFile (n : Nat) where
  data : Bytes n
  fits : 784 ≤ n
  header : data.word 0 = 0xfcfd ∧ data.word 2 = 320 ∧ data.word 4 = 400 ∧
           data.word 6 = 256 ∧ data.word 8 = 49
  channels : SixBit (data.slice 16 768)
  raster : Raster.Valid data.data

def LogoFile.picture (f : LogoFile n) : Logo.Picture :=
  ⟨Raster.pixels f.data.data f.raster, palette (f.data.slice 16 768 f.fits) f.channels⟩

end AssetCompiler
