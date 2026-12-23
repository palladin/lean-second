import AssetCompiler.Inputs
import AssetCompiler.Media
import AssetCompiler.Emit

namespace AssetCompiler.Lens
open Second Second.Lens

/-- Each row contains four drawing passes. The middle two supply explicit
    pairs of addresses, the last restores the rim of the portrait. -/
private def decode (layers : Vector ByteArray 4) : Option (Vector (Array Refraction) 116) :=
  Vector.ofFnM fun row => do
    let mut samples := #[]
    for layer in List.finRange 4 do
      let src := layers[layer]
      let read (p : Nat) := Data.readAt src p Data.word
      let start ← read (4*row.val)
      let count ← read (4*row.val+2)
      if count == 0 || (layer == 0 && count < 4) then continue
      guard (start ≥ 480)
      let base ← read start
      let paired := layer == 1 || layer == 2
      for i in [:count] do
        let p := start+2+i*(if paired then 4 else 2)
        let fromPixel ← read (if paired then p+2 else p)
        let toPixel ← if layer == 0 then pure i else read p
        samples := samples.push ⟨(base+fromPixel).toUInt16,(base+toPixel).toUInt16,
                                (64*(layer.val+1)).toUInt8⟩
    return samples

private def tables := #v[Media.lensCore.data, Media.lensGlass.data,
                          Media.lensEdge.data, Media.lensRestore.data]
private def lens := (decode tables).get (by native_decide)

private def tint (base : Palette) (header : Bytes 215)
    (_ : header.word 0 = 152 ∧ header.word 2 = 116 := by native_decide) : Palette :=
  Vector.ofFn fun i =>
    let c := base[i.val%64]
    if h : i.val < 64 then c else
      let add (j : Fin 3) (v : Fin 64) :=
        Color.dac (v.val + (header.get ⟨4 + 3*(i.val/64-1) + j.val,by omega⟩).toNat)
      ⟨add 0 c.r,add 1 c.g,add 2 c.b⟩

/-- Resolve all four address passes and split the two portions of LENS.EXP.
    The player receives signed coordinates in the correct order. -/
def emit : String := Id.run do
  let mut v := #[]
  let mut rows := #[]
  for k in List.finRange 116 do
    let y : Fin 116 := ⟨if k.val%2 == 0 then k.val/2 else 115-k.val/2, by split <;> omega⟩
    let samples := lens[y]
    let core := (samples.filter (·.bank == 64)).size
    rows := rows.push s!"(⟨{y.val},{v.size},{core},{samples.size},by decide⟩ : Lens.Row)"
    v := v ++ samples
  let src := Emit.u16 (v.map (·.read))
  let dst := Emit.u16 (v.map (·.write))
  let banks := Emit.bytes ⟨v.map (·.bank)⟩
  let xy (k : Fin 2) := Emit.i16 ((Vector.ofFn fun i : Fin 715 =>
    (track.motion.word (4*i.val + 2*k.val)).toUInt16).toArray)
  let pose (k : Fin 4) := Emit.i16 ((Vector.ofFn fun i : Fin 2000 =>
    (track.motion.word (4*715 + 8*i.val + 2*k.val)).toUInt16).toArray)
  let colors := tint portrait.colors Media.lensHeader
  return s!"def lens : Lens.Plan := ⟨refractions {src} {dst} ({banks}), {Emit.vector rows}⟩\n" ++
  s!"def portrait : Zoom.Portrait := ⟨{Emit.pixels portrait.pixels}, {Emit.palette portrait.colors}, " ++
  s!"{Emit.palette colors}, Vector.zip {xy 0} {xy 1}, poses {pose 0} {pose 1} {pose 2} {pose 3}⟩\n"

end AssetCompiler.Lens
