import Second.Bytes
import Second.Video

namespace Second

/-- A VGA palette contains 256 triples of six-bit channel values. -/
def Bytes.palette (b : Bytes 768) : Decode Palette :=
  Vector.ofFnM fun i => do
    let channel (c : Fin 3) : Decode (Fin 64) := do
      let v := (b.get ⟨3*i.val + c.val, by omega⟩).toNat
      if h : v < 64 then return ⟨v, h⟩
      throw s!"invalid VGA channel {v} at color {i.val}"
    return ⟨← channel 0, ← channel 1, ← channel 2⟩

end Second
