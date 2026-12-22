module
public import Std

public section

namespace Second

/-- A validated region. All offsets are relative to the beginning of the region. -/
structure Bytes (n : Nat) where
  data : ByteArray
  size_eq : data.size = n

namespace Bytes

/-- Slicing a fixed layout needs only an offset proof. -/
def slice (b : Bytes n) (offset count : Nat) (fits : offset + count ≤ n := by omega) :
    Bytes count :=
  ⟨b.data.extract offset (offset + count), by
    rw [ByteArray.size_extract, b.size_eq, Nat.min_eq_left fits]
    omega⟩

@[inline] def get (b : Bytes n) (i : Fin n) : UInt8 :=
  b.data[i.val]'(b.size_eq.symm ▸ i.isLt)

@[inline] def word (b : Bytes n) (i : Nat) (h : i + 1 < n := by omega) : Nat :=
  (b.get ⟨i, by omega⟩).toNat + (b.get ⟨i+1, h⟩).toNat * 256

@[inline] def dword (b : Bytes n) (i : Nat) (h : i + 3 < n := by omega) : Nat :=
  b.word i + b.word (i+2) * 65536

def words (b : Bytes (2*n)) : Vector UInt16 n :=
  Vector.ofFn fun i => (b.word (2*i.val)).toUInt16

end Bytes

end Second
