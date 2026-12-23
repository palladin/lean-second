module

public section

namespace Second

/-- A validated region. All offsets are relative to the beginning of the region. -/
structure Bytes (n : Nat) where
  data : ByteArray
  size_eq : data.size = n

namespace Bytes

@[inline] def toArray (b : Bytes n) : Array UInt8 := b.data.data

@[inline] def toVector (b : Bytes n) : Vector UInt8 n := ⟨b.toArray,b.size_eq⟩

@[inline] def get (b : Bytes n) (i : Fin n) : UInt8 :=
  b.data[i.val]'(b.size_eq.symm ▸ i.isLt)

end Bytes

end Second
