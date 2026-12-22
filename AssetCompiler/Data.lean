import Second.Embedded

namespace Second

namespace Bytes

/-- Slicing a fixed layout needs only an offset proof. -/
def slice (b : Bytes n) (offset count : Nat) (fits : offset + count ≤ n := by omega) :
    Bytes count :=
  ⟨b.data.extract offset (offset + count), by
    rw [ByteArray.size_extract, b.size_eq, Nat.min_eq_left fits]
    omega⟩

@[inline] def word (b : Bytes n) (i : Nat) (h : i + 1 < n := by omega) : Nat :=
  (b.get ⟨i, by omega⟩).toNat + (b.get ⟨i+1, h⟩).toNat * 256

@[inline] def dword (b : Bytes n) (i : Nat) (h : i + 3 < n := by omega) : Nat :=
  b.word i + b.word (i+2) * 65536

def words (b : Bytes (2*n)) : Vector UInt16 n :=
  Vector.ofFn fun i => (b.word (2*i.val)).toUInt16

def atOffset (b : Bytes n) (start count : Nat) : Option (Bytes count) :=
  if fits : start+count ≤ n then some (b.slice start count fits) else none

def signed (b : Bytes n) (i : Nat) (h : i+1 < n := by omega) : Int :=
  (b.word i h).toUInt16.toInt16.toInt

def colors (b : Bytes 768) (bounds : ∀ i, (b.get i).toNat < 64 := by native_decide) : Palette :=
  Vector.ofFn fun i =>
    let channel (c : Fin 3) : Fin 64 :=
      let j : Fin 768 := ⟨3*i.val+c.val, by omega⟩
      ⟨_, bounds j⟩
    ⟨channel 0,channel 1,channel 2⟩

end Bytes

/- Bounded little-endian readers for the original table formats.
    Only a successful parse can be embedded in a scene. -/
namespace Data

abbrev Read := StateT Nat Option

def take (src : ByteArray) (n : Nat) : Read (Bytes n) := do
  let i ← get
  if fits : i + n ≤ src.size then
    set (i+n)
    return (⟨src,rfl⟩ : Bytes src.size).slice i n fits
  else failure

def byte (src : ByteArray) : Read Nat := do
  let i ← get
  let b ← liftM src[i]?
  set (i+1)
  return b.toNat

def word (src : ByteArray) : Read Nat := do
  let lo ← byte src
  return lo + 256*(← byte src)

def long (src : ByteArray) : Read Nat := do
  let lo ← word src
  return lo + 65536*(← word src)

def bounded (n k : Nat) : Option (Fin n) :=
  if h : k < n then some ⟨k,h⟩ else none

def parse (src : ByteArray) (action : Read α) : Option α := do
  let (result, stop) ← action.run 0
  guard (stop == src.size)
  return result

/-- Reassemble sparse data sections at their original offsets. -/
private def expand (n : Nat) (src : ByteArray) : Option (Bytes n) := parse src do
  guard ((← take src 8).data == "SRDATA01".toUTF8 && (← long src) == n)
  discard <| take src (4*(← long src))
  let count ← long src
  let mut out := ByteArray.mk (Array.replicate n 0)
  for _ in [:count] do
    let pos ← long src
    let size ← long src
    guard (pos + size ≤ n)
    let block ← take src size
    out := block.data.copySlice 0 out pos size
  if h : out.size = n then return ⟨out,h⟩
  else failure

def regions (n : Nat) (src : Bytes size)
    (ok : (expand n src.data).isSome := by native_decide) : Bytes n :=
  (expand n src.data).get ok

end Data

end Second
