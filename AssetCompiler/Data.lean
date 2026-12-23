import Second.Bytes
import Second.Video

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

/-- The input is fixed for the entire parse. The extra cursor position
    is EOF, including for an empty source. -/
structure Read (size : Nat) (α : Type) where
  private mk ::
  private reader : ReaderT (Bytes size) (StateT (Fin (size+1)) Option) α

-- Expose composition and failure. Only the primitives below can
-- supply the input or move the cursor.
instance : Monad (Read size) where
  pure a := ⟨pure a⟩
  bind a f := ⟨a.reader >>= fun x => (f x).reader⟩

instance : Alternative (Read size) where
  failure := ⟨failure⟩
  orElse a b := ⟨a.reader <|> (b ()).reader⟩

instance : MonadLift Option (Read size) where
  monadLift x := ⟨liftM x⟩

def position : Read size Nat := ⟨do return (← get).val⟩

def take (n : Nat) : Read size (Bytes n) := ⟨do
  let i := (← get).val
  if fits : i + n ≤ size then
    set (⟨i+n, by omega⟩ : Fin (size+1))
    return (← read).slice i n fits
  else failure⟩

def byte : Read size Nat := ⟨do
  let i := (← get).val
  if fits : i < size then
    set (⟨i+1, by omega⟩ : Fin (size+1))
    return ((← read).get ⟨i,fits⟩).toNat
  else failure⟩

def word : Read size Nat := do
  let lo ← byte
  return lo + 256*(← byte)

def long : Read size Nat := do
  let lo ← word
  return lo + 65536*(← word)

def bounded (n k : Nat) : Option (Fin n) :=
  if h : k < n then some ⟨k,h⟩ else none

def readAt (src : ByteArray) (start : Nat) (action : Read src.size α) : Option α := do
  if h : start ≤ src.size then (action.reader.run ⟨src,rfl⟩).run' ⟨start,by omega⟩
  else none

def parse (src : ByteArray) (action : Read src.size α) : Option α := do
  let (result, stop) ← (action.reader.run ⟨src,rfl⟩).run 0
  guard (stop.val == src.size)
  return result

/-- Reassemble sparse data sections at their original offsets. -/
private def expand (n : Nat) (src : ByteArray) : Option (Bytes n) := parse src do
  guard ((← take 8).data == "SRDATA01".toUTF8 && (← long) == n)
  discard <| take (4*(← long))
  let count ← long
  let mut out := ByteArray.mk (Array.replicate n 0)
  for _ in [:count] do
    let pos ← long
    let size ← long
    guard (pos + size ≤ n)
    let block ← take size
    out := block.data.copySlice 0 out pos size
  if h : out.size = n then return ⟨out,h⟩
  else failure

def regions (n : Nat) (src : Bytes size)
    (ok : (expand n src.data).isSome := by native_decide) : Bytes n :=
  (expand n src.data).get ok

end Data

end Second
