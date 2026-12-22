import Second.Bytes
import Second.Video

namespace Second.Embedded

/-- The low byte of each scalar, offset by the ASCII space, stores one byte. -/
private def unpack (s : String) : ByteArray :=
  s.foldl (fun b c => b.push (c.toNat - 32).toUInt8) (ByteArray.emptyWithCapacity s.length)

/-- Files with their own internal directories carry the measured extent. -/
def blob (s : String) : Σ n, Bytes n :=
  let b := unpack s
  ⟨b.size,b,rfl⟩

def bytes (n : Nat) (s : String) (size : (unpack s).size = n := by native_decide) : Bytes n :=
  ⟨unpack s, size⟩

def pixels (b : Bytes (w * h)) : Pixels w h :=
  ⟨b.data.data, b.size_eq⟩

end Second.Embedded
