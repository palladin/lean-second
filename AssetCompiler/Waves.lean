import Second.Bytes

open Second

namespace AssetCompiler.Waves

/-- The assembler byte and word declarations and the DAC initializer all
    contain unsigned decimal entries. Keep the text out of the player. -/
private def numbers (text : String) : Array Nat := Id.run do
  let mut result := #[]
  let mut current : Option Nat := none
  for c in text.push ',' do
    if c.isDigit then
      current := some (10 * current.getD 0 + (c.toNat - '0'.toNat))
    else if let some value := current then
      result := result.push value
      current := none
  return result

private def unsigned (text : String) : Bool :=
  text.toList.all fun c => c.isDigit || c.isWhitespace || "dbw,{};".toList.contains c

private def table (text : String) (n bound : Nat)
    (_syntax : unsigned text = true := by native_decide)
    (size : (numbers text).size = n := by native_decide)
    (range : ∀ i : Fin n, ((⟨numbers text, size⟩ : Vector Nat n).get i) < bound := by native_decide) :
    Vector (Fin bound) n :=
  let v : Vector Nat n := ⟨numbers text, size⟩
  Vector.ofFn fun i => ⟨v.get i, range i⟩

private def words (v : Vector (Fin k) n) (_ : k ≤ 65536 := by decide) : Bytes (n*2) :=
  let data := (v.map fun i => #v[i.val.toUInt8, (i.val / 256).toUInt8]).flatten
  ⟨⟨data.toArray⟩, data.size_toArray⟩

private def bytes (v : Vector (Fin k) n) (fits : k ≤ 256 := by decide) : Bytes n :=
  let data := v.map fun i => UInt8.ofNatLT i.val (by unfold UInt8.size; omega)
  ⟨⟨data.toArray⟩, data.size_toArray⟩

private def sine4 := include_str "../assets/LSINI4.INC"
private def sine16 := include_str "../assets/LSINI16.INC"
private def phaseData := include_str "../assets/PSINI.INC"
private def rampData := include_str "../assets/PTAU.INC"

private def coefficients := include_str "../assets/SPLINE.INC"

def spline := words (table (String.intercalate "\n" (coefficients.splitOn "\n").tail) 1024 32768)
def narrow := words (table sine4 8192 2048)
def broad := words (table sine16 8192 2048)
def phase := bytes (table phaseData 16384 128)
def ramp := bytes (table rampData 129 64)

end AssetCompiler.Waves
