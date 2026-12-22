module
public import Second.Bytes

namespace Second.Embedded

/-- Inverse of the byte-to-scalar encoding in the Lake target. -/
private def unpack (s : String) : ByteArray :=
  s.foldl (fun bytes c => bytes.push (c.toNat - 1).toUInt8) (ByteArray.emptyWithCapacity s.length)

-- Name the inputs so a failed length check prints the asset name and
-- expected size without dumping the entire binary literal.
private def titleData  := unpack (include_str "../.lake/build/assets/SRTITLE.UP")
private def logoData   := unpack (include_str "../.lake/build/assets/PIC.UH")
private def tunnelData := unpack (include_str "../.lake/build/assets/TUNNEL.DAT")
private def pathData   := unpack (include_str "../.lake/build/assets/SINIT.DAT")
private def lensData   := unpack (include_str "../.lake/build/assets/LENS.EXB")
private def trackData  := unpack (include_str "../.lake/build/assets/LENS.EXP")
private def musicData  := unpack (include_str "../.lake/build/assets/MUSIC1.S3M")

public def title : Bytes 44575 := ⟨titleData, by native_decide⟩
public def logo : Bytes 45884 := ⟨logoData, by native_decide⟩
public def tunnel : Bytes (138 * 64 * 4) := ⟨tunnelData, by native_decide⟩
public def path : Bytes (2 * (4097 + 2049)) := ⟨pathData, by native_decide⟩
public def lens : Bytes (16 + 768 + 320 * 200) := ⟨lensData, by native_decide⟩
public def track : Bytes (4 + 2 * 1430 + 8 * 2000) := ⟨trackData, by native_decide⟩
public def music : Bytes 600860 := ⟨musicData, by native_decide⟩

end Second.Embedded
