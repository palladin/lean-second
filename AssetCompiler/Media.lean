import Second.Embedded

open Second

namespace AssetCompiler.Media

open Embedded

/-- Files with their own internal directories carry the measured extent. -/
private def blob (s : String) : Σ n, Bytes n :=
  let b := Embedded.unpack s
  ⟨b.size,b,rfl⟩

def hills := bytes 64778 (include_str "../.lake/build/sourceBytes/HILLBACK.CLX")
def forestText := bytes 21258 (include_str "../.lake/build/sourceBytes/O2.SCI")
def forestA := bytes 25088 (include_str "../.lake/build/sourceBytes/POS1.DAT")
def forestB := bytes 25064 (include_str "../.lake/build/sourceBytes/POS2.DAT")
def forestC := bytes 25114 (include_str "../.lake/build/sourceBytes/POS3.DAT")
def water := bytes 64778 (include_str "../.lake/build/sourceBytes/BKG.CLX")
def waterText := bytes 14778 (include_str "../.lake/build/sourceBytes/MIEKKA.SCI")
def waterA := bytes 23096 (include_str "../.lake/build/sourceBytes/WAT1.DAT")
def waterB := bytes 23034 (include_str "../.lake/build/sourceBytes/WAT2.DAT")
def waterC := bytes 27818 (include_str "../.lake/build/sourceBytes/WAT3.DAT")
def lensHeader := bytes 215 (include_str "../.lake/build/sourceBytes/LENS.EX0")
def lensCore := bytes 19588 (include_str "../.lake/build/sourceBytes/LENS.EX1")
def lensGlass := bytes 6860 (include_str "../.lake/build/sourceBytes/LENS.EX2")
def lensEdge := bytes 1538 (include_str "../.lake/build/sourceBytes/LENS.EX3")
def lensRestore := bytes 6252 (include_str "../.lake/build/sourceBytes/LENS.EX4")
def cube := bytes 22713 (include_str "../.lake/build/sourceBytes/PLZPART.srd")
def waveX := bytes 65536 (include_str "../.lake/build/sourceBytes/W1DTA.BIN")
def waveY := bytes 65536 (include_str "../.lake/build/sourceBytes/W2DTA.BIN")
def cards := bytes 414457 (include_str "../.lake/build/sourceBytes/CRED.srd")
def roll := bytes 39372 (include_str "../.lake/build/sourceBytes/ENDSCRL.srd")
def text := bytes 6141 (include_str "../.lake/build/sourceBytes/ENDSCROL.TXT")
def starText := bytes 16064 (include_str "../.lake/build/sourceBytes/TEXTS.16")
def city := bytes 900 (include_str "../.lake/build/sourceBytes/U2E.00M")
def directory := bytes 8 (include_str "../.lake/build/sourceBytes/U2E.0AA")
def motion := bytes 77069 (include_str "../.lake/build/sourceBytes/U2E.0AB")

/-- The city reuses meshes across instances. Each object file has its own extent. -/
def models : Vector (Σ n, Bytes n) 42 := #v[
  blob (include_str "../.lake/build/sourceBytes/U2E.001"),
  blob (include_str "../.lake/build/sourceBytes/U2E.002"),
  blob (include_str "../.lake/build/sourceBytes/U2E.003"),
  blob (include_str "../.lake/build/sourceBytes/U2E.004"),
  blob (include_str "../.lake/build/sourceBytes/U2E.005"),
  blob (include_str "../.lake/build/sourceBytes/U2E.006"),
  blob (include_str "../.lake/build/sourceBytes/U2E.007"),
  blob (include_str "../.lake/build/sourceBytes/U2E.008"),
  blob (include_str "../.lake/build/sourceBytes/U2E.009"),
  blob (include_str "../.lake/build/sourceBytes/U2E.010"),
  blob (include_str "../.lake/build/sourceBytes/U2E.011"),
  blob (include_str "../.lake/build/sourceBytes/U2E.012"),
  blob (include_str "../.lake/build/sourceBytes/U2E.013"),
  blob (include_str "../.lake/build/sourceBytes/U2E.014"),
  blob (include_str "../.lake/build/sourceBytes/U2E.015"),
  blob (include_str "../.lake/build/sourceBytes/U2E.016"),
  blob (include_str "../.lake/build/sourceBytes/U2E.017"),
  blob (include_str "../.lake/build/sourceBytes/U2E.018"),
  blob (include_str "../.lake/build/sourceBytes/U2E.019"),
  blob (include_str "../.lake/build/sourceBytes/U2E.020"),
  blob (include_str "../.lake/build/sourceBytes/U2E.021"),
  blob (include_str "../.lake/build/sourceBytes/U2E.022"),
  blob (include_str "../.lake/build/sourceBytes/U2E.023"),
  blob (include_str "../.lake/build/sourceBytes/U2E.024"),
  blob (include_str "../.lake/build/sourceBytes/U2E.025"),
  blob (include_str "../.lake/build/sourceBytes/U2E.026"),
  blob (include_str "../.lake/build/sourceBytes/U2E.027"),
  blob (include_str "../.lake/build/sourceBytes/U2E.028"),
  blob (include_str "../.lake/build/sourceBytes/U2E.029"),
  blob (include_str "../.lake/build/sourceBytes/U2E.030"),
  blob (include_str "../.lake/build/sourceBytes/U2E.031"),
  blob (include_str "../.lake/build/sourceBytes/U2E.032"),
  blob (include_str "../.lake/build/sourceBytes/U2E.033"),
  blob (include_str "../.lake/build/sourceBytes/U2E.034"),
  blob (include_str "../.lake/build/sourceBytes/U2E.035"),
  blob (include_str "../.lake/build/sourceBytes/U2E.036"),
  blob (include_str "../.lake/build/sourceBytes/U2E.037"),
  blob (include_str "../.lake/build/sourceBytes/U2E.038"),
  blob (include_str "../.lake/build/sourceBytes/U2E.039"),
  blob (include_str "../.lake/build/sourceBytes/U2E.040"),
  blob (include_str "../.lake/build/sourceBytes/U2E.041"),
  blob (include_str "../.lake/build/sourceBytes/U2E.042")]

end AssetCompiler.Media
