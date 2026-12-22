import AssetCompiler.Artwork
import AssetCompiler.Source
import AssetCompiler.Emit

namespace AssetCompiler.Opening
open Second

/-- The intro's two unpacked rasters use the older FC header. -/
private def sheet (w h : Nat) (raw : Bytes (784+w*h))
    (_header : raw.word 0 = 0xfcfc ∧ raw.word 2 = w ∧ raw.word 4 = h := by native_decide) :=
  raw.slice 784 (w*h)

def sky := (sheet 640 200 Source.horizon).slice 0 (640*150)
def font := sheet 1500 30 Source.font
def horizon := palette (Source.horizon.slice 16 768) (by native_decide)
def fire := palette Source.fire (by native_decide)

private def background : Bitmap := ⟨Source.landing, by native_decide, by native_decide⟩

-- The first 192 entries come from the scene. The remaining 64 are
-- the landscape colors shared with ALKU.
private def joint : Bytes 768 :=
  let a := Source.objects.slice 16 576
  let b := background.data.slice 16 192
  ⟨a.data ++ b.data, by rw [ByteArray.size_append, a.size_eq, b.size_eq]⟩

def landing := background.data.slice 784 64000
def lights := palette joint (by native_decide)

def emit : String := String.join [
  Emit.table "sky" sky, Emit.table "font" font,
  "def skyPalette : Palette := " ++ Emit.palette horizon ++ "\n",
  Emit.table "explosion" Source.packets,
  "def fire : Palette := " ++ Emit.palette fire ++ "\n",
  Emit.table "landing" landing,
  "def lights : Palette := " ++ Emit.palette lights ++ "\n",
  Emit.table "model1" Source.model1, Emit.table "model2" Source.model2,
  Emit.table "model3" Source.model3, Emit.table "objects" Source.objects,
  Emit.table "scenes" Source.scenes, Emit.table "flight" Source.flight]

end AssetCompiler.Opening
