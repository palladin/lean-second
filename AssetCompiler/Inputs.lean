import AssetCompiler.Tracker
import AssetCompiler.Source
import AssetCompiler.Artwork
import AssetCompiler.PBM

namespace AssetCompiler

def track : LensTrack := ⟨Source.track, by native_decide⟩

def portrait : PBM.Picture := (PBM.decode Source.image).get (by native_decide)

def title : LogoFile 44575 where
  data := Source.title
  fits := by decide
  header := by native_decide
  channels := by native_decide
  raster := by native_decide

def logo : LogoFile 45884 where
  data := Source.logo
  fits := by decide
  header := by native_decide
  channels := by native_decide
  raster := by native_decide

def platform : Bitmap where
  data := Source.platform
  header := by native_decide
  channels := by native_decide

def troll : LogoFile 70718 where
  data := Source.troll
  fits := by decide
  header := by native_decide
  channels := by native_decide
  raster := by native_decide

def ice : LogoFile 58566 where
  data := Source.ice
  fits := by decide
  header := by native_decide
  channels := by native_decide
  raster := by native_decide

-- Check both directories, then their sample extents, then the events
-- against the resulting bank. No file parsing is needed at playback.
local macro "certifyModule " file:term : tactic => `(tactic| (
  refine ⟨⟨⟨$file, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  all_goals native_decide))

def score : Tracker.Score Tracker.main := by certifyModule Source.music
def introduction : Tracker.Score Tracker.intro := by certifyModule Source.prelude

end AssetCompiler
