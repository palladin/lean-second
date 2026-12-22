import AssetCompiler.Tracker
import AssetCompiler.Source
import AssetCompiler.Artwork

namespace AssetCompiler

def track : LensTrack := ⟨Source.track, by native_decide⟩

def portrait : Portrait where
  data := Source.image
  header := by native_decide
  channels := by native_decide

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

-- Solve the dependent fields together. A sample or event can only be
-- inspected after its offsets and instrument bank have been certified.
def score : Tracker.Score := by
  refine {
    source := {
      layout := {
        data := Source.music
        header := ?_
        counts := ?_
        channels := ?_
        orders := ?_
        instruments := ?_
        patterns := ?_
      }
      instruments := ?_
      extents := ?_
    }
    events := ?_
  }
  -- Stop on the first unmet prerequisite. Repeat suppresses that diagnostic,
  -- so report the remaining goal explicitly when there is one.
  repeat native_decide
  first | done | native_decide

end AssetCompiler
