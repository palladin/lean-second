import AssetCompiler.Opening
import AssetCompiler.Inputs
import AssetCompiler.Emit
import AssetCompiler.Waves

open AssetCompiler

-- The intro player overrides MUSIC0's stored 125 BPM with 120.
private def intro := Second.Audio.Song.ofRows (introduction.chart 0 16 996) ⟨6, by decide⟩
  ⟨120, by decide⟩ 5976 (by native_decide)

-- MUSIC0 resumes at order 18 and later jumps from order 63 back to 33.
private def reprise := Second.Audio.Song.ofRows (introduction.chart 18 62 3486) ⟨6, by decide⟩
  ⟨120, by decide⟩ 24774 (by native_decide)

-- The independent starfield begins at order 70. B19 jumps to order 25.
private def hidden := Second.Audio.Song.ofRows (introduction.chart 70 15 872) ⟨6, by decide⟩
  ⟨120, by decide⟩ 5648 (by native_decide)

private def chart := score.chart 0 99 5220
private def song := Second.Audio.Song.ofRows chart ⟨3, by decide⟩ ⟨130, by decide⟩ 21052
  (by native_decide)

/-- Emit sized tables and checked scores. Second.Prologue checks the glyphs,
    flight data and explosion packets against the opening scene types. -/
private def contents : String :=
  String.join [
    "import Second.Embedded\nimport Second.Audio.Song\n",
    "import Second.Effects.Logo\nimport Second.Effects.Zoom\n\n",
    "namespace Second.Embedded\nopen Audio\n\n",
    Emit.picture "title" title.picture, Emit.picture "logo" logo.picture,
    Emit.table "tunnel" Source.tunnel, Emit.table "path" Source.path,
    Emit.platform (platform.data.slice 784 64000) platform.colors,
    Emit.picture "troll" troll.picture, Emit.picture "ice" ice.picture,
    Emit.table "rings" Source.rings, Emit.table "mask" Source.mask,
    Emit.table "narrow" Waves.narrow, Emit.table "broad" Waves.broad,
    Emit.table "phase" Waves.phase, Emit.table "ramp" Waves.ramp,
    Emit.table "spline" Waves.spline,
    Emit.portrait portrait.pixels portrait.colors track.motion,
    Opening.emit,
    "namespace Intro\n", Emit.song intro, "end Intro\n",
    "namespace Hidden\n", Emit.song hidden, "end Hidden\n",
    "namespace Reprise\n", Emit.song reprise, "end Reprise\n", Emit.song song,
    "\nend Second.Embedded\n"]

def main : IO Unit := IO.print contents
