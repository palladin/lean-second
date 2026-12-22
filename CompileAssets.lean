import AssetCompiler.Inputs
import AssetCompiler.Emit

open AssetCompiler

private def song := score.song (by native_decide)

/-- Only the certified values reach the emitter. The player imports this output. -/
private def contents : String :=
  String.join [
    "import Second.Embedded\nimport Second.Audio.Song\n",
    "import Second.Effects.Logo\nimport Second.Effects.Zoom\n\n",
    "namespace Second.Embedded\nopen Audio\n\n",
    Emit.picture "title" title.picture, Emit.picture "logo" logo.picture,
    Emit.table "tunnel" Source.tunnel, Emit.table "path" Source.path,
    Emit.portrait portrait.texture portrait.colors track.motion, Emit.song song,
    "\nend Second.Embedded\n"]

def main : IO Unit := IO.print contents
