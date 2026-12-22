import Second.Embedded
import Second.Show

namespace Second

private def assemble : Decode Show := do
  let opening ← Logo.decode Embedded.title.data
  let closing ← Logo.decode Embedded.logo.data
  let portrait ← Zoom.decode Embedded.lens Embedded.track
  let tunnel := Tunnel.scene Embedded.path Embedded.tunnel
  let visuals : Visuals := ⟨opening, tunnel, Zoom.scene portrait, closing⟩
  let song ← Audio.Song.decode Embedded.music.data
  if covered : visuals.timeline.samples ≤ song.duration then
    return ⟨visuals, song, covered⟩
  throw "music ends before the last video frame"

-- Preserve the decoder's diagnostic when a source asset is malformed.
#eval IO.ofExcept (assemble.map fun _ => ())

/-- The compiler checks the complete cut before exposing it to playback. -/
def demo : Show := assemble.toOption.get (by native_decide)

end Second
