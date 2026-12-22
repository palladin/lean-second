import Second.Playback

namespace Second.Headless

structure Report where
  frames : Nat := 0
  samples : Nat := 0
  last : Option Frame := none
  audio : Option ByteArray := none
  peak : Nat := 0

/-- An interpreter with no clock, device or filesystem. Audio storage is opt-in. -/
instance : MonadDemo (StateM Report) where
  present _ frame audio := do
    let mut peak := (← get).peak
    for s in audio.toArray do
      peak := max peak (max s.left.toInt.natAbs s.right.toInt.natAbs)
    modify fun report =>
      { frames := report.frames + 1
        samples := report.samples + audio.size
        last := some frame
        audio := report.audio.map (· ++ pcmBytes audio)
        peak }
    return true

def run (capture : Bool) (program : StateM Report Unit) : Report :=
  let initial : Report := { audio := if capture then some .empty else none }
  (program.run initial).2

def ppm (f : Frame) : ByteArray :=
  s!"P6\n{f.width} {f.height}\n255\n".toUTF8 ++ f.rgb

def wav (pcm : ByteArray) : ByteArray :=
  let word (n : Nat) := ByteArray.mk #[n.toUInt8, (n / 256).toUInt8]
  let dword (n : Nat) := word n ++ word (n / 65536)
  "RIFF".toUTF8 ++ dword (pcm.size + 36) ++ "WAVEfmt ".toUTF8 ++ dword 16 ++
    word 1 ++ word 2 ++ dword sampleRate ++ dword (4*sampleRate) ++ word 4 ++ word 16 ++
    "data".toUTF8 ++ dword pcm.size ++ pcm

end Second.Headless
