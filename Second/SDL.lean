import Second.Playback

namespace Second.SDL

@[extern "second_open"] private opaque start (rate : UInt32) (mute fullscreen : Bool) : IO Unit
@[extern "second_present"] private opaque present (elapsed : UInt64) (w h : UInt32)
    (rgb pcm : @& ByteArray) : IO Bool
@[extern "second_close"] private opaque close : IO Unit

structure Device where
  startSample : Nat
  muted : Bool

abbrev Live := ReaderT Device IO

instance : MonadDemo Live where
  present tick frame audio := do
    let dev ← read
    let elapsed := sampleAt tick - dev.startSample
    let pcm := if dev.muted then ByteArray.empty else pcmBytes audio
    present elapsed.toUInt64 frame.width.toUInt32 frame.height.toUInt32 frame.rgb pcm

def run (first : Nat) (mute fullscreen : Bool) (program : Live Unit) : IO Unit := do
  start sampleRate.toUInt32 mute fullscreen
  try program.run ⟨sampleAt first, mute⟩
  finally close

end Second.SDL
