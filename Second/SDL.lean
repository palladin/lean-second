import Second.Program

namespace Second.SDL

@[extern "second_open"] private opaque start (rate : UInt32) (mute fullscreen : Bool) : IO Unit
@[extern "second_present"] private opaque present (elapsed : UInt64) (w h : UInt32)
    (rgb pcm : @& ByteArray) : IO Bool
@[extern "second_close"] private opaque close : IO Unit

/-- An interrupted presentation returns no completion state. -/
private def live (mute : Bool) : Interpreter (OptionT IO) (Progress first) where
  present clock frame audio := OptionT.mk do
    let pcm := if mute then ByteArray.empty else pcmBytes audio
    let accepted ← present clock.samples.val.toUInt64 frame.width.toUInt32 frame.height.toUInt32 frame.rgb pcm
    return if accepted then some (clock.advance audio) else none

def run (mute fullscreen : Bool) (program : Program Unit first stop) :
    IO (Option (Progress first stop)) := do
  start sampleRate.toUInt32 mute fullscreen
  try
    let result ← (program.run (live mute) (Progress.start first)).run
    return result.map Prod.snd
  finally close

end Second.SDL
