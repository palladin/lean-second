import Second.Program

namespace Second.SDL

@[extern "second_open"] private opaque start (rate reservePairs : UInt32) (mute fullscreen : Bool) : IO Unit
@[extern "second_present"] private opaque present (first stop : UInt64) (w h : UInt32)
    (rgb pcm : @& ByteArray) : IO Bool
@[extern "second_finish"] private opaque finish (elapsed : UInt64) : IO Unit
@[extern "second_close"] private opaque close : IO Unit

/-- An interrupted presentation returns no completion state. -/
private def live (mute : Bool) : Interpreter (OptionT IO) (Progress first) where
  present clock picture audio := OptionT.mk do
    let frame := picture.image
    let next := clock.advance audio
    let pcm := if mute then ByteArray.empty else pcmBytes audio
    let accepted ← present clock.samples.val.toUInt64 next.samples.val.toUInt64
      frame.width.toUInt32 frame.height.toUInt32 frame.rgb.data pcm
    return if accepted then some next else none

def run (mute fullscreen : Bool) (program : Program Unit first stop) :
    IO (Option (Progress first stop)) := do
  -- Keep three refreshes in reserve. A single block alternates between
  -- 684 and 685 pairs, so multiplying its length can delay startup a tick.
  let reserve := samplesBetween 0 3
  start sampleRate.toUInt32 reserve.val.toUInt32 mute fullscreen
  try
    let some (_, progress) ← (program.run (live mute) (Progress.start first)).run
      | return none
    -- Only a completed interval may play out the remaining samples.
    finish progress.samples.val.toUInt64
    return some progress
  finally close

end Second.SDL
