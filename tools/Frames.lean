import Second.Demo

open Second

/-- Optional video sink for compare.py. Stream one indexed frame at a
    time, preserving native dimensions and six-bit DAC components. -/
private def capture (sink : IO.FS.Stream) : Interpreter IO (Progress n) where
  present clock frame block := do
    sink.putStr s!"{frame.width} {frame.height}\n"
    let mut dac := ByteArray.emptyWithCapacity 768
    for c in frame.palette.toArray do
      dac := ((dac.push c.r.val.toUInt8).push c.g.val.toUInt8).push c.b.val.toUInt8
    sink.write dac
    sink.write ⟨frame.pixels.toArray⟩
    return clock.advance block

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let timeline := demo.timeline
  let (selection,parts) ← match args with
    | [] => pure (timeline.all, timeline.chapters)
    | [name] => do
      let some chapter := timeline.find? name | throw (IO.userError s!"Unknown chapter {name}")
      pure (chapter, [chapter])
    | _ => throw (IO.userError "Expected at most one chapter name")
  for part in parts do
    out.putStr s!"{part.name} {part.first} {part.ticks}\n"
  out.putStr "\n"
  discard <| (demo.play selection).run (capture out) (.start selection.first)
