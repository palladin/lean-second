import Second.Demo
import Second.Headless
import Second.SDL

open Second

private structure Options where
  part : Option String := none
  ticks : Option Nat := none
  mute : Bool := false
  fullscreen : Bool := false
  list : Bool := false
  check : Bool := false
  picture : Option String := none
  wave : Option String := none

private def usage := "Second Reality • Lean\n\n\
  lake exe second [--part NAME] [--ticks N] [--mute] [--fullscreen]\n\
  lake exe second --list\n\
  lake exe second --check [--part NAME] [--ticks N] [--snapshot FILE.ppm] [--wav FILE.wav]\n\n\
  Space pauses, F toggles fullscreen, Esc exits."

private def parse (opts : Options) : List String → Except String Options
  | [] => .ok opts
  | "--part" :: name :: rest => parse { opts with part := some name } rest
  | "--ticks" :: count :: rest => do
    let some n := count.toNat? | throw "expected a positive tick count"
    if n == 0 then throw "expected a positive tick count"
    parse { opts with ticks := some n } rest
  | "--mute" :: rest => parse { opts with mute := true } rest
  | "--fullscreen" :: rest => parse { opts with fullscreen := true } rest
  | "--list" :: rest => parse { opts with list := true } rest
  | "--check" :: rest => parse { opts with check := true } rest
  | "--snapshot" :: path :: rest => parse { opts with check := true, picture := some path } rest
  | "--wav" :: path :: rest => parse { opts with check := true, wave := some path } rest
  | bad :: _ => .error s!"unknown or incomplete argument '{bad}'\n{usage}"

private def select (timeline : Timeline n σ) : Option String → Except String Chapter
  | none => .ok timeline.all
  | some name => match timeline.find? name with
    | some chapter => .ok chapter
    | none => .error s!"unknown part '{name}', see --list"

def main (args : List String) : IO Unit := do
  if args.contains "--help" then return ← IO.println usage
  let opts ← IO.ofExcept (parse {} args)
  let timeline := demo.timeline
  if opts.list then
    for part in timeline.chapters do
      IO.println s!"{part.name}\t{part.ticks} ticks\tstarts at {part.first}"
    return
  let chapter ← IO.ofExcept (select timeline opts.part)
  let limit := opts.ticks.getD chapter.ticks
  if opts.check then
    let report := Headless.run opts.wave.isSome (timeline.play demo.song chapter limit)
    if let (some path, some frame) := (opts.picture, report.last) then
      IO.FS.writeBinFile path (Headless.ppm frame)
    if let (some path, some pcm) := (opts.wave, report.audio) then
      IO.FS.writeBinFile path (Headless.wav pcm)
    IO.println s!"{chapter.name}  {report.frames} frames  {report.samples} stereo samples  peak {report.peak}"
  else
    SDL.run chapter.first opts.mute opts.fullscreen (timeline.play demo.song chapter limit)
