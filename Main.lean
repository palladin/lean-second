import Second.Demo
import Second.Headless
import Second.SDL

open Second

private structure Options where
  part : Option String := none
  ticks : Option Nat := none
  short : Bool := false
  mute : Bool := false
  fullscreen : Bool := false
  list : Bool := false
  check : Bool := false
  picture : Option String := none
  wave : Option String := none

private def usage := "Second Reality • Lean\n\n\
  lake exe second [--short] [--part NAME] [--ticks N] [--mute] [--fullscreen]\n\
  lake exe second [--short] --list\n\
  lake exe second [--short] --check [--part NAME] [--ticks N] [--snapshot FILE.ppm] [--wav FILE.wav]\n\n\
  --short selects the original five-scene cut.\n\
  --part ddstars plays the separate hidden starfield for 8,000 ticks.\n\
  Space pauses, F toggles fullscreen, Esc exits."

private def parse (opts : Options) : List String → Except String Options
  | [] => .ok opts
  | "--part" :: name :: rest => parse { opts with part := some name } rest
  | "--ticks" :: count :: rest => do
    let some n := count.toNat? | throw "expected a positive tick count"
    if n == 0 then throw "expected a positive tick count"
    parse { opts with ticks := some n } rest
  | "--short" :: rest => parse { opts with short := true } rest
  | "--mute" :: rest => parse { opts with mute := true } rest
  | "--fullscreen" :: rest => parse { opts with fullscreen := true } rest
  | "--list" :: rest => parse { opts with list := true } rest
  | "--check" :: rest => parse { opts with check := true } rest
  | "--snapshot" :: path :: rest => parse { opts with check := true, picture := some path } rest
  | "--wav" :: path :: rest => parse { opts with check := true, wave := some path } rest
  | bad :: _ => .error s!"unknown or incomplete argument '{bad}'\n{usage}"

variable {edit : Plan n}

private def select (timeline : Timeline edit) : Option String → Except String (Chapter.Entry edit)
  | none => .ok timeline.all.pack
  | some name => match timeline.find? name with
    | some chapter => .ok chapter
    | none => .error s!"unknown part '{name}', see --list"

private def run (demo : Show edit) (opts : Options) : IO Unit := do
  let timeline := demo.timeline
  if opts.list then
    for ⟨_,_,part⟩ in timeline.chapters do
      IO.println s!"{part.name}\t{part.ticks} ticks\tstarts at {part.first}"
    return
  let ⟨_,_,part⟩ ← IO.ofExcept (select timeline opts.part)
  let chapter := part.take (opts.ticks.getD part.ticks)
  let program := demo.play chapter
  if opts.check then
    let report := Headless.run opts.wave.isSome program
    if let (some path, some frame) := (opts.picture, report.last?) then
      IO.FS.writeBinFile path (Headless.ppm frame)
    if h : opts.wave.isSome then
      IO.FS.writeBinFile (opts.wave.get h) (Headless.wav (report.pcm h))
    IO.println s!"{chapter.name}  {report.frames} frames  {report.samples} stereo samples  peak {report.peak}"
  else
    discard <| SDL.run opts.mute opts.fullscreen program

private def launch (args : List String) : IO Unit := do
  if args.contains "--help" then return ← IO.println usage
  let opts ← IO.ofExcept (parse {} args)
  if opts.short then run shortDemo opts
  else if opts.part == some "ddstars" then run hidden opts
  else run demo opts

def main (args : List String) : IO UInt32 := do
  try
    launch args
    return 0
  catch err =>
    IO.eprintln err
    return 1
