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

/-- Record stores in the requested bands before applying any deadline.
    Each record has a little-endian store position, address and color. -/
private def record (n : Nat) (_ : n ≤ 65536 := by decide) (bands : Fin 5 := 1) :
    Scanout.Writer n ByteArray where
  put k i color bytes :=
    let word (buf : ByteArray) (v : Nat) := (buf.push v.toUInt8).push (v / 256).toUInt8
    if i.val < 320*50*bands.val then (word (word bytes k.val) i.val).push color else bytes

private def send (out : IO.FS.Stream) (bytes : ByteArray) : IO Unit := do
  out.putStr s!"{bytes.size}\n"
  out.write bytes

private def particleStores (out : IO.FS.Stream) : IO Unit := do
  let rec loop (i : Nat) (cloud : Balls.Cloud i) (remaining : Nat)
      (fits : i + remaining ≤ 2450) : IO Unit := do
    match h : remaining with
    | 0 => pure ()
    | n+1 =>
      let (next,bytes) := (Balls.paint (record Balls.stores) ⟨i,by omega⟩ cloud).run .empty
      send out bytes
      loop (i+1) next n (by omega)
  loop 0 (.replicate _ {}) 2442 (by decide)

private def tunnelStores (out : IO.FS.Stream) : IO Unit := do
  let mut history := Tunnel.initial
  for h : i in [:1061] do
    let (next,bytes) := (Tunnel.paint (record Tunnel.stores) Embedded.tunnel ⟨i,h.upper⟩ history).run .empty
    send out bytes
    history := next

private def lensStores (out : IO.FS.Stream) : IO Unit := do
  let portrait := Embedded.portrait
  let source := Lens.segment portrait
  out.write ⟨portrait.page.toArray⟩
  for i in List.finRange 715 do
    send out ((Lens.paint portrait source i (record Lens.stores)).run .empty).2

private def scrollStores (out : IO.FS.Stream) (l : Scroll.Layout) (art : Scroll.Art l)
    (fits : l.start + l.draws ≤ l.ticks := by decide) : IO Unit := do
  let writer := record l.stores (by unfold Scroll.Layout.stores; split <;> decide) 2
  out.write ⟨art.back.toArray⟩
  for i in List.finRange l.draws do
    let tick : Fin l.ticks := ⟨l.start+i.val,by omega⟩
    send out ((Scroll.paint art tick writer).run .empty).2

/-- A span merge is ordered by address and changes each byte at most
    once. Adjacent completed pages give the full sequence of changes. -/
private def glassStores (out : IO.FS.Stream) : IO Unit := do
  let start := Glenz.initial Embedded.platform
  out.write ⟨start.vram.toArray⟩
  let mut state := start
  for tick in List.finRange Glenz.drawTicks do
    state := Glenz.update start.vram Embedded.platform.colors tick state
    out.write ⟨state.vram.toArray⟩

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  if args == ["--stores", "minvball"] then return ← particleStores out
  if args == ["--stores", "tunneli"] then return ← tunnelStores out
  if args == ["--stores", "glenz"] then return ← glassStores out
  if args == ["--stores", "mntscrl"] then return ← scrollStores out Scroll.hills Embedded.forest
  if args == ["--stores", "rayscrl"] then return ← scrollStores out Scroll.lake Embedded.water
  if args == ["--stores", "lnszoom"] then return ← lensStores out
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
