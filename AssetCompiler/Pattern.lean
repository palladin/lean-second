import Second.Audio.Song

open Second Second.Audio

namespace AssetCompiler.Tracker

abbrev Bank (n : Nat) := Vector (Option Sample) n

/-- A packet before its note, instrument and effect have been certified. -/
structure Event where
  channel : Nat
  note : Nat := 255
  instrument : Nat := 0
  volume : Option Nat := none
  command : Nat := 0
  argument : Nat := 0

/-- Only the ST3 commands present in the two selected order lists. -/
abbrev Supported (cmd arg : Nat) :=
  cmd = 0 ∨ (cmd = 1 ∧ 0 < arg ∧ arg < 256) ∨ (cmd = 2 ∧ (arg == 25 || arg == 33) = true) ∨
  (cmd = 3 ∧ arg = 0) ∨ (cmd = 10 ∧ arg = 0x7c) ∨ cmd = 11 ∨
  (cmd = 4 ∨ cmd = 5 ∨ cmd = 6 ∨ cmd = 7 ∨ cmd = 15) ∨
  ((cmd = 8 ∨ cmd = 17) ∧ arg < 256) ∨ (cmd = 19 ∧ 0xd0 < arg ∧ arg < 0xe0)

private def effect (cmd arg : Nat) (valid : Supported cmd arg) : Effect :=
  match cmd with
  | 0 => .none
  | 1 => .setSpeed ⟨arg, by unfold Supported at valid; omega⟩
  | 2 => .jump arg
  | 3 => .breakRow
  | 4 => .volumeSlide arg
  | 5 => .pitchSlide false arg
  | 6 => .pitchSlide true arg
  | 7 => .glide arg
  | 8 => .vibrato (UInt8.ofNatLT arg (by unfold Supported at valid; unfold UInt8.size; omega))
  | 10 => .arpeggio arg.toUInt8
  | 11 => .vibratoSlide arg
  | 15 => .offset (arg * 256)
  | 17 => .retrigger arg.toUInt8
  | 19 => .delay (arg % 16)
  | 9 | 12 | 13 | 14 | 16 | 18 | _+20 => by unfold Supported at valid; omega

abbrev Event.Valid (e : Event) (bank : Bank n) :=
  (e.note ≠ 254 → e.note ≠ 255 → e.note % 16 < 12) ∧
  (e.instrument ≠ 0 → e.instrument - 1 < n) ∧
  (e.instrument ≠ 0 → ∀ h : e.instrument - 1 < n, (bank.get ⟨e.instrument-1, h⟩).isSome) ∧
  (e.volume.all (· < 65)) = true ∧
  (e.channel < 8 → Supported e.command e.argument)

def Event.cell (e : Event) (bank : Bank n) (valid : e.Valid bank) (active : e.channel < 8) : Cell :=
  let ⟨pitch, index, present, level, command⟩ := valid
  let key : Key :=
    if cut : e.note = 254 then .cut
    else if hold : e.note = 255 then .hold
    else .play (e.note / 16) ⟨e.note % 16, pitch cut hold⟩
  let sample := if empty : e.instrument = 0 then none else
    let i : Fin n := ⟨e.instrument-1, index empty⟩
    some ((bank.get i).get (present empty i.isLt))
  let volume : Option (Fin 65) := match h : e.volume with
    | none => none
    | some v => some ⟨v, by simpa [h] using level⟩
  ⟨key, sample, volume, effect e.command e.argument (command active)⟩

private inductive Field where
  | flag | note | instrument | volume | command | argument
  deriving BEq

private def afterVolume (flag : Nat) : Field :=
  if flag &&& 128 != 0 then .command else .flag

private def afterInstrument (flag : Nat) : Field :=
  if flag &&& 64 != 0 then .volume else afterVolume flag

structure Pattern where
  lines : Array (Array Event)
  complete : Bool

/-- The mask restarts at each pattern. Consume exactly one byte per step.
    A zero flag ends a row, even when the row has no events. -/
def unpack (src : ByteArray) : Pattern := Id.run do
  let mut lines := #[]
  let mut line := #[]
  let mut field := Field.flag
  let mut flag := 0
  let mut event : Event := { channel := 0 }
  for h : i in [:src.size] do
    let n := i/2 + 1
    let mask := ((n ^^^ (n >>> 2)) <<< 3) ||| ((5*i + 2) % 8)
    let b := (src[i] ^^^ mask.toUInt8).toNat
    match field with
    | .flag =>
      if b == 0 then
        lines := lines.push line
        line := #[]
        continue
      flag := b
      event := { channel := b % 32 }
      field := if b &&& 32 != 0 then .note else afterInstrument b
    | .note =>
      event := { event with note := b }
      field := .instrument
    | .instrument =>
      event := { event with instrument := b }
      field := afterInstrument flag
    | .volume =>
      event := { event with volume := some b }
      field := afterVolume flag
    | .command =>
      event := { event with command := b }
      field := .argument
    | .argument =>
      event := { event with argument := b }
      field := .flag
    if field == .flag then line := line.push event
  return ⟨lines, field == .flag && line.isEmpty⟩

abbrev Pattern.Valid (p : Pattern) (bank : Bank n) :=
  p.complete = true ∧ p.lines.size = 64 ∧
    ∀ i : Fin p.lines.size, ∀ j : Fin p.lines[i].size, p.lines[i][j].Valid bank

private def renderRow (line : Array Event) (bank : Bank n)
    (valid : ∀ i : Fin line.size, line[i].Valid bank) : Row := Id.run do
  let mut out : Row := .replicate _ {}
  for h : i in [:line.size] do
    let e := line[i]
    if active : e.channel < 8 then
      out := out.set e.channel (e.cell bank (valid ⟨i, h.upper⟩) active) active
  return out

def Pattern.rows (p : Pattern) (bank : Bank n) (valid : p.Valid bank) :
    Array Row × Option Nat := Id.run do
  let mut out := #[]
  for h : i in [:p.lines.size] do
    let row := renderRow p.lines[i] bank (valid.2.2 ⟨i, h.upper⟩)
    out := out.push row
    for event in row.toArray do
      match event.effect with
      | .breakRow => return (out, none)
      | .jump target => return (out, some target)
      | _ => pure ()
  return (out, none)

end AssetCompiler.Tracker
