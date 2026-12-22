import Second.Bytes

namespace Second.Audio

/-- The data ends at the loop end for a looped instrument. A valid loop
    therefore always contains at least one sample. -/
structure Clip (length : Nat) where
  pcm : Bytes length
  repeatFrom : Option (Fin length)
  volume : Fin 65
  c4Rate : { rate : Nat // 0 < rate }
  nonempty : 0 < length

/-- Every instrument can have its own PCM length and loop start. -/
abbrev Sample := Σ length : Nat, Clip length

inductive Key where
  | hold
  | cut
  | play (octave : Nat) (tone : Fin 12)

inductive Effect where
  | none
  | breakRow
  | volumeSlide (amount : Nat)
  | pitchSlide (up : Bool) (amount : Nat)
  | glide (speed : Nat)
  | vibrato (rateDepth : Nat)
  | offset (samples : Nat)
  deriving BEq

structure Cell where
  key : Key := .hold
  sample : Option Sample := none
  volume : Option (Fin 65) := none
  effect : Effect := .none

abbrev Row := Vector Cell 8

structure Song (count : Nat) where
  rows : Vector Row count
  speed : { ticks : Nat // 0 < ticks }
  tempo : { bpm : Nat // 0 < bpm }

namespace Song

private def bounded (limit n : Nat) : Option (Fin limit) :=
  if h : n < limit then some ⟨n, h⟩ else none

private def instrument (file : ByteArray) (offset : Nat) : Decode (Option Sample) := do
  let h ← region file offset 80
  if h.get 0 == 0 then return none
  unless h.get 0 == 1 && h.get 30 == 0 && h.get 31 ≤ 1 do
    throw "expected unpacked mono 8-bit PCM"
  let start := (h.word 14 + (h.get 13).toNat * 65536) * 16
  let size := h.dword 16
  let looping := h.get 31 == 1
  let stop := if looping then h.dword 24 else size
  let rate := h.dword 32
  if stop > size || start + size > file.size then throw "invalid sample extent"
  let mut loopAt : Option (Fin stop) := none
  if looping then
    if ok : h.dword 20 < stop then loopAt := some ⟨h.dword 20, ok⟩
    else throw "empty or reversed sample loop"
  let some level := bounded 65 (h.get 28).toNat | throw "invalid instrument volume"
  if valid : 0 < stop ∧ 0 < rate then
    return some ⟨stop, ⟨← region file start stop, loopAt, level, ⟨rate, valid.2⟩, valid.1⟩⟩
  throw "empty or untuned sample"

private abbrev Reader := StateT Nat (Except String)

/-- The packed Future Crew patterns restart their byte mask on every block. -/
private def read (src : ByteArray) : Reader Nat := do
  let i ← get
  if h : i < src.size then
    set (i+1)
    let n := i/2 + 1
    let mask := ((n ^^^ (n >>> 2)) <<< 3) ||| ((5*i + 2) % 8)
    return (src[i] ^^^ mask.toUInt8).toNat
  throw "truncated music pattern"

/-- Translate just the ST3 commands used in the cut. Reject a change of
    tempo or a jump we cannot play instead of silently shifting the music. -/
private def effect (cmd arg : Nat) : Reader Effect :=
  match cmd, arg with
  | 0, _ | 1, 3 => pure .none
  | 3, 0 => pure .breakRow
  | 4, n => pure (.volumeSlide n)
  | 5, n => pure (.pitchSlide false n)
  | 6, n => pure (.pitchSlide true n)
  | 7, n => pure (.glide n)
  | 8, n => pure (.vibrato n)
  | 15, n => pure (.offset (n * 256))
  | _, _ => throw s!"unsupported tracker command {cmd} with argument {arg}"

private def cell (flag : Nat) (nextByte : Reader Nat)
    (bank : Vector (Option Sample) instruments) : Reader Cell := do
  let mut key := Key.hold
  let mut sample := none
  let mut volume := none
  if flag &&& 32 != 0 then
    let note ← nextByte
    if note == 254 then key := .cut
    else if note != 255 then
      let some tone := bounded 12 (note % 16) | throw "invalid semitone"
      key := .play (note / 16) tone
    let index ← nextByte
    if index != 0 then
      let some id := bounded instruments (index-1) | throw "invalid instrument number"
      let some entry := bank.get id | throw s!"empty instrument {index}"
      sample := some entry
  if flag &&& 64 != 0 then
    let some level := bounded 65 (← nextByte) | throw "invalid note volume"
    volume := some level
  let mut fx := Effect.none
  if flag &&& 128 != 0 then
    let cmd ← nextByte
    let arg ← nextByte
    if flag % 32 < 8 then fx ← effect cmd arg
  return { key, sample, volume, effect := fx }

private def row (src : ByteArray) (bank : Vector (Option Sample) instruments) : Reader Row := do
  let mut out : Row := .replicate _ {}
  for _ in [:src.size] do
    let flag ← read src
    if flag == 0 then return out
    let event ← cell flag (read src) bank
    let channel := flag % 32
    -- The song also contains events on disabled tracker channels.
    out := out.setIfInBounds channel event
  throw "unterminated music row"

private def pattern (file : ByteArray) (offset : Nat) (bank : Vector (Option Sample) instruments) :
    Decode (Array Row) := do
  let size := (← region file offset 2).word 0
  if size < 2 then throw "invalid pattern size"
  let src := (← region file (offset+2) (size-2)).data
  let mut cursor := 0
  let mut rows := #[]
  for _ in [:64] do
    let (events, next) ← (row src bank).run cursor
    rows := rows.push events
    cursor := next
    if events.toArray.any (·.effect == .breakRow) then break
  return rows

private def orders (slots : Bytes 32) (patterns : Nat) : Decode (Array (Fin patterns)) := do
  let mut sequence := #[]
  for index in slots.data do
    if index == 254 then continue
    let some id := bounded patterns index.toNat | throw "invalid music order"
    sequence := sequence.push id
  return sequence

/-- Resolve the first 32 order slots into rows and instrument values.
    No indirect pattern or instrument lookups remain during playback. -/
def decode (file : ByteArray) : Decode (Song 1636) := do
  let h ← region file 0 96
  unless h.dword 44 == 0x4d524353 && h.word 42 == 2 && h.get 49 == 3 && h.get 50 == 130 do
    throw "expected the MUSIC1 S3M header"
  let (slots, instruments, patterns) := (h.word 32, h.word 34, h.word 36)
  unless (slots, instruments, patterns) == (100, 54, 77) do throw "unexpected song layout"
  for i in [:8] do
    unless h.data[64+i]? == some (i/2 + 8*(i%2)).toUInt8 do throw "unexpected channel layout"
  let sequence ← orders (← region file 96 32) patterns
  let pointers ← region file (96 + slots) (2 * (instruments + patterns))
  let samples := (pointers.slice 0 (2 * instruments)).words
  let table := (pointers.slice (2 * instruments) (2 * patterns)).words
  let bank ← samples.mapM fun ptr => instrument file (ptr.toNat * 16)
  let mut rows := #[]
  for id in sequence do
    rows := rows ++ (← pattern file ((table.get id).toNat * 16) bank)
  if ok : rows.size = 1636 then return ⟨⟨rows, ok⟩, ⟨3, by decide⟩, ⟨130, by decide⟩⟩
  throw s!"expected 1636 tracker rows, got {rows.size}"

end Song
end Second.Audio
