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

abbrev Speed := { ticks : Nat // 0 < ticks }

inductive Effect where
  | none
  | breakRow
  | jump (order : Nat)
  | setSpeed (ticks : Speed)
  | retrigger (parameter : UInt8)
  | arpeggio (chord : UInt8)
  | vibratoSlide (amount : Nat)
  | delay (ticks : Nat)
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

/-- Each tracker tick points at a real row and a sub-tick in that row. -/
structure Beat (count : Nat) where
  row : Fin count
  speed : Speed
  phase : Fin speed.val

def schedule (rows : Vector Row count) (initial : Speed) : Array (Beat count) := Id.run do
  let mut beats := #[]
  let mut speed := initial
  for h : i in [:count] do
    for cell in rows[i].toArray do
      if let .setSpeed ticks := cell.effect then speed := ticks
    for hj : j in [:speed.val] do
      have valid : j < speed.val := hj.upper
      beats := beats.push ⟨⟨i, h.upper⟩, speed, ⟨j, valid⟩⟩
  return beats

/-- The stereo driver counts bytes from a common origin, including
    the initial 200-byte countdown before the first tracker tick. -/
structure DMA where
  bytes : Nat := 200

inductive Timing where
  | continuous
  | dma (start : DMA)

structure Song (count : Nat) where
  private mk ::
  rows : Vector Row count
  speed : Speed
  tempo : { bpm : Nat // 0 < bpm }
  ticks : Nat
  beats : Vector (Beat count) ticks
  timing : Timing

def Song.ofRows (rows : Vector Row count) (speed : Speed) (tempo : { bpm : Nat // 0 < bpm })
    (ticks : Nat) (valid : (schedule rows speed).size = ticks) : Song count :=
  ⟨rows, speed, tempo, ticks, ⟨schedule rows speed, valid⟩, .continuous⟩

def Song.onDMA (s : Song n) (start : DMA) : Song n := { s with timing := .dma start }

def DMA.byteAt (start : DMA) (song : Song n) (tick : Nat) : Nat :=
  start.bytes + tick * (100000 / song.tempo.val)

/-- Change tempo without resetting the partially filled DMA cell. -/
def DMA.after (start : DMA) (song : Song n) (ticks : Fin (song.ticks + 1)) : DMA :=
  ⟨start.byteAt song ticks.val⟩

end Second.Audio
