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

end Second.Audio
