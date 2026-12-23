import Second.Audio.Player

namespace Second.Audio

/-- A score occupies [first, stop) on the video clock. Different cues can
    have different instruments, row counts, speeds and tracker clocks. -/
structure Score (first stop : Nat) where
  private mk ::
  ordered : first ≤ stop
  private start : Nat → Player
  private step : (t : Nat) → first ≤ t → t < stop → Player → Block t × Player

namespace Score

/-- The offset is the module position on the output clock.
    Subtract absolute clock endpoints so a cue keeps the global rounding phase. -/
def cue (first stop : Nat) (song : Song rows) (offset : Instant .output := 0)
    (gain : Fin stop → Fade := fun _ => .ofScaled 128)
    (ordered : first ≤ stop := by decide)
    (_covers : (offset + samplesBetween ⟨first⟩ ⟨stop⟩).val ≤ song.endTime.val := by decide +kernel) :
    Score first stop where
  ordered := ordered
  start t := Player.seek song (offset + samplesBetween ⟨first⟩ ⟨t⟩)
  step t _ hi p := p.render song ⟨t⟩ (gain ⟨t,hi⟩)

def rest (first stop : Nat) (ordered : first ≤ stop := by decide) : Score first stop where
  ordered := ordered
  start _ := {}
  step _ _ _ p := (⟨.replicate _ ⟨0,0⟩⟩, p)

/-- End the sound partway through the final refresh. The block keeps
    its full duration so a following cue still starts on the same pair. -/
def finish (score : Score a (last+1)) (played : Fin ((samplesIn ⟨last⟩).val+1)) :
    Score a (last+1) :=
  { score with step := fun t lo hi p =>
      let (block,next) := score.step t lo hi p
      if t == last then
        let tail := block.values.mapIdx fun i s => if i < played.val then s else ⟨0,0⟩
        (⟨tail⟩, next)
      else (block,next) }

/-- An absolute stop must lie inside the last block. Checking both
    bounds avoids clamping an early timestamp to zero played pairs. -/
def finishAt (score : Score a (last+1)) (stop : Instant .output)
    (inside : (sampleAt ⟨last⟩).val ≤ stop.val ∧ stop.val ≤ (sampleAt ⟨last+1⟩).val :=
      by decide +kernel) : Score a (last+1) :=
  score.finish ⟨(stop.since (sampleAt ⟨last⟩)).val, by
    simp only [samplesIn, samplesBetween, Instant.next, Instant.since]
    omega⟩

/-- A cut can only occur at a shared endpoint. Enter the new module using
    the same initialization as a direct seek to the cut. -/
def seq (x : Score a b) (y : Score b c) : Score a c where
  ordered := Nat.le_trans x.ordered y.ordered
  start t := if t < b then x.start t else y.start t
  step t lo hi p :=
    if h : t < b then x.step t lo h p
    else y.step t (by omega) hi (if t == b then y.start b else p)

structure Cursor (score : Score a b) (tick : Nat) where
  private mk ::
  private player : Player
  within : a ≤ tick ∧ tick ≤ b

def seek (score : Score a b) (t : Nat) (h : a ≤ t ∧ t ≤ b) : Cursor score t :=
  ⟨score.start t, h⟩

def Cursor.render {score : Score a b} (cursor : Cursor score t) (more : t < b) :
    Block t × Cursor score (t+1) :=
  let (block, next) := score.step t cursor.within.1 more cursor.player
  (block, ⟨next, Nat.le_succ_of_le cursor.within.1, more⟩)

end Score
end Second.Audio
