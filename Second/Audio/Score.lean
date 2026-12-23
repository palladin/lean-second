import Second.Audio.Player

namespace Second.Audio

/-- A score occupies [first, stop) on the video clock. Different cues can
    have different instruments, row counts, speeds and tracker clocks. -/
structure Score (first stop : Nat) where
  private mk ::
  ordered : first ≤ stop
  private start : Nat → Player
  private step : (t : Nat) → first ≤ t → t < stop → Player → Block t × Player
  private step_seek : ∀ t lo hi, (step t lo hi (start t)).2 = start (t+1)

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
  step_seek t lo hi := by
    have sum := samplesBetween_add (a := ⟨first⟩) (b := ⟨t⟩) (c := ⟨t+1⟩) lo (Nat.le_succ t)
    rw [Player.render_seek, Instant.add_assoc, ← sum]
    rfl

def rest (first stop : Nat) (ordered : first ≤ stop := by decide) : Score first stop where
  ordered := ordered
  start _ := {}
  step _ _ _ p := (⟨.replicate _ ⟨0,0⟩⟩, p)
  step_seek _ _ _ := rfl

/-- End the sound partway through the final refresh. The block keeps
    its full duration so a following cue still starts on the same pair. -/
def finish (score : Score a (last+1)) (played : Fin ((samplesIn ⟨last⟩).val+1)) :
    Score a (last+1) :=
  { score with
    step := fun t lo hi p =>
      let (block,next) := score.step t lo hi p
      if t == last then
        let tail := block.values.mapIdx fun i s => if i < played.val then s else ⟨0,0⟩
        (⟨tail⟩, next)
      else (block,next)
    step_seek := by
      intro t lo hi
      dsimp only
      split <;> exact score.step_seek t lo hi }

/-- An absolute stop must lie inside the last block. Checking both
    bounds avoids clamping an early timestamp to zero played pairs. -/
def finishAt (score : Score a (last+1)) (stop : Instant .output)
    (inside : (sampleAt ⟨last⟩).val ≤ stop.val ∧ stop.val ≤ (sampleAt ⟨last+1⟩).val :=
      by decide +kernel) : Score a (last+1) :=
  score.finish ⟨(stop.since (sampleAt ⟨last⟩)).val, by
    simp only [samplesIn, samplesBetween, Instant.next, Instant.since]
    omega⟩

/-- Hand off the cursor with the last block of the outgoing cue. At the
    cut the incoming cue is already at its own starting sample. -/
def seq (x : Score a b) (y : Score b c) : Score a c where
  ordered := Nat.le_trans x.ordered y.ordered
  start t := if t < b then x.start t else y.start t
  step t lo hi p :=
    if h : t < b then
      let (block,next) := x.step t lo h p
      (block, if t+1 = b then y.start b else next)
    else y.step t (by omega) hi p
  step_seek t lo hi := by
    by_cases h : t < b
    · by_cases cut : t+1 = b
      · simp [h, cut]
      · simp [h, cut, show t+1 < b by omega, x.step_seek]
    · simp [h, show ¬ t+1 < b by omega, y.step_seek]

structure Cursor (score : Score a b) (tick : Nat) where
  private mk ::
  private player : Player
  within : a ≤ tick ∧ tick ≤ b
  private synced : player = score.start tick

def seek (score : Score a b) (t : Nat) (h : a ≤ t ∧ t ≤ b) : Cursor score t :=
  ⟨score.start t, h, rfl⟩

def Cursor.render {score : Score a b} (cursor : Cursor score t) (more : t < b) :
    Block t × Cursor score (t+1) :=
  let step := score.step t cursor.within.1 more cursor.player
  (step.1, ⟨step.2, ⟨Nat.le_succ_of_le cursor.within.1, more⟩, by
    unfold step
    rw [cursor.synced, score.step_seek]⟩)

/-- Every streamed cursor is exactly the cursor obtained by a direct seek,
    including at a cut or the end of the score. -/
theorem Cursor.eq_seek {score : Score a b} (cursor : Cursor score t) :
    cursor = score.seek t cursor.within := by
  obtain ⟨player, _, synced⟩ := cursor
  subst player
  rfl

/-- The next stereo block and the following cursor agree after any prefix. -/
theorem Cursor.render_eq_seek {score : Score a b} (cursor : Cursor score t) (more : t < b) :
    cursor.render more = (score.seek t cursor.within).render more :=
  congrArg (fun c => c.render more) cursor.eq_seek

end Score
end Second.Audio
