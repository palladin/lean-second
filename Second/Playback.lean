import Second.Timeline
import Second.Program
import Second.Soundtrack

namespace Second

structure Show (edit : Plan ticks) where
  timeline : Timeline edit
  music : Soundtrack edit

namespace Show

variable {edit : Plan n}

def score (s : Show edit) := s.music.score

private def frames (showtime : Show edit) (t stop : Nat) (within : t ≤ stop) (fits : stop ≤ n)
    (video : showtime.timeline.video.Cursor ⟨t, by omega⟩)
    (audio : Audio.Score.Cursor showtime.score t) : Program Unit t stop :=
  if more : t < stop then
    let time : Fin n := ⟨t, by omega⟩
    let (frame, nextVideo) := video.render time
    let (block, nextAudio) := audio.render time.isLt
    (Program.present frame block).bind fun _ =>
      frames showtime (t+1) stop more fits nextVideo nextAudio
  else
    have same : t = stop := by omega
    same ▸ Program.pure ()
termination_by stop - t

/-- Seek both cursors to the same absolute tick and stream up to the
    exclusive endpoint. -/
def between (s : Show edit) (first stop : Nat) (ordered : first ≤ stop) (fits : stop ≤ n) :
    Program Unit first stop :=
  let video := s.timeline.video.seek ⟨first, by omega⟩
  let audio := s.score.seek first ⟨Nat.zero_le _, Nat.le_trans ordered fits⟩
  s.frames first stop ordered fits video audio

def play (s : Show edit) (c : Chapter edit a b) : Program Unit a b :=
  s.between a b c.ordered c.fits

@[simp] theorem between_empty (s : Show edit) (t : Nat) (fits : t ≤ n) :
    s.between t t (Nat.le_refl t) fits = Program.pure () := by
  rw [between, frames]
  simp

/-- Playback emits exactly the picture and stereo block at the current
    absolute tick. The remainder agrees with seeking to the next tick. -/
theorem between_step (s : Show edit) {t stop : Nat} (more : t < stop) (fits : stop ≤ n) :
    s.between t stop (Nat.le_of_lt more) fits =
      Program.emit (s.timeline.video.timedAt ⟨t, by omega⟩)
        (s.score.blockAt t ⟨Nat.zero_le _, by omega⟩)
        (fun _ => s.between (t+1) stop more fits) := by
  rw [between, frames, dite_eq_left more]
  simp only [Scene.Cursor.render_eq_seek, Audio.Score.Cursor.render_blockAt]
  rfl

theorem between_append (s : Show edit) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) (fits : c ≤ n) :
    (s.between a b ab (Nat.le_trans bc fits)).bind (fun _ => s.between b c bc fits) =
      s.between a c (Nat.le_trans ab bc) fits := by
  by_cases more : a < b
  · rw [s.between_step more, s.between_step (Nat.lt_of_lt_of_le more bc), Program.bind]
    congr 1
    funext _
    exact s.between_append more bc fits
  · have eq : a = b := by omega
    subst b
    rw [between_empty, Program.pure_bind]
termination_by b - a

/-- Resuming at any video boundary produces exactly the uninterrupted
    program, including every picture and its corresponding audio block. -/
theorem play_split (s : Show edit) (c : Chapter edit a b) (limit : Nat) :
    (s.play (c.take limit)).bind (fun _ => s.play (c.drop limit)) = s.play c :=
  s.between_append (c.take limit).ordered (c.drop limit).ordered c.fits

/-- Start each chapter with its own seek, composing at shared boundaries. -/
def perform (s : Show edit) : Partition edit a b → Program Unit a b
  | .single c => s.play c
  | .seq l r => (s.perform l).bind fun _ => s.perform r

theorem perform_between (s : Show edit) (p : Partition edit a b) :
    s.perform p = s.between a b p.ordered p.fits := by
  induction p with
  | single c => rfl
  | seq l r hl hr =>
    simp only [perform, hl, hr]
    exact s.between_append l.ordered r.ordered r.fits

theorem perform_all (s : Show edit) :
    s.perform s.timeline.partition = s.play s.timeline.all :=
  s.perform_between s.timeline.partition

end Show
end Second
