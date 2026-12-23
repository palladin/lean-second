import Second.Timeline
import Second.Program
import Second.Audio.Score

namespace Second

/-- A soundtrack belongs to the edit whose cuts define its cues. -/
structure Soundtrack (edit : Plan ticks) where
  score : Audio.Score 0 ticks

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

/-- Resume the active scene at its local tick. The score and the final fade
    always use the absolute clock, including during an excerpt. -/
def play (showtime : Show edit) (c : Chapter edit) : Program Unit c.first c.stop :=
  have fits : c.first ≤ n := by have := c.fits; omega
  let video := showtime.timeline.video.seek ⟨c.first, by omega⟩
  let audio := showtime.score.seek c.first ⟨Nat.zero_le _, fits⟩
  frames showtime c.first c.stop (Nat.le_add_right ..) c.fits video audio

-- At the splice both live cursors equal the initial cursors of the
-- remaining chapter. Each earlier tick contributes the same presentation.
private theorem frames_append (s : Show edit) (rest : Chapter edit) (t stop : Nat)
    (before : t ≤ rest.first) (same : rest.stop = stop)
    (video : s.timeline.video.Cursor ⟨t, by have := rest.fits; omega⟩)
    (audio : Audio.Score.Cursor s.score t) :
    (s.frames t rest.first before (by have := rest.fits; omega) video audio).bind
      (fun _ => same ▸ s.play rest) =
      s.frames t stop (by unfold Chapter.stop at same; omega)
        (same ▸ rest.fits) video audio := by
  by_cases more : t < rest.first
  · have playing : t < stop := by unfold Chapter.stop at same; omega
    conv => lhs; arg 1; rw [frames]
    conv => rhs; rw [frames]
    simp only [dite_eq_left more, dite_eq_left playing, Program.bind_assoc]
    congr 1
    funext _
    exact frames_append s rest (t+1) stop more same _ _
  · have atCut : t = rest.first := by omega
    subst t stop
    conv => lhs; arg 1; rw [frames]
    simp only [Nat.lt_irrefl, ↓reduceDIte, Program.pure_bind]
    rw [video.eq_seek, audio.eq_seek]
    rfl
termination_by rest.first - t

/-- Resuming at any video boundary produces exactly the uninterrupted
    program, including every picture and its corresponding audio block. -/
theorem play_split (s : Show edit) (c : Chapter edit) (limit : Nat) :
    (s.play (c.take limit)).bind (fun _ => c.drop_stop limit ▸ s.play (c.drop limit)) =
      s.play c :=
  frames_append s (c.drop limit) c.first c.stop (Nat.le_add_right ..) (c.drop_stop limit) _ _

end Show
end Second
