import Second.Timeline
import Second.Program
import Second.Audio.Score

namespace Second

/-- Video and sound must cover the same interval. -/
structure Show (ticks : Nat) where
  timeline : Timeline ticks
  score : Audio.Score 0 ticks

namespace Show

private def frames (showtime : Show n) (chapter : Chapter n) (i : Nat)
    (bounded : i ≤ chapter.ticks)
    (video : showtime.timeline.video.State ⟨chapter.first+i, by have := chapter.fits; omega⟩)
    (audio : Audio.Score.Cursor showtime.score (chapter.first+i)) :
    Program Unit (chapter.first+i) chapter.stop :=
  if more : i < chapter.ticks then
    let time := chapter.global ⟨i, more⟩
    let (frame, nextVideo) := showtime.timeline.video.step time video
    let (block, nextAudio) := audio.render time.isLt
    (Program.present frame block).bind fun _ =>
      frames showtime chapter (i+1) more nextVideo nextAudio
  else
    have same : chapter.first + i = chapter.stop := by unfold Chapter.stop; omega
    same ▸ Program.pure ()
termination_by chapter.ticks - i

/-- Resume the active scene at its local tick. The score and the final fade
    always use the absolute clock, including during an excerpt. -/
def play (showtime : Show n) (c : Chapter n) : Program Unit c.first c.stop :=
  have fits : c.first ≤ n := by have := c.fits; omega
  let state := showtime.timeline.video.stateAt ⟨c.first, by omega⟩
  frames showtime c 0 (Nat.zero_le _) state (showtime.score.seek c.first ⟨Nat.zero_le _, fits⟩)

end Show
end Second
