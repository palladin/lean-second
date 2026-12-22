import Second.Scene
import Second.Audio.Player

namespace Second

/-- A single effect hands off a complete slice of the show. The interpreter
    owns pacing, input and presentation, and can request an early stop. -/
class MonadDemo (m : Type → Type) extends Monad m where
  present : (tick : Nat) → Frame → Block tick → m Bool

structure Chapter where
  name : String
  first : Nat
  ticks : Nat

structure Timeline (ticks : Nat) (σ : Type) where
  video : Scene ticks σ
  chapters : List Chapter

namespace Timeline

def samples (_ : Timeline n σ) := sampleAt n

def part (name : String) (video : Scene n σ) : Timeline n σ :=
  ⟨video, [⟨name, 0, n⟩]⟩

def seq (a : Timeline n σ) (b : Timeline k τ) : Timeline (n+k) (σ × τ) :=
  ⟨a.video.seq b.video, a.chapters ++ b.chapters.map fun c => { c with first := n + c.first }⟩

def select (showtime : Timeline n σ) (name : Option String) : Decode Chapter :=
  match name with
  | none => .ok ⟨"all", 0, n⟩
  | some key => match showtime.chapters.find? (·.name == key) with
    | some chapter => .ok chapter
    | none => .error s!"unknown part '{key}', see --list"

/-- The visual state starts fresh at chapter boundaries. The song uses
    absolute time, so a chapter sounds the same when played on its own. -/
def play [MonadDemo m] (timeline : Timeline n σ) (song : Audio.Song rowCount)
    (chapter : Chapter) (limit : Nat := chapter.ticks) : m Unit := do
  let mut video := timeline.video.start
  let mut player := Audio.Player.seek song (sampleAt chapter.first)
  let stop := min n (chapter.first + min limit chapter.ticks)
  for h : tick in [chapter.first:stop] do
    let time : Fin n := ⟨tick, Nat.lt_of_lt_of_le h.upper (Nat.min_le_left _ _)⟩
    let (frame, nextVideo) := timeline.video.step time video
    let gain : Audio.Fade := .ofScaled (min 128 (n - 1 - tick) : Nat)
    let (audio, nextPlayer) := player.render song tick gain
    unless ← MonadDemo.present tick frame audio do break
    video := nextVideo
    player := nextPlayer

end Timeline
end Second
