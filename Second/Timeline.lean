import Second.Scene
import Second.Time

namespace Second

/-- Half-open interval on the global video clock. -/
structure Chapter (total : Nat) where
  name : String
  first : Nat
  ticks : Nat
  fits : first + ticks ≤ total

namespace Chapter

def stop (c : Chapter n) := c.first + c.ticks

def global (c : Chapter n) (localTick : Fin c.ticks) : Fin n :=
  ⟨c.first + localTick.val, by have := c.fits; omega⟩

def samples (c : Chapter n) := samplesBetween c.first c.stop

def take (c : Chapter n) (limit : Nat) : Chapter n where
  name := c.name
  first := c.first
  ticks := min limit c.ticks
  fits := Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) c.fits

/-- The remainder begins at the exact endpoint of the prefix. -/
def drop (c : Chapter n) (limit : Nat) : Chapter n where
  name := c.name
  first := (c.take limit).stop
  ticks := c.ticks - limit
  fits := by
    have := c.fits
    simp only [stop, take]
    omega

@[simp] theorem drop_stop (c : Chapter n) (limit : Nat) :
    (c.drop limit).stop = c.stop := by
  simp only [drop, stop, take]
  omega

theorem split_samples (c : Chapter n) (limit : Nat) :
    (c.take limit).samples + (c.drop limit).samples = c.samples := by
  unfold samples
  rw [drop_stop]
  exact samplesBetween_add (Nat.le_add_right _ _)
    (Nat.add_le_add_left (Nat.min_le_right limit c.ticks) c.first)

end Chapter

/-- A partition can only join two pieces at their common endpoint. -/
inductive Partition (total : Nat) : Nat → Nat → Type where
  | single (c : Chapter total) : Partition total c.first c.stop
  | seq (left : Partition total a b) (right : Partition total b c) : Partition total a c

namespace Partition

def chapters : Partition n a b → List (Chapter n)
  | .single c => [c]
  | .seq l r => l.chapters ++ r.chapters

theorem ordered (p : Partition n a b) : a ≤ b := by
  induction p with
  | single c => exact Nat.le_add_right _ _
  | seq _ _ h k => exact Nat.le_trans h k

theorem sampleCount (p : Partition n a b) :
    (p.chapters.map Chapter.samples).sum = samplesBetween a b := by
  induction p with
  | single c => simp [chapters, Chapter.samples]
  | seq l r hl hr =>
    rw [chapters, List.map_append, List.sum_append, hl, hr, samplesBetween_add l.ordered r.ordered]

theorem tickCount (p : Partition n a b) : (p.chapters.map Chapter.ticks).sum = b - a := by
  induction p with
  | single c => simp [chapters, Chapter.stop]
  | seq l r hl hr =>
    rw [chapters, List.map_append, List.sum_append, hl, hr]
    have := l.ordered
    have := r.ordered
    omega

end Partition

/-- Place both the video and its chapter boundaries by the same composition. -/
structure Timeline (ticks : Nat) (σ : Type) where
  private mk ::
  video : Scene ticks σ
  stateAt : Fin (ticks+1) → σ
  private place : {n : Nat} → (start : Nat) → start + ticks ≤ n → Partition n start (start + ticks)

namespace Timeline

def samples (_ : Timeline n σ) := sampleAt n

def part (name : String) (video : Scene n σ) : Timeline n σ where
  video := video
  stateAt t := Id.run do
    let mut state := video.start
    for hi : i in [:t.val] do
      have : i < t.val := hi.upper
      state := (video.step ⟨i, by omega⟩ state).2
    return state
  place start fits := .single ⟨name, start, n, fits⟩

/-- A stateless scene can jump straight to any tick. In particular a
    late seek in the credit roll requires just one window of its strip. -/
def draw (name : String) (video : Scene n Unit) : Timeline n Unit :=
  { part name video with stateAt := fun _ => () }

/-- Only the active scene needs warming up. At a chapter boundary
    neither scene has to render any discarded frames. -/
def seq (a : Timeline n σ) (b : Timeline k τ) : Timeline (n+k) (σ × τ) where
  video := a.video.seq b.video
  stateAt t :=
    if h : t.val < n then (a.stateAt ⟨t.val, by omega⟩, b.video.start)
    else (a.video.start, b.stateAt ⟨t.val - n, by omega⟩)
  place start fits := by
    rw [← Nat.add_assoc] at fits ⊢
    exact .seq (a.place start (by omega)) (b.place (start+n) fits)

def partition (timeline : Timeline n σ) : Partition n 0 n :=
  by simpa using timeline.place (n := n) 0 (by omega)

def chapters (timeline : Timeline n σ) := timeline.partition.chapters

def all (_ : Timeline n σ) : Chapter n := ⟨"all", 0, n, by omega⟩

def find? (timeline : Timeline n σ) (name : String) : Option (Chapter n) :=
  timeline.chapters.find? (·.name == name)

end Timeline
end Second
