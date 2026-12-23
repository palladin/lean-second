import Second.Scene

namespace Second

/-- Strings are confined to the command line and diagnostic output. -/
inductive Part where
  | alku | u2a | pam | beglogo | glenz | tunneli | techno | panicend | mntscrl
  | lnszoom | plzpart | minvball | rayscrl | sinfld | jplogo | u2e | endlogo
  | cred | endscrl | ddstars
  deriving DecidableEq, BEq

def Part.name : Part → String
  | .alku => "alku"
  | .u2a => "u2a"
  | .pam => "pam"
  | .beglogo => "beglogo"
  | .glenz => "glenz"
  | .tunneli => "tunneli"
  | .techno => "techno"
  | .panicend => "panicend"
  | .mntscrl => "mntscrl"
  | .lnszoom => "lnszoom"
  | .plzpart => "plzpart"
  | .minvball => "minvball"
  | .rayscrl => "rayscrl"
  | .sinfld => "sinfld"
  | .jplogo => "jplogo"
  | .u2e => "u2e"
  | .endlogo => "endlogo"
  | .cred => "cred"
  | .endscrl => "endscrl"
  | .ddstars => "ddstars"

/-- Two edits of equal length can have different music and cue points. -/
inductive Plan : Nat → Type where
  | part (id : Part) (ticks : Nat) : Plan ticks
  | seq (a : Plan n) (b : Plan m) : Plan (n+m)

def Plan.ids : Plan n → List Part
  | .part id _ => [id]
  | .seq a b => a.ids ++ b.ids

inductive Selection where
  | all
  | part (id : Part)
  | excerpt

variable {edit : Plan n}

/-- A half-open interval belongs to one particular edit. Only the
    partition can assign a chapter identifier to an interval. -/
structure Chapter (edit : Plan total) where
  private mk ::
  selection : Selection
  first : Nat
  ticks : Nat
  fits : first + ticks ≤ total

namespace Chapter

def name (c : Chapter edit) : String :=
  match c.selection with
  | .all => "all"
  | .part id => id.name
  | .excerpt => "excerpt"

def excerpt (first ticks : Nat) (fits : first + ticks ≤ n := by decide) : Chapter edit :=
  ⟨.excerpt,first,ticks,fits⟩

def stop (c : Chapter edit) := c.first + c.ticks

def global (c : Chapter edit) (localTick : Fin c.ticks) : Fin n :=
  ⟨c.first + localTick.val, by have := c.fits; omega⟩

def samples (c : Chapter edit) := samplesBetween ⟨c.first⟩ ⟨c.stop⟩

def take (c : Chapter edit) (limit : Nat) : Chapter edit where
  selection := c.selection
  first := c.first
  ticks := min limit c.ticks
  fits := Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) c.fits

/-- The remainder begins at the exact endpoint of the prefix. -/
def drop (c : Chapter edit) (limit : Nat) : Chapter edit where
  selection := c.selection
  first := (c.take limit).stop
  ticks := c.ticks - limit
  fits := by
    have := c.fits
    simp only [stop, take]
    omega

@[simp] theorem drop_stop (c : Chapter edit) (limit : Nat) :
    (c.drop limit).stop = c.stop := by
  simp only [drop, stop, take]
  omega

theorem split_samples (c : Chapter edit) (limit : Nat) :
    (c.take limit).samples + (c.drop limit).samples = c.samples := by
  unfold samples
  rw [drop_stop]
  exact samplesBetween_add (a := ⟨c.first⟩) (b := ⟨(c.take limit).stop⟩) (c := ⟨c.stop⟩)
    (Nat.le_add_right _ _)
    (Nat.add_le_add_left (Nat.min_le_right limit c.ticks) c.first)

end Chapter

/-- A partition can only join two pieces at their common endpoint. -/
inductive Partition (edit : Plan total) : Nat → Nat → Type where
  | single (c : Chapter edit) : Partition edit c.first c.stop
  | seq (left : Partition edit a b) (right : Partition edit b c) : Partition edit a c

namespace Partition

def chapters : Partition edit a b → List (Chapter edit)
  | .single c => [c]
  | .seq l r => l.chapters ++ r.chapters

theorem ordered (p : Partition edit a b) : a ≤ b := by
  induction p with
  | single c => exact Nat.le_add_right _ _
  | seq _ _ h k => exact Nat.le_trans h k

theorem sampleCount (p : Partition edit a b) :
    (p.chapters.map (fun chapter => chapter.samples.val)).sum = (samplesBetween ⟨a⟩ ⟨b⟩).val := by
  induction p with
  | single c => simp [chapters, Chapter.samples]
  | @seq a b c l r hl hr =>
    rw [chapters, List.map_append, List.sum_append, hl, hr, ← Duration.val_add]
    rw [samplesBetween_add (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) l.ordered r.ordered]

theorem tickCount (p : Partition edit a b) : (p.chapters.map Chapter.ticks).sum = b - a := by
  induction p with
  | single c => simp [chapters, Chapter.stop]
  | seq l r hl hr =>
    rw [chapters, List.map_append, List.sum_append, hl, hr]
    have := l.ordered
    have := r.ordered
    omega

end Partition

namespace Plan

private def place (outer : Plan total) : {n : Nat} → (p : Plan n) → (start : Nat) → start + n ≤ total →
    Partition outer start (start + n)
  | _, .part id n, start, fits => .single ⟨.part id,start,n,fits⟩
  | _, .seq a b, start, fits => by
    rw [← Nat.add_assoc] at fits ⊢
    exact .seq (place outer a start (by omega)) (place outer b _ fits)

def partition (p : Plan n) : Partition p 0 n :=
  by simpa using p.place p 0 (by omega)

def chapters (p : Plan n) := p.partition.chapters

private def lookup (p : Plan n) (id : Part) : Option (Chapter p) :=
  p.chapters.find? fun c => match c.selection with
    | .part key => key == id
    | _ => false

/-- A cue must name an existing chapter and select a tick inside it. -/
def cue (p : Plan n) (id : Part) (offset : Nat := 0)
    (exists_ : (p.lookup id).isSome := by decide +kernel)
    (fits : offset < ((p.lookup id).get exists_).ticks := by decide +kernel) : Fin n :=
  ((p.lookup id).get exists_).global ⟨offset,fits⟩

end Plan

structure Timeline (edit : Plan n) where
  private mk ::
  video : Scene n
  unique : edit.ids.Nodup

namespace Timeline

def samples (_ : Timeline edit) := samplesBetween 0 ⟨n⟩

def part (id : Part) (video : Scene n) : Timeline (.part id n) :=
  ⟨video,by simp [Plan.ids]⟩

def seq {next : Plan m} (a : Timeline edit) (b : Timeline next)
    (unique : (edit.ids ++ next.ids).Nodup := by decide +kernel) : Timeline (.seq edit next) :=
  ⟨a.video.seq b.video,unique⟩

def partition (_ : Timeline edit) := edit.partition
def chapters (_ : Timeline edit) := edit.chapters
def all (_ : Timeline edit) : Chapter edit := ⟨.all,0,n,by omega⟩

def find? (timeline : Timeline edit) (name : String) : Option (Chapter edit) :=
  timeline.chapters.find? (·.name == name)

end Timeline
end Second
