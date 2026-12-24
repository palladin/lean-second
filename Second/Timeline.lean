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

/-- A chapter is the half-open interval [first, stop) of one edit.
    Only the partition assigns chapter names. -/
structure Chapter (edit : Plan total) (first stop : Nat) where
  private mk ::
  selection : Selection
  ordered : first ≤ stop
  fits : stop ≤ total

namespace Chapter

/-- Lists and name lookup can contain chapters with different endpoints.
    Unpacking an entry recovers both indices for playback. -/
structure Entry (edit : Plan total) where
  first : Nat
  stop : Nat
  chapter : Chapter edit first stop

def pack (c : Chapter edit a b) : Entry edit := ⟨a,b,c⟩

def first (_ : Chapter edit a b) := a
def stop (_ : Chapter edit a b) := b
def ticks (_ : Chapter edit a b) := b - a

def name (c : Chapter edit a b) : String :=
  match c.selection with
  | .all => "all"
  | .part id => id.name
  | .excerpt => "excerpt"

def excerpt (first ticks : Nat) (fits : first + ticks ≤ n := by decide) :
    Chapter edit first (first + ticks) :=
  ⟨.excerpt, Nat.le_add_right .., fits⟩

def global (c : Chapter edit a b) (localTick : Fin c.ticks) : Fin n :=
  ⟨a + localTick.val, by
    have : localTick.val < b - a := localTick.isLt
    have := c.fits
    omega⟩

def samples (_ : Chapter edit a b) := samplesBetween ⟨a⟩ ⟨b⟩

/-- Both sides of a split share this endpoint, including a cut past the end. -/
def cut (_ : Chapter edit a b) (limit : Nat) := min (a + limit) b

def take (c : Chapter edit a b) (limit : Nat) : Chapter edit a (c.cut limit) :=
  ⟨c.selection, Nat.le_min.mpr ⟨Nat.le_add_right .., c.ordered⟩,
    Nat.le_trans (Nat.min_le_right ..) c.fits⟩

def drop (c : Chapter edit a b) (limit : Nat) : Chapter edit (c.cut limit) b :=
  ⟨c.selection, Nat.min_le_right .., c.fits⟩

@[simp] theorem take_ticks (c : Chapter edit a b) (limit : Nat) :
    (c.take limit).ticks = min limit c.ticks := by
  unfold ticks cut
  omega

@[simp] theorem drop_ticks (c : Chapter edit a b) (limit : Nat) :
    (c.drop limit).ticks = c.ticks - limit := by
  unfold ticks cut
  omega

theorem split_samples (c : Chapter edit a b) (limit : Nat) :
    (c.take limit).samples + (c.drop limit).samples = c.samples :=
  samplesBetween_add (a := ⟨a⟩) (b := ⟨c.cut limit⟩) (c := ⟨b⟩)
    (c.take limit).ordered (c.drop limit).ordered

end Chapter

/-- A partition can only join two pieces at their common endpoint. -/
inductive Partition (edit : Plan total) : Nat → Nat → Type where
  | single (c : Chapter edit a b) : Partition edit a b
  | seq (left : Partition edit a b) (right : Partition edit b c) : Partition edit a c

namespace Partition

def chapters : Partition edit a b → List (Chapter.Entry edit)
  | .single c => [c.pack]
  | .seq l r => l.chapters ++ r.chapters

theorem ordered (p : Partition edit a b) : a ≤ b := by
  induction p with
  | single c => exact c.ordered
  | seq _ _ h k => exact Nat.le_trans h k

theorem fits (p : Partition edit a b) : b ≤ n := by
  induction p with
  | single c => exact c.fits
  | seq _ _ _ h => exact h

theorem sampleCount (p : Partition edit a b) :
    (p.chapters.map (·.chapter.samples.val)).sum = (samplesBetween ⟨a⟩ ⟨b⟩).val := by
  induction p with
  | single c => simp [chapters, Chapter.pack, Chapter.samples]
  | @seq a b c l r hl hr =>
    rw [chapters, List.map_append, List.sum_append, hl, hr, ← Duration.val_add]
    rw [samplesBetween_add (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) l.ordered r.ordered]

theorem tickCount (p : Partition edit a b) : (p.chapters.map (·.chapter.ticks)).sum = b - a := by
  induction p with
  | single c => simp [chapters, Chapter.pack, Chapter.ticks]
  | seq l r hl hr =>
    rw [chapters, List.map_append, List.sum_append, hl, hr]
    have := l.ordered
    have := r.ordered
    omega

end Partition

namespace Plan

private def place (outer : Plan total) : {n : Nat} → (p : Plan n) → (start : Nat) → start + n ≤ total →
    Partition outer start (start + n)
  | _, .part id n, start, fits => .single ⟨.part id, Nat.le_add_right .., fits⟩
  | _, .seq a b, start, fits => by
    rw [← Nat.add_assoc] at fits ⊢
    exact .seq (place outer a start (by omega)) (place outer b _ fits)

def partition (p : Plan n) : Partition p 0 n :=
  by simpa using p.place p 0 (by omega)

def chapters (p : Plan n) := p.partition.chapters

private def lookup (p : Plan n) (id : Part) : Option (Chapter.Entry p) :=
  p.chapters.find? fun c => match c.chapter.selection with
    | .part key => key == id
    | _ => false

/-- A cue must name an existing chapter and select a tick inside it. -/
def cue (p : Plan n) (id : Part) (offset : Nat := 0)
    (exists_ : (p.lookup id).isSome := by decide +kernel)
    (fits : offset < ((p.lookup id).get exists_).chapter.ticks := by decide +kernel) : Fin n :=
  ((p.lookup id).get exists_).chapter.global ⟨offset,fits⟩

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

/-- Every local tick of `scene` appears at its offset on this timeline.
    The whole scene fits, including when its last tick ends the show. -/
structure Shows (timeline : Timeline edit) (start : Nat) (scene : Scene k) : Prop where
  fits : start + k ≤ n
  frameAt : ∀ i : Fin k, timeline.video.frameAt ⟨start + i.val, by omega⟩ = scene.frameAt i

namespace Shows

theorem whole {timeline : Timeline edit} : timeline.Shows 0 timeline.video :=
  ⟨by omega, fun i => congrArg timeline.video.frameAt (Fin.ext (Nat.zero_add i.val))⟩

variable {next : Plan m} {a : Timeline edit} {b : Timeline next}
  {unique : (edit.ids ++ next.ids).Nodup} {scene : Scene k} {start : Nat}

theorem left (h : a.Shows start scene) : (a.seq b unique).Shows start scene := by
  have := h.fits
  refine ⟨by omega, fun i => ?_⟩
  exact (a.video.seq_frameAt_left b.video ⟨start + i.val, by omega⟩).trans (h.frameAt i)

theorem right (h : b.Shows start scene) : (a.seq b unique).Shows (n + start) scene := by
  have := h.fits
  refine ⟨by omega, fun i => ?_⟩
  simpa only [seq, Fin.natAdd, Nat.add_assoc] using
    (a.video.seq_frameAt_right b.video ⟨start + i.val, by omega⟩).trans (h.frameAt i)

end Shows

def partition (_ : Timeline edit) := edit.partition
def chapters (_ : Timeline edit) := edit.chapters
def all (_ : Timeline edit) : Chapter edit 0 n := ⟨.all, Nat.zero_le _, Nat.le_refl _⟩

def find? (timeline : Timeline edit) (name : String) : Option (Chapter.Entry edit) :=
  timeline.chapters.find? (·.chapter.name == name)

end Timeline
end Second
