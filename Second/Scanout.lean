import Second.Video

namespace Second.Scanout

abbrev Page := Pixels 320 200
abbrev Address := Fin (320*200)

/-- A store has one position in the draw loop, even when it writes a
    word or a dword. The beam can see either side of the whole store. -/
abbrev Deadline (stores : Nat) := Fin (stores+1)

structure Writer (stores : Nat) (σ : Type) where
  put : Fin stores → Address → UInt8 → σ → σ

/-- A painter can issue stores and return effect state. It cannot inspect
    the destination. A projection that preserves a single store also
    preserves the whole drawing, including its return value. -/
structure Paint (stores : Nat) (α : Type) where
  private mk ::
  run : {σ : Type} → Writer stores σ → σ → α × σ
  project : ∀ {σ τ : Type} (src : Writer stores σ) (dst : Writer stores τ) (f : σ → τ),
    (∀ k i color s, f (src.put k i color s) = dst.put k i color (f s)) →
    ∀ s, Prod.map id f (run src s) = run dst (f s)

namespace Paint

@[inline] private def pure (x : α) : Paint n α where
  run _ s := (x,s)
  project _ _ _ _ _ := rfl

@[inline] private def bind (p : Paint n α) (next : α → Paint n β) : Paint n β where
  run w s :=
    let (a,t) := p.run w s
    (next a).run w t
  project src dst f h s := by
    rw [← p.project src dst f h s]
    exact (next _).project src dst f h _

@[inline] instance : Monad (Paint n) where
  pure := pure
  bind := bind

@[inline] def put (k : Fin n) (i : Address) (color : UInt8) : Paint n Unit where
  run w s := ((),w.put k i color s)
  project _ _ _ h s := congrArg (Prod.mk ()) (h k i color s)

/-- Linear addressing permits writes across a row boundary. Only the
    first 64,000 bytes of the VGA segment reach this display. -/
@[inline] def write (k : Fin n) (pos : Nat) (color : UInt8) : Paint n Unit := do
  if h : pos < 320*200 then put k ⟨pos,h⟩ color

/-- Run a bounded loop directly on the writer's state. This keeps the
    inner pixel loops tail recursive without allocating a list of stores. -/
@[inline] def each (count : Nat) (body : Fin count → Paint n Unit) : Paint n Unit where
  run w s := ((), Fin.foldl count (fun acc i => ((body i).run w acc).2) s)
  project src dst f h s := by
    refine congrArg (Prod.mk ()) ?_
    induction count with
    | zero => rfl
    | succ count ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ← ih (fun i => body i.castSucc)]
      exact congrArg Prod.snd ((body (Fin.last count)).project src dst f h _)

end Paint

/-- Only VRAM survives into the next refresh. An exposed image may
    contain earlier pixels even after every store has completed. -/
structure Memory where
  pixels : Page

structure Visible where
  pixels : Page

structure Pages where
  private mk ::
  memory : Memory
  visible : Visible

def Memory.latched (p : Memory) : Pages := ⟨p,⟨p.pixels⟩⟩

abbrev Point (stores height : Nat) := Fin height × Deadline stores

def ordered (first : Deadline n) (points : Array (Point n h)) : Bool :=
  let rec check (row : Nat) (done : Deadline n) : List (Point n h) → Bool
    | [] => true
    | (y,k)::rest => row < y.val && done ≤ k && check y.val k rest
  check 0 first points.toList

/-- Amount of work that has reached video memory when a scanline is read.
    Sparse samples are measured in the writer's own units. A constant
    sweep represents a page that is already complete or has yet to start. -/
structure Sweep (stores : Nat) (height : Nat := 200) where
  first : Deadline stores
  samples : Array (Point stores height)
  monotone : ordered first samples = true

abbrev Timing (stores ticks : Nat) (height : Nat := 200) := Vector (Sweep stores height) ticks

def Sweep.pending : Sweep n := ⟨0, #[], rfl⟩

def Sweep.complete : Sweep n := ⟨Fin.last n, #[], rfl⟩

private def group (tick : Vector (Fin ticks) m) (row : Vector (Fin h) m)
    (done : Vector (Deadline n) m) : Vector (Array (Point n h)) ticks := Id.run do
  let mut result := Vector.replicate ticks (#[] : Array (Point n h))
  for hi : i in [:m] do
    let j := tick[i]
    result := result.set j.val (result[j].push (row[i],done[i]))
  return result

/-- Validate the reconstructed columns once, at elaboration. The
    renderer can only receive rows in increasing scan order. -/
def timing (first : Vector (Deadline n) ticks) (tick : Vector (Fin ticks) m)
    (row : Vector (Fin h) m) (done : Vector (Deadline n) m)
    (valid : let points := group tick row done
             ∀ i : Fin ticks, ordered first[i] points[i] = true := by native_decide) :
    Timing n ticks h :=
  let points := group tick row done
  Vector.ofFn fun i => ⟨first[i],points[i],valid i⟩

/-- Interpolate with exact integer division. No partial store becomes visible. -/
private def between (a b : Deadline n) (dy rows : Nat) (fits : dy ≤ rows) : Deadline n :=
  let work := b.val - a.val
  have bound : work * dy / rows ≤ work := by
    by_cases zero : rows = 0
    · simp [zero]
    exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left work fits))
      (by rw [Nat.mul_div_cancel _ (by omega : 0 < rows)]; omega)
  ⟨a.val + work * dy / rows, by unfold work at *; omega⟩

def Sweep.lines (s : Sweep n height) : Vector (Deadline n) height := Id.run do
  let mut result := Vector.replicate height s.first
  let mut start := 0
  let mut done := s.first
  for (stop,next) in s.samples do
    for hy : y in [start+1:stop.val+1] do
      have : y < stop.val+1 := hy.upper
      let k := between done next (y-start) (stop.val-start) (by omega)
      result := result.set y k (by omega)
    start := stop.val
    done := next
  if !s.samples.isEmpty then
    for hy : y in [start+1:height] do
      result := result.set y done hy.upper
  return result

@[inline] def row (i : Address) : Fin 200 := ⟨i.val / 320, by omega⟩

/-- VRAM accepts every store in program order. -/
def Writer.store : Writer n Memory where
  put _ i color memory := ⟨memory.pixels.set i.val color⟩

/-- Each scanline sees only stores completed before its deadline. -/
@[inline] def Writer.expose (limits : Vector (Deadline n) 200) : Writer n Visible :=
  { put := fun k i color visible =>
    if k.val < limits[row i].val then ⟨visible.pixels.set i.val color⟩ else visible }

private def scan (sweep : Sweep n) : Writer n Pages :=
  let limits := sweep.lines
  { put := fun k i color pages =>
    let ⟨memory,visible⟩ := pages
    ⟨Writer.store.put k i color memory, (Writer.expose limits).put k i color visible⟩ }

/-- Seed both views with the same page. The painter supplies only its
    stores and effect state, which also lets the trace writer reuse it. -/
@[inline] def Sweep.run (sweep : Sweep n) (previous : Memory) (paint : Paint n α) : α × Pages :=
  paint.run (scan sweep) previous.latched

/-- The retained page and effect state are exactly those of a drawing
    with no beam, even when a pixel is overwritten after its row was read. -/
theorem Sweep.run_store (sweep : Sweep n) (previous : Memory) (paint : Paint n α) :
    Prod.map id Pages.memory (sweep.run previous paint) = paint.run Writer.store previous :=
  paint.project (scan sweep) Writer.store Pages.memory (fun _ _ _ _ => rfl) previous.latched

theorem Sweep.run_visible (sweep : Sweep n) (previous : Memory) (paint : Paint n α) :
    (sweep.run previous paint).2.visible = (paint.run (Writer.expose sweep.lines) ⟨previous.pixels⟩).2 :=
  congrArg Prod.snd
    (paint.project (scan sweep) (Writer.expose sweep.lines) Pages.visible (fun _ _ _ _ => rfl) previous.latched)

/-- Different scan schedules have identical inputs to the next refresh. -/
theorem Sweep.retained_eq (a b : Sweep n) (previous : Memory) (paint : Paint n α) :
    Prod.map id Pages.memory (a.run previous paint) = Prod.map id Pages.memory (b.run previous paint) :=
  (a.run_store previous paint).trans (b.run_store previous paint).symm

theorem Sweep.memory_eq (a b : Sweep n) (previous : Memory) (paint : Paint n α) :
    (a.run previous paint).2.memory = (b.run previous paint).2.memory :=
  congrArg Prod.snd (a.retained_eq b previous paint)

/-- If the beam arrives before the first store, it sees the previous page. -/
theorem Sweep.pending_visible (previous : Memory) (paint : Paint n α) :
    (pending.run previous paint).2.visible.pixels = previous.pixels := by
  rw [run_visible]
  have lines : (pending (n := n)).lines = Vector.replicate 200 0 := rfl
  have h := paint.project Writer.store (Writer.expose pending.lines) (fun _ => ⟨previous.pixels⟩) (by
    intro k i color v
    simp [Writer.expose, lines]) previous
  exact congrArg (fun r : α × Visible => r.2.pixels) h.symm

/-- When drawing finishes before the first scanline, the entire image
    agrees with the page retained for the next refresh. -/
theorem Sweep.complete_visible (previous : Memory) (paint : Paint n α) :
    (complete.run previous paint).2.visible.pixels = (complete.run previous paint).2.memory.pixels := by
  rw [run_visible]
  have lines : (complete (n := n)).lines = Vector.replicate 200 (Fin.last n) := rfl
  have h := paint.project (Writer.expose complete.lines) Writer.store (fun v => ⟨v.pixels⟩) (by
    intro k i color v
    simp [Writer.expose, lines, Writer.store]) ⟨previous.pixels⟩
  exact congrArg (fun r : α × Memory => r.2.pixels) (h.trans (complete.run_store previous paint).symm)

end Second.Scanout
