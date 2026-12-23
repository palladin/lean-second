import Second.Video

namespace Second.Scanout

abbrev Page := Pixels 320 200
abbrev Address := Fin (320*200)

/-- A store has one position in the draw loop, even when it writes a
    word or a dword. The beam can see either side of the whole store. -/
abbrev Deadline (stores : Nat) := Fin (stores+1)

structure Writer (stores : Nat) (σ : Type) where
  put : Fin stores → Address → UInt8 → σ → σ

/-- Linear addressing permits writes across a row boundary. Only the
    first 64,000 bytes of the VGA segment reach this display. -/
@[inline] def Writer.write (w : Writer n σ) (k : Fin n) (pos : Nat) (color : UInt8) :
    StateM σ Unit := do
  if h : pos < 320*200 then modify (w.put k ⟨pos,h⟩ color)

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

/-- The scanline samples one prefix of the draw. Every store, including
    late writes and overwrites, still reaches the next frame's memory. -/
private def scan (sweep : Sweep n) : Writer n Pages :=
  let limits := sweep.lines
  { put := fun k i color pages =>
    let ⟨memory,visible⟩ := pages
    let ready := k.val < limits[row i].val
    ⟨⟨memory.pixels.set i.val color⟩,
     if ready then ⟨visible.pixels.set i.val color⟩ else visible⟩ }

/-- Seed both views with the same page. The painter supplies only its
    stores and effect state, which also lets the trace writer reuse it. -/
@[inline] def Sweep.run (sweep : Sweep n) (previous : Memory)
    (paint : Writer n Pages → StateM Pages α) : α × Pages :=
  (paint (scan sweep)).run previous.latched

end Second.Scanout
