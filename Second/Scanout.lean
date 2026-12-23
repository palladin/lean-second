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

structure Pages where
  memory : Page
  visible : Page

/-- Amount of work that has reached video memory when a scanline is read.
    Sparse samples are measured in the writer's own units. A constant
    sweep represents a page that is already complete or has yet to start. -/
structure Sweep (stores : Nat) (height : Nat := 200) where
  first : Deadline stores
  samples : Array (Fin height × Deadline stores) := #[]

abbrev Timing (stores ticks : Nat) (height : Nat := 200) := Vector (Sweep stores height) ticks

def Sweep.complete : Sweep n := ⟨Fin.last n, #[]⟩

/-- Reassemble the checked sample columns emitted by the asset compiler. -/
def timing (first : Vector (Deadline n) ticks) (tick : Vector (Fin ticks) m)
    (row : Vector (Fin h) m) (done : Vector (Deadline n) m) : Timing n ticks h := Id.run do
  let mut result : Timing n ticks h := first.map fun k => ⟨k,#[]⟩
  for h : i in [:m] do
    let j := tick[i]
    let sweep := result[j]
    result := result.set j.val { sweep with samples := sweep.samples.push (row[i], done[i]) }
  return result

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
def scan (sweep : Sweep n) : Writer n Pages :=
  let limits := sweep.lines
  { put := fun k i color pages =>
    let ⟨memory,visible⟩ := pages
    let ready := k.val < limits[row i].val
    ⟨memory.set i.val color, if ready then visible.set i.val color else visible⟩ }

end Second.Scanout
