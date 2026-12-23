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

/-- Each 50-line band is sampled at its own store boundary. A profile
    only needs entries for the bands the writer can miss. -/
abbrev Bands (stores bands : Nat) := Vector (Deadline stores) bands

@[inline] def bandScan (limits : Bands n bands) : Writer n Pages where
  put k i color pages :=
    let band := i.val / (320*50)
    let ready := if h : band < bands then decide (k.val < limits[band].val) else true
    let ⟨memory,visible⟩ := pages
    ⟨memory.set i.val color, if ready then visible.set i.val color else visible⟩

/-- Both dot loops finish before the second band is read. Keep completed
    memory for the next draw, including writes that missed the first band. -/
def scan (deadline : Deadline n) : Writer n Pages := bandScan #v[deadline]

end Second.Scanout
