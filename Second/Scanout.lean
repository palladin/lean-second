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

/-- Both dot loops finish before the second band is read. Keep completed
    memory for the next draw, including writes that missed the first band. -/
def scan (deadline : Deadline n) : Writer n Pages where
  put k i color pages :=
    let ⟨memory,visible⟩ := pages
    let visible := if k.val < deadline.val || i.val ≥ 320*50 then
        visible.set i.val color
      else visible
    ⟨memory.set i.val color, visible⟩

end Second.Scanout
