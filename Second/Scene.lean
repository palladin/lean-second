import Second.Video

namespace Second

/-- The state type belongs to the scene. The caller supplies only a local tick. -/
structure Scene (ticks : Nat) (State : Type) where
  start : State
  step : Fin ticks → State → Frame × State

namespace Scene

def draw (render : Fin n → Frame) : Scene n Unit :=
  ⟨(), fun t _ => (render t, ())⟩

def map (s : Scene n σ) (f : Fin n → Frame → Frame) : Scene n σ :=
  ⟨s.start, fun t state =>
    let (frame, next) := s.step t state
    (f t frame, next)⟩

def fadeOut (s : Scene n σ) (duration : Nat) (to : Color := .black) : Scene n σ :=
  s.map fun t frame =>
    let left := n - 1 - t.val
    if left ≥ duration then frame
    else frame.tint (Color.blend to (128 * (duration - left) / duration))

/-- Composing scenes adds their durations. Both clocks start at zero. -/
def seq (a : Scene n σ) (b : Scene m τ) : Scene (n + m) (σ × τ) where
  start := (a.start, b.start)
  step t state :=
    if h : t.val < n then
      let (frame, next) := a.step ⟨t.val, h⟩ state.1
      (frame, next, state.2)
    else
      let (frame, next) := b.step ⟨t.val - n, by omega⟩ state.2
      (frame, state.1, next)

end Scene
end Second
