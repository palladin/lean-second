import Second.Clock
import Second.Video

namespace Second

/-- A scene with n pictures has n+1 state boundaries. Frame i consumes
    the state at i and produces the state at i+1, including the final one. -/
structure Scene (ticks : Nat) where
  private mk ::
  State : Fin (ticks+1) → Type
  stateAt : (t : Fin (ticks+1)) → State t
  step : (t : Fin ticks) → State t.castSucc → Frame × State t.succ

/-- A picture acquires its clock from a real scene step. Only the scene
    can seal a picture with its tick. -/
structure TimedFrame (tick : Nat) where
  private mk ::
  image : Frame

namespace Scene

def sample (s : Scene n) (t : Fin n) (state : s.State t.castSucc) :
    TimedFrame t.val × s.State t.succ :=
  let (picture,next) := s.step t state
  (⟨picture⟩,next)

def start (s : Scene n) : s.State 0 := s.stateAt 0

def frameAt (s : Scene n) (t : Fin n) : Frame :=
  (s.step t (s.stateAt t.castSucc)).1

/-- Stateless drawings can seek directly to any picture. -/
def draw (render : Fin n → Frame) : Scene n :=
  ⟨fun _ => Unit, fun _ => (), fun t _ => (render t, ())⟩

/-- A still owns exactly the requested number of refreshes. -/
def hold (ticks : Nat) (frame : Frame) : Scene ticks :=
  draw fun _ => frame

/-- Replay only as far as the requested boundary. The accumulator
    changes type at every step, just as it does in streaming playback. -/
def indexed (State : Fin (n+1) → Type) (initial : State 0)
    (step : (t : Fin n) → State t.castSucc → Frame × State t.succ) : Scene n where
  State := State
  stateAt target :=
    let rec loop (i : Nat) (h : i ≤ target.val) (state : State ⟨i, by omega⟩) : State target :=
      if more : i < target.val then
        loop (i+1) more (step ⟨i, by omega⟩ state).2
      else
        have eq : (⟨i, by omega⟩ : Fin (n+1)) = target := Fin.ext (Nat.le_antisymm h (Nat.le_of_not_gt more))
        eq ▸ state
    termination_by target.val - i
    loop 0 (Nat.zero_le _) initial
  step := step

/-- Most effects keep a fixed representation. Only the scene can
    attach its next boundary to the updated data. -/
structure History (σ : Type) (t : Fin (n+1)) where
  private mk ::
  data : σ

def stateful (initial : σ) (step : Fin n → σ → Frame × σ) : Scene n :=
  indexed (History σ) ⟨initial⟩ fun t state =>
    let (frame,next) := step t state.data
    (frame,⟨next⟩)

def map (s : Scene n) (f : Fin n → Frame → Frame) : Scene n :=
  { s with step := fun t state =>
      let (frame, next) := s.step t state
      (f t frame, next) }

/-- Hold each drawing for a positive number of refreshes. The last
    drawing may stay up for longer. Cache exactly one picture together
    with its successor state, including when seeking into a hold. -/
def cadence (s : Scene n) (every : Nat) (tail : Nat := 0)
    (positive : 0 < every := by decide) (nonempty : 0 < n := by decide) :
    Scene (n*every + tail) :=
  let index (t : Nat) : Fin n := ⟨min (n-1) (t/every),by omega⟩
  { State := fun t => Frame × s.State (index t.val).succ
    stateAt := fun t =>
      let i := index t.val
      s.step i (s.stateAt i.castSucc)
    step := fun t (frame,next) =>
      let i := index t.val
      let j := index (t.val+1)
      if same : i = j then
        (frame,frame,cast (congrArg (fun k : Fin n => s.State k.succ) same) next)
      else
        have advance : i.succ = j.castSucc := by
          have lower : t.val/every ≤ (t.val+1)/every := Nat.div_le_div_right (Nat.le_succ _)
          have upper : (t.val+1)/every ≤ (t.val+every)/every :=
            Nat.div_le_div_right (Nat.add_le_add_left positive t.val)
          rw [Nat.add_div_right _ positive] at upper
          have ne : i.val ≠ j.val := fun h => same (Fin.ext h)
          apply Fin.ext
          change i.val + 1 = j.val
          simp only [i,j,index] at ne ⊢
          omega
        (frame, s.step j (cast (congrArg s.State advance) next)) }

def fadeOut (s : Scene n) (duration : Duration .video) (to : Color := .black) : Scene n :=
  s.map fun t frame =>
    let left := n - 1 - t.val
    if left ≥ duration.val then frame
    else frame.tint (Color.blend to (128 * (duration.val - left) / duration.val))

def take (s : Scene n) (k : Nat) (fits : k ≤ n := by decide) : Scene k where
  State t := s.State ⟨t.val, by omega⟩
  stateAt t := s.stateAt ⟨t.val, by omega⟩
  step t := s.step (t.castLE fits)

/-- A cut owns just the active state. At the shared boundary the
    second scene takes over at local zero, even for an empty first scene. -/
private inductive Active (a : Scene n) (b : Scene m) (t : Fin (n+m+1)) where
  | left (h : t.val < n) (state : a.State ⟨t.val, by omega⟩)
  | right (h : n ≤ t.val) (state : b.State ⟨t.val-n, by omega⟩)

def seq (a : Scene n) (b : Scene m) : Scene (n+m) where
  State := Active a b
  stateAt t :=
    if h : t.val < n then .left h (a.stateAt ⟨t.val, by omega⟩)
    else .right (by omega) (b.stateAt ⟨t.val-n, by omega⟩)
  step t state :=
    match state with
    | .left h data =>
      let (frame,next) := a.step ⟨t.val,h⟩ data
      if more : t.val + 1 < n then (frame,.left more next)
      else
        have atCut : (0 : Fin (m+1)) = ⟨t.val+1-n, by have : t.val < n := h; omega⟩ :=
          Fin.ext (Nat.sub_eq_zero_of_le (show t.val+1 ≤ n from h)).symm
        (frame,.right (Nat.le_of_not_gt more) (atCut ▸ b.start))
    | .right h data =>
      have past : n ≤ t.val := h
      let localTick : Fin m := ⟨t.val-n,by omega⟩
      let (frame,next) := b.step localTick data
      have advance : localTick.succ = (⟨t.val+1-n,by omega⟩ : Fin (m+1)) :=
        Fin.ext (Nat.succ_sub past).symm
      (frame,.right (Nat.le_succ_of_le past) (advance ▸ next))

/-- Assemble a sequence of unequal lengths. Each part receives its own
    local clock and only the active part owns playback state. -/
def series (duration : α → Nat) (part : (i : α) → Scene (duration i)) :
    (items : List α) → Scene (items.map duration).sum
  | [] => draw Fin.elim0
  | i :: rest => by
    rw [List.map_cons, List.sum_cons]
    exact (part i).seq (series duration part rest)

end Scene
end Second
