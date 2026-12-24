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
  step_state : ∀ t, (step t (stateAt t.castSucc)).2 = stateAt t.succ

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

/-- The same picture with the tick required by the presentation program. -/
def timedAt (s : Scene n) (t : Fin n) : TimedFrame t.val := ⟨s.frameAt t⟩

@[simp] theorem timedAt_image (s : Scene n) (t : Fin n) :
    (s.timedAt t).image = s.frameAt t := rfl

/-- Only states reached at the requested boundary can enter playback.
    The equality is erased, so streaming keeps just the current state. -/
def Cursor (s : Scene n) (t : Fin (n+1)) := {state : s.State t // state = s.stateAt t}

def seek (s : Scene n) (t : Fin (n+1)) : s.Cursor t := ⟨s.stateAt t, rfl⟩

def Cursor.render {s : Scene n} (t : Fin n) (cursor : s.Cursor t.castSucc) :
    TimedFrame t.val × s.Cursor t.succ :=
  let result := s.sample t cursor.val
  (result.1, ⟨result.2, by
    change (s.step t cursor.val).2 = _
    rw [cursor.property, s.step_state]⟩)

theorem Cursor.eq_seek {s : Scene n} {t : Fin (n+1)} (cursor : s.Cursor t) :
    cursor = s.seek t :=
  Subtype.ext cursor.property

/-- Every streamed picture agrees with direct access, as does the cursor
    at the next boundary, including the boundary after the last picture. -/
theorem Cursor.render_eq_seek {s : Scene n} (t : Fin n) (cursor : s.Cursor t.castSucc) :
    cursor.render t = (s.timedAt t, s.seek t.succ) :=
  Prod.ext (congrArg (fun state => (s.sample t state).1) cursor.property)
    (cursor.render t).2.eq_seek

/-- Stateless drawings can seek directly to any picture. -/
def draw (render : Fin n → Frame) : Scene n :=
  ⟨fun _ => Unit, fun _ => (), fun t _ => (render t, ()), fun _ => rfl⟩

/-- A still owns exactly the requested number of refreshes. -/
def hold (ticks : Nat) (frame : Frame) : Scene ticks :=
  draw fun _ => frame

private def replay {State : Fin (n+1) → Type}
    (step : (t : Fin n) → State t.castSucc → Frame × State t.succ)
    (target : Fin (n+1)) (i : Nat) (h : i ≤ target.val) (state : State ⟨i, by omega⟩) :
    State target :=
  if more : i < target.val then
    replay step target (i+1) more (step ⟨i, by omega⟩ state).2
  else
    have eq : (⟨i, by omega⟩ : Fin (n+1)) = target := Fin.ext (Nat.le_antisymm h (Nat.le_of_not_gt more))
    eq ▸ state
termination_by target.val - i

-- Replaying one more tick agrees with stepping once from the shorter
-- replay. Keep the executable loop tail recursive for long scenes.
private theorem replay_succ {State : Fin (n+1) → Type}
    (step : (t : Fin n) → State t.castSucc → Frame × State t.succ)
    (t : Fin n) (i : Nat) (h : i ≤ t.val) (state : State ⟨i, by omega⟩) :
    (step t (replay step t.castSucc i h state)).2 =
      replay step t.succ i (Nat.le_succ_of_le h) state := by
  conv => lhs; rw [replay]
  conv => rhs; rw [replay]
  simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left (Nat.lt_succ_of_le h)]
  split
  · exact replay_succ step t (i+1) (by omega) _
  · have eq : i = t.val := by omega
    subst i
    rw [replay]
    simp
termination_by t.val - i

/-- Replay only as far as the requested boundary. The accumulator
    changes type at every step, just as it does in streaming playback. -/
def indexed (State : Fin (n+1) → Type) (initial : State 0)
    (step : (t : Fin n) → State t.castSucc → Frame × State t.succ) : Scene n where
  State := State
  stateAt target := replay step target 0 (Nat.zero_le _) initial
  step := step
  step_state t := replay_succ step t 0 (Nat.zero_le _) initial

/-- Most effects keep a fixed representation. Only the scene can
    attach its next boundary to the updated data. -/
structure History (σ : Type) (t : Fin (n+1)) where
  private mk ::
  data : σ

def stateful (initial : σ) (step : Fin n → σ → Frame × σ) : Scene n :=
  indexed (History σ) ⟨initial⟩ fun t state =>
    let (frame,next) := step t state.data
    (frame,⟨next⟩)

theorem indexed_zero {State : Fin (n+1) → Type} (initial : State 0)
    (step : (t : Fin n) → State t.castSucc → Frame × State t.succ) :
    (indexed State initial step).stateAt 0 = initial :=
  (replay.eq_1 step 0 0 (Nat.zero_le _) initial).trans (by simp)

/-- A change to the picture alone cannot affect any later state, including
    the boundary after the last frame. -/
theorem indexed_stateAt_congr {State : Fin (n+1) → Type} {initial : State 0}
    {left right : (t : Fin n) → State t.castSucc → Frame × State t.succ}
    (same : ∀ t s, (left t s).2 = (right t s).2) (t : Fin (n+1)) :
    (indexed State initial left).stateAt t = (indexed State initial right).stateAt t := by
  induction t using Fin.induction with
  | zero => exact (indexed_zero initial left).trans (indexed_zero initial right).symm
  | succ t ih =>
    rw [← (indexed State initial left).step_state, ← (indexed State initial right).step_state]
    exact (same t _).trans (congrArg (fun s => (right t s).2) ih)

theorem stateful_stateAt_congr {initial : σ} {left right : Fin n → σ → Frame × σ}
    (same : ∀ t s, (left t s).2 = (right t s).2) (t : Fin (n+1)) :
    (stateful initial left).stateAt t = (stateful initial right).stateAt t := by
  apply indexed_stateAt_congr
  intro t s
  exact congrArg (fun x => (⟨x⟩ : History σ t.succ)) (same t s.data)

def map (s : Scene n) (f : Fin n → Frame → Frame) : Scene n :=
  { s with
    step := fun t state =>
      let (frame, next) := s.step t state
      (f t frame, next)
    step_state := s.step_state }

private def transport (s : Scene n) {i j : Fin (n+1)} (h : i = j) (state : s.State i) : s.State j :=
  h ▸ state

private theorem transport_state (s : Scene n) {i j : Fin (n+1)} (h : i = j) :
    s.transport h (s.stateAt i) = s.stateAt j := by
  cases h
  rfl

private theorem repeat_step (s : Scene n) {i j : Fin n} (same : i = j) :
    let (frame,next) := s.step i (s.stateAt i.castSucc)
    (frame, cast (congrArg (fun k : Fin n => s.State k.succ) same) next) =
      s.step j (s.stateAt j.castSucc) := by
  cases same
  rfl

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
        (frame, s.step j (s.transport advance next))
    step_state := by
      intro t
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      split
      · rename_i same
        exact repeat_step s same
      · rw [s.step_state, transport_state] }

def fadeOut (s : Scene n) (duration : Duration .video) (to : Color := .black) : Scene n :=
  s.map fun t frame =>
    let left := n - 1 - t.val
    if left ≥ duration.val then frame
    else frame.tint (Color.blend to (128 * (duration.val - left) / duration.val))

def take (s : Scene n) (k : Nat) (fits : k ≤ n := by decide) : Scene k where
  State t := s.State ⟨t.val, by omega⟩
  stateAt t := s.stateAt ⟨t.val, by omega⟩
  step t := s.step (t.castLE fits)
  step_state t := s.step_state (t.castLE fits)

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
        (frame,.right (Nat.le_of_not_gt more) (b.transport atCut b.start))
    | .right h data =>
      have past : n ≤ t.val := h
      let localTick : Fin m := ⟨t.val-n,by omega⟩
      let (frame,next) := b.step localTick data
      have advance : localTick.succ = (⟨t.val+1-n,by omega⟩ : Fin (m+1)) :=
        Fin.ext (Nat.succ_sub past).symm
      (frame,.right (Nat.le_succ_of_le past) (b.transport advance next))
  step_state t := by
    by_cases h : t.val < n
    · by_cases more : t.val + 1 < n
      · simp only [Fin.val_castSucc, Fin.val_succ, h, more, ↓reduceDIte]
        exact congrArg (Active.left more) (a.step_state ⟨t.val, h⟩)
      · simp only [Fin.val_castSucc, Fin.val_succ, h, more, ↓reduceDIte, start, transport_state]
    · have past : ¬ t.val + 1 < n := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h, past, ↓reduceDIte]
      erw [b.step_state ⟨t.val-n,by omega⟩, transport_state]

@[simp] theorem draw_frameAt (render : Fin n → Frame) (t : Fin n) :
    (draw render).frameAt t = render t := rfl

@[simp] theorem hold_frameAt (frame : Frame) (t : Fin n) :
    (hold n frame).frameAt t = frame := rfl

@[simp] theorem map_frameAt (s : Scene n) (f : Fin n → Frame → Frame) (t : Fin n) :
    (s.map f).frameAt t = f t (s.frameAt t) := rfl

@[simp] theorem take_frameAt (s : Scene n) (k : Nat) (fits : k ≤ n) (t : Fin k) :
    (s.take k fits).frameAt t = s.frameAt (t.castLE fits) := rfl

/-- Each picture lasts `every` ticks. The extra tail holds the last one. -/
@[simp] theorem cadence_frameAt (s : Scene n) (every tail : Nat) (positive : 0 < every)
    (nonempty : 0 < n) (t : Fin (n*every + tail)) :
    (s.cadence every tail positive nonempty).frameAt t =
      s.frameAt ⟨min (n-1) (t.val/every), by omega⟩ := by
  simp only [frameAt, cadence, Fin.val_castSucc]
  split <;> rfl

/-- Before the cut, the local tick is unchanged, even on the last
    refresh where the state already hands off to the next scene. -/
@[simp] theorem seq_frameAt_left (a : Scene n) (b : Scene m) (t : Fin n) :
    (a.seq b).frameAt (t.castAdd m) = a.frameAt t := by
  simp only [frameAt, seq, Fin.val_castSucc, Fin.val_castAdd, dite_eq_left t.isLt]
  split <;> rfl

/-- The first tick after the cut is tick zero of the incoming scene. -/
@[simp] theorem seq_frameAt_right (a : Scene n) (b : Scene m) (t : Fin m) :
    (a.seq b).frameAt (t.natAdd n) = b.frameAt t := by
  have past : ¬ n + t.val < n := by omega
  simp only [frameAt, seq, Fin.val_castSucc, Fin.val_natAdd, dite_eq_right past]
  exact congrArg b.frameAt (Fin.ext (Nat.add_sub_cancel_left n t.val))

theorem seq_frameAt (a : Scene n) (b : Scene m) (t : Fin (n+m)) :
    (a.seq b).frameAt t = Fin.addCases (motive := fun _ => Frame) a.frameAt b.frameAt t := by
  cases t using Fin.addCases <;> simp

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
