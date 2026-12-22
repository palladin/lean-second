import Second.Time
import Second.Video

namespace Second

/-- Each interpreter chooses its own effects and a state indexed by the
    next tick to present. Cancellation belongs to the interpreter's monad. -/
structure Interpreter (m : Type → Type) (state : Nat → Type) where
  present : {tick : Nat} → state tick → Frame → Block tick → m (state (tick+1))

/-- A streaming indexed monad. A return preserves time. Presenting one
    frame consumes exactly the corresponding audio and advances by one.
    Thunks keep the rest of the show off the heap until it is needed. -/
inductive Program (α : Type) : Nat → Nat → Type where
  | pure (value : α) : Program α t t
  | emit (frame : Frame) (audio : Block t) (next : Unit → Program α (t+1) stop) :
      Program α t stop

namespace Program

def present (frame : Frame) (audio : Block t) : Program Unit t (t+1) :=
  .emit frame audio fun _ => .pure ()

def bind (p : Program α a b) (next : α → Program β b c) : Program β a c :=
  match p with
  | .pure x => next x
  | .emit frame block rest => .emit frame block fun u => (rest u).bind next

@[simp] theorem pure_bind (x : α) (f : α → Program β a b) :
    (Program.pure x).bind f = f x := rfl

@[simp] theorem bind_pure (p : Program α a b) : p.bind Program.pure = p := by
  induction p with
  | pure => rfl
  | emit _ _ _ ih => simp only [bind, ih]

theorem bind_assoc (p : Program α a b) (f : α → Program β b c) (g : β → Program γ c d) :
    (p.bind f).bind g = p.bind (fun x => (f x).bind g) := by
  induction p with
  | pure => rfl
  | emit _ _ _ ih => simp only [bind, ih]

def run [Monad m] (p : Program α a b) (out : Interpreter m s) (initial : s a) :
    m (α × s b) :=
  match p with
  | .pure x => Pure.pure (x, initial)
  | .emit frame block rest => do
    let next ← out.present initial frame block
    (rest ()).run out next

theorem run_bind [Monad m] [LawfulMonad m] (p : Program α a b) (f : α → Program β b c)
    (out : Interpreter m s) (initial : s a) :
    (p.bind f).run out initial =
      (do let (x, state) ← p.run out initial; (f x).run out state) := by
  induction p with
  | pure => simp [bind, run]
  | emit _ _ _ ih => simp [bind, run, ih, LawfulMonad.bind_assoc]

end Program
end Second
