import Second.Time
import Second.Scene

namespace Second

/-- Each interpreter chooses its own effects and a state indexed by the
    next tick to present. Cancellation belongs to the interpreter's monad. -/
structure Interpreter (m : Type → Type) (state : Nat → Type) where
  present : {tick : Nat} → state tick → TimedFrame tick → Block tick → m (state (tick+1))

namespace Interpreter

def lift [Pure m] (out : Interpreter Id s) : Interpreter m s where
  present state frame block := pure (out.present state frame block)

/-- Feed both observers the same tick, left to right. Cancellation by
    the first observer skips the second and prevents further output. -/
def product [Monad m] (left : Interpreter m s) (right : Interpreter m r) :
    Interpreter m (fun t => s t × r t) where
  present state frame block := do
    let a ← left.present state.1 frame block
    let b ← right.present state.2 frame block
    return (a,b)

end Interpreter

/-- A streaming indexed monad. A return preserves time. Presenting one
    frame consumes exactly the corresponding audio and advances by one.
    Thunks keep the rest of the show off the heap until it is needed. -/
inductive Program (α : Type) : Nat → Nat → Type where
  | pure (value : α) : Program α t t
  | emit (frame : TimedFrame t) (audio : Block t) (next : Unit → Program α (t+1) stop) :
      Program α t stop

namespace Program

def present (frame : TimedFrame t) (audio : Block t) : Program Unit t (t+1) :=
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

/-- Pairing pure observers preserves the program result and both final states. -/
theorem run_product (p : Program α a b) (left : Interpreter Id s) (right : Interpreter Id r)
    (x : s a) (y : r a) :
    p.run (left.product right) (x,y) =
      ((p.run left x).1, (p.run left x).2, (p.run right y).2) := by
  induction p with
  | pure => rfl
  | emit frame block _ ih => exact ih () (left.present x frame block) (right.present y frame block)

/-- A lifted observer runs entirely inside `pure`. -/
theorem run_lift [Monad m] [LawfulMonad m] (p : Program α a b) (out : Interpreter Id s)
    (initial : s a) :
    p.run (out.lift (m := m)) initial = Pure.pure (p.run out initial) := by
  induction p with
  | pure => rfl
  | emit frame block _ ih =>
    simp only [run, Interpreter.lift, LawfulMonad.pure_bind]
    exact ih () (out.present initial frame block)

end Program
end Second
