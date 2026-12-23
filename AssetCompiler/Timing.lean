import AssetCompiler.Emit
import Second.Assets

namespace AssetCompiler.Timing

/-- Each digit is the number of vertical interrupts during one draw.
    Waiting for a free page is accounted for separately by the scheduler. -/
private def digits (s : String) :=
  s.toList.toArray.filterMap fun c =>
    if c == '\n' || c == '\r' then none else some (c.val - '0'.val).toNat

def costs (n : Nat) (s : String)
    (ok : (digits s).size = n ∧ (digits s).all (· < 6) = true := by native_decide) :
    Vector (Fin 6) n :=
  let v := digits s
  Vector.ofFn fun i =>
    have fits : i.val < v.size := ok.1.symm ▸ i.isLt
    ⟨v[i.val], of_decide_eq_true (Array.all_eq_true.mp ok.2 i.val fits)⟩

private def landing := costs 114 (include_str "../timing/U2A.txt")
private def city := costs 2059 (include_str "../timing/U2E.txt")

/-- Two work measurements per refresh. Reject a malformed row before
    constructing a schedule, even if the remaining rows are valid. -/
private def parseBudget (row : String) : Option Second.Plasma.Budget := do
  let [a,b] := row.trimAscii.toString.splitOn " " | none
  let elapsed ← a.toNat?
  let active ← b.toNat?
  if h : 8900 ≤ elapsed ∧ elapsed < 10000 ∧ 4800 ≤ active ∧ active < 4840 then
    return ⟨elapsed,active,⟨h.1,h.2.1⟩,h.2.2⟩
  none

private def parseBudgets (n : Nat) (s : String) : Option (Vector Second.Plasma.Budget n) := do
  let rows ← (s.trimAscii.toString.splitOn "\n").toArray.mapM parseBudget
  if h : rows.size = n then return ⟨rows,h⟩
  none

def budgets (n : Nat) (s : String)
    (ok : (parseBudgets n s).isSome := by native_decide) :
    Vector Second.Plasma.Budget n :=
  (parseBudgets n s).get ok

private def plasma := budgets 2588 (include_str "../timing/PLZPART.txt")

private def profile (name : String) (v : Vector (Fin 6) n) : String :=
  s!"def {name} : Vector (Duration .video) {n} := {Emit.values v.toArray}.map (fun c => ⟨c.val⟩)\n"

def emit : String :=
  let full := Emit.column 1100 (plasma.toArray.map (·.refresh - 8900))
  let active := Emit.column 40 (plasma.toArray.map (·.half - 4800))
  profile "landingCosts" landing ++ profile "cityCosts" city ++
    s!"def plasmaCosts : Vector Plasma.Budget 2588 := Vector.zipWith Plasma.Budget.ofColumns {full} {active}\n"

end AssetCompiler.Timing
