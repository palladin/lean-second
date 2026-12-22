import AssetCompiler.Emit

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

private def profile (name : String) (v : Vector (Fin 6) n) : String :=
  s!"def {name} : Vector (Duration .video) {n} := {Emit.values v.toArray}.map (fun c => ⟨c.val⟩)\n"

def emit : String :=
  profile "landingCosts" landing ++ profile "cityCosts" city

end AssetCompiler.Timing
