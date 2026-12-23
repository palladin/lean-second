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

private def column (n : Nat) (parse : String → Option α) (items : List String) :
    Option (Vector α n) := do
  let values ← items.toArray.mapM parse
  if h : values.size = n then return ⟨values,h⟩
  none

private def parseBudgets (n : Nat) (s : String) :=
  column n parseBudget (s.trimAscii.toString.splitOn "\n")

def budgets (n : Nat) (s : String)
    (ok : (parseBudgets n s).isSome := by native_decide) :
    Vector Second.Plasma.Budget n :=
  (parseBudgets n s).get ok

private def plasma := budgets 2588 (include_str "../timing/PLZPART.txt")

/-- Store boundaries reached before the first 50 scanlines are read.
    A deadline of zero or the full number of stores is meaningful. -/
private def parseDeadlines (n stores : Nat) (s : String) :=
  let parse (item : String) : Option (Fin (stores+1)) := do
    let k ← item.toNat?
    if h : k < stores+1 then return ⟨k,h⟩
    none
  column n parse ((s.splitToList Char.isWhitespace).filter (!·.isEmpty))

def deadlines (n stores : Nat) (s : String)
    (ok : (parseDeadlines n stores s).isSome := by native_decide) :
    Vector (Fin (stores+1)) n :=
  (parseDeadlines n stores s).get ok

private def dots := deadlines 2442 (512*8) (include_str "../timing/MINVBALL.txt")
private def rings := deadlines 1061 (71*64*2) (include_str "../timing/TUNNELI.txt")

private def parseBands (ticks width stores : Nat) (s : String) :=
  column ticks (parseDeadlines width stores) (s.trimAscii.toString.splitOn "\n")

def bands (ticks width stores : Nat) (s : String)
    (ok : (parseBands ticks width stores s).isSome := by native_decide) :
    Vector (Vector (Fin (stores+1)) width) ticks :=
  (parseBands ticks width stores s).get ok

private def glass := bands 2155 4 16000 (include_str "../timing/GLENZ.txt")
private def forest := bands 1866 2 5210 (include_str "../timing/MNTSCRL.txt")
private def water := bands 1399 2 8537 (include_str "../timing/RAYSCRL.txt")
private def lens := deadlines 715 Second.Lens.stores (include_str "../timing/LNSZOOM.txt")

private def emitBands (name : String) (rows : Vector (Vector (Fin m) width) ticks) :=
  let columns := (List.finRange width).toArray.map fun j =>
    Emit.values (rows.toArray.map fun row => row[j])
  s!"def {name} : Vector (Vector (Fin {m}) {width}) {ticks} :=\n" ++
    s!"  let columns := {Emit.vector columns}\n  Vector.ofFn fun i => columns.map (·[i])\n"

private def profile (name : String) (v : Vector (Fin 6) n) : String :=
  s!"def {name} : Vector (Duration .video) {n} := {Emit.values v.toArray}.map (fun c => ⟨c.val⟩)\n"

def emit : String :=
  let full := Emit.column 1100 (plasma.toArray.map (·.refresh - 8900))
  let active := Emit.column 40 (plasma.toArray.map (·.half - 4800))
  profile "landingCosts" landing ++ profile "cityCosts" city ++
    emitBands "glassScan" glass ++ emitBands "forestScan" forest ++ emitBands "waterScan" water ++
    s!"def lensScan := {Emit.values lens.toArray}\n" ++
    s!"def ballScan := {Emit.values dots.toArray}\n" ++
    s!"def tunnelScan := {Emit.values rings.toArray}\n" ++
    s!"def plasmaCosts : Vector Plasma.Budget 2588 := Vector.zipWith Plasma.Budget.ofColumns {full} {active}\n"

end AssetCompiler.Timing
