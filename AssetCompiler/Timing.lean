import AssetCompiler.Emit
import Second.Assets
import Second.Plasma.Schedule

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

private def column (n : Nat) (parse : String → Option α) (items : List String) :
    Option (Vector α n) := do
  let values ← items.toArray.mapM parse
  if h : values.size = n then return ⟨values,h⟩
  none

open Second.Scanout

private def count (limit : Nat) (s : String) : Option (Fin limit) := do
  let k ← s.toNat?
  if h : k < limit then return ⟨k,h⟩
  none

/-- Each refresh specifies the first line's store count followed by
    row:count samples. Reject descending clocks and repeated rows. -/
private def sweep (stores height : Nat) (fields : List String) : Option (Sweep stores height) := do
  let first :: points := fields | none
  let first ← count (stores+1) first
  let mut lastRow := 0
  let mut lastCount := first
  let mut samples := #[]
  for point in points do
    let [y,k] := point.splitOn ":" | none
    let row ← count height y
    let done ← count (stores+1) k
    guard (lastRow < row.val && lastCount ≤ done)
    samples := samples.push (row,done)
    lastRow := row.val
    lastCount := done
  return ⟨first,samples⟩

private def parseSweeps (ticks stores : Nat) (s : String) :=
  let parse (row : String) := sweep stores 200 (row.trimAscii.toString.splitOn " ")
  column ticks parse (s.trimAscii.toString.splitOn "\n")

def sweeps (ticks stores : Nat) (s : String)
    (ok : (parseSweeps ticks stores s).isSome := by native_decide) :
    Timing stores ticks :=
  (parseSweeps ticks stores s).get ok

private def pass (row : String) : Option (Fin 4 × Sweep Second.Plasma.passWork 140) := do
  let latch :: clock := row.trimAscii.toString.splitOn " " | none
  return (← count 4 latch, ← sweep Second.Plasma.passWork 140 clock)

private def parsePasses (ticks : Nat) (s : String) :=
  column (ticks*4) pass (s.trimAscii.toString.splitOn "\n")

def passes (ticks : Nat) (s : String)
    (ok : (parsePasses ticks s).isSome := by native_decide) : Second.Plasma.Timing ticks :=
  let rows := (parsePasses ticks s).get ok
  ⟨rows.map (·.1),rows.map (·.2)⟩

private def plasma := passes 2588 (include_str "../timing/PLZPART.txt")
private def dac := sweeps 65 256 (include_str "../timing/WATERDAC.txt")
private def dots := sweeps 2442 (512*8) (include_str "../timing/MINVBALL.txt")
private def rings := sweeps 1061 (71*64*2) (include_str "../timing/TUNNELI.txt")
private def glass := sweeps 2155 64000 (include_str "../timing/GLENZ.txt")
private def forest := sweeps 1864 5210 (include_str "../timing/MNTSCRL.txt")
private def water := sweeps 1396 8537 (include_str "../timing/RAYSCRL.txt")
private def lens := sweeps 715 Second.Lens.stores (include_str "../timing/LNSZOOM.txt")

private def clocks (rows : Timing stores ticks height) : String :=
  let first := Emit.values (rows.toArray.map (·.first))
  let points := (List.finRange ticks).toArray.flatMap fun i =>
    rows[i].samples.map fun p => (i,p)
  let clock := Emit.values (points.map (·.1))
  let lines := Emit.values (points.map (·.2.1))
  let counts := Emit.values (points.map (·.2.2))
  s!"Scanout.timing {first} {clock} {lines} {counts}"

private def emitSweeps (name : String) (rows : Timing stores ticks) :=
  s!"def {name} : Scanout.Timing {stores} {ticks} :=\n  {clocks rows}\n"

private def profile (name : String) (v : Vector (Fin 6) n) : String :=
  s!"def {name} : Vector (Duration .video) {n} := {Emit.values v.toArray}.map (fun c => ⟨c.val⟩)\n"

def emit : String :=
  profile "landingCosts" landing ++ profile "cityCosts" city ++
    emitSweeps "glassScan" glass ++ emitSweeps "forestScan" forest ++ emitSweeps "waterScan" water ++
    emitSweeps "lensScan" lens ++ emitSweeps "ballScan" dots ++ emitSweeps "tunnelScan" rings ++
    emitSweeps "waterDac" dac ++
    s!"def plasmaScan : Plasma.Timing 2588 := ⟨{Emit.values plasma.latches.toArray}, {clocks plasma.sweeps}⟩\n"

end AssetCompiler.Timing
