import Second.Assets

namespace Second.Plasma

/-- Each pass fixes its oscillator parameters once and writes two of
    the VGA planes on alternate lines. K and L are the two wave layers. -/
inductive Pass where
  | kEven | lOdd | kOdd | lEven
  deriving BEq

def Pass.index : Pass → Fin 4
  | .kEven => 0
  | .lOdd => 1
  | .kOdd => 2
  | .lEven => 3

-- A store updates four adjacent plane bytes. The writer emits 84
-- columns per row, including the extra group for horizontal panning.
abbrev storesPerRow := 21
abbrev passWork := 140 * storesPerRow
private abbrev loopWork := 4 * passWork + 5

/-- Number of passes that have already latched a phase. A write in
    flight keeps its parameters across a vertical interrupt. -/
private def started (work : Nat) : Nat :=
  4 * (work / loopWork) + min 4 ((work % loopWork + passWork - 1) / passWork)

private structure Writer where
  previous : Nat
  current : Nat

/-- At the first full field the writer is 20 stores into its third
    pass. The initial four passes all have the incoming phase. -/
private def Writer.initial : Writer :=
  let start := 2*passWork + 20
  ⟨start,loopWork + start⟩

structure Scan where
  private mk ::
  private previous : Nat
  private first : Nat
  private deadlines : Vector Nat 4

/-- The display samples four 100-line bands. Estimate their times
    backwards from the next interrupt. The last band loses 251 units
    to interrupt service. All work counts use the same writer clock. -/
private def Writer.advance (s : Writer) (cost : Budget) : Scan × Writer :=
  let finish := s.current + cost.refresh
  let deadlines := Vector.ofFn fun band : Fin 4 =>
    finish - ((3-band.val)*cost.half/2 - 251)
  (⟨started s.previous,started s.current,deadlines⟩,⟨s.current,finish⟩)

def schedule (costs : Vector Budget n) : Vector Scan n :=
  let step (cost : Budget) : StateM Writer Scan := fun writer => writer.advance cost
  (costs.mapM step).run' Writer.initial

/-- The readable prefix of the pass has the new phase. If the last
    refresh missed this pass, its suffix is still two phases old. -/
structure Exposure where
  ready : Fin (passWork+1)
  stale : Bool

/-- Every pass visits one line of each adjacent pair. -/
def Exposure.rowStores (e : Exposure) (row : Fin 280) : Fin (storesPerRow+1) :=
  ⟨min storesPerRow (e.ready.val - storesPerRow*(row.val/2)),by omega⟩

def Scan.exposure (s : Scan) (band : Fin 4) (pass : Pass) : Exposure :=
  let n := s.first + (pass.index.val + 4 - s.first%4)%4
  let start := n/4*loopWork + n%4*passWork
  let stores := s.deadlines[band] - start
  ⟨⟨min passWork stores, by omega⟩, n < s.previous+4⟩

end Second.Plasma
