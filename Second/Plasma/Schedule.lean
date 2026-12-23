import Second.Scanout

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

/-- A vertical interrupt can fall between the three earlier parameter
    reads and the last read. A split latch survives until the next pass. -/
inductive Latch where
  | normal | stale | interrupted | resumed
  deriving BEq

def Latch.decode : Fin 4 → Latch
  | 0 => .normal
  | 1 => .stale
  | 2 => .interrupted
  | 3 => .resumed

structure Exposure where
  latch : Latch
  limits : Vector (Scanout.Deadline passWork) 140

abbrev Scan := Vector Exposure 4

/-- Each pass visits one line of each adjacent pair. -/
def Exposure.rowStores (e : Exposure) (row : Fin 280) : Fin (storesPerRow+1) :=
  let pair : Fin 140 := ⟨row.val / 2, by omega⟩
  let ready := e.limits[pair].val - storesPerRow * pair.val
  ⟨min storesPerRow ready, by omega⟩

structure Timing (ticks : Nat) where
  latches : Vector (Fin 4) (ticks*4)
  sweeps : Scanout.Timing passWork (ticks*4) 140

def Timing.scan (timing : Timing ticks) (tick : Fin ticks) : Scan :=
  Vector.ofFn fun pass =>
    let i : Fin (ticks*4) := ⟨4*tick.val + pass.val, by omega⟩
    ⟨Latch.decode timing.latches[i], timing.sweeps[i].lines⟩

end Second.Plasma
