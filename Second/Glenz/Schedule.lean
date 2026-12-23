import Second.Glenz.Model

namespace Second.Glenz

/-- The low nibble selects the background or ruby. Bank zero belongs
    to them, so even the first glass bank starts at palette index 16. -/
structure Bank where
  slot : Fin 15
  deriving BEq

def Bank.index (b : Bank) (low : Fin 16) : Fin 256 :=
  ⟨16 * (b.slot.val + 1) + low.val, by omega⟩

inductive Lease where
  | back
  | fresh (bank : Bank)
  | held (bank : Bank)
  deriving BEq

abbrev Layout := Vector Lease 24

def unlit : Layout := .replicate _ .back

private def Lease.owns (b : Bank) : Lease → Bool
  | .back => false
  | .fresh k | .held k => b == k

def exclusive (faces : Layout) : Bool :=
  (List.finRange 15).all fun i => faces.toArray.countP (Lease.owns ⟨i⟩) ≤ 1

/-- Visit in mesh order. A culled face releases its bank immediately.
    Later faces can acquire it, earlier faces cannot borrow it in advance.
    Arbitrary inputs (e.g. sixteen front faces) can exhaust the DAC. -/
def allocate? (previous : Layout) (front : Fin 24 → Bool) : Option Layout := do
  let mut faces := previous
  for i in List.finRange 24 do
    if !front i then
      faces := faces.set i.val .back
    else
      match faces[i] with
      | .fresh k | .held k => faces := faces.set i.val (.held k)
      | .back =>
        let slot ← (List.finRange 15).find? fun j => !faces.any (Lease.owns ⟨j⟩)
        faces := faces.set i.val (.fresh ⟨slot⟩)
  return faces

/-- The palette leases belong to this particular posed mesh. -/
structure Assignment (shape : Pose) where
  layout : Layout
  unique : exclusive layout = true
  covers : (List.finRange 24).all (fun i => (layout[i] != .back) == shape.needsBank i) = true

/-- A long draw spans two refreshes. The palette is already live on
    the first. Only the completed page is scanned on the second. -/
inductive Refresh where
  | finish
  | draw (shape : Pose) (banks : Assignment shape)

private inductive Phase where
  | ready
  | drawing
  | catchUp

/-- Fit the redraw budget in edge crossings. After a missed interrupt
    the pose advances twice as far, increasing the number of changed
    spans to write. The smaller catch-up budget during contraction
    accounts for both rotation and resizing in the Staging capture. -/
private def compile : Option (Vector Refresh drawTicks) := do
  let mut plan := Vector.replicate drawTicks Refresh.finish
  let mut previous := unlit
  let mut phase := Phase.ready
  for t in List.finRange drawTicks do
    match phase with
    | .drawing => phase := .catchUp
    | .ready | .catchUp =>
      let shape := pose t
      let faces ← allocate? previous shape.needsBank
      if ok : exclusive faces = true ∧
          (List.finRange 24).all (fun i => (faces[i] != .back) == shape.needsBank i) = true then
        plan := plan.set t.val (.draw shape ⟨faces,ok.1,ok.2⟩)
      else failure
      previous := faces
      let budget := if let .catchUp := phase then
          if shrink t == 0 then 1750 else 1680
        else 1870
      phase := if shape.work ≥ budget then .drawing else .ready
  return plan

/-- Check the finite choreography when elaborating this module. There is
    no substitute color or allocator failure case in the renderer. -/
def schedule : Vector Refresh drawTicks := compile.get (by native_decide)

end Second.Glenz
