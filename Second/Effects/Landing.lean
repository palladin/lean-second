import Second.Scene
import Second.Flight.Render

namespace Second.Landing
open Flight

/-- The display starts sixteen refreshes behind a four-page writer. Once
    the first three pages have been queued, the next page becomes writable
    one refresh after the oldest one is shown. Substituting that release
    time into the moving average leaves only the previous three starts. -/
def visible (elapsed : Fin 505) : Fin 505 := Id.run do
  if elapsed.val < 3 then return elapsed
  let mut oldest := 0
  let mut middle := 1
  let mut newest := 2
  let mut frame : Fin 505 := 3
  for _ in [:elapsed.val] do
    let hold := max 1 ((18 + oldest - newest)/2)
    let next := frame.val + hold
    if h : next ≤ elapsed.val then
      oldest := middle
      middle := newest
      newest := frame.val
      frame := ⟨next, by omega⟩
    else break
  return frame

private def schedule := Vector.ofFn visible

/-- The order 11 cue arrives at local tick 1033. After the page lead,
    pose numbers are one-based. The final refresh clears the moving layer,
    leaving the same landing pad that PAM inherits. -/
def scene (hangar : Animation .landing) (pad : Page) (colors : Palette) : Scene 1555 Unit :=
  let still : Frame := ⟨320, 200, pad, colors⟩
  Scene.draw fun t =>
    if h : 1049 < t.val ∧ t.val < 1554 then
      let f := schedule.get ⟨t.val-1049, by omega⟩
      ⟨320, 200, render hangar pad ⟨f.val-1, by change f.val-1 < 521; omega⟩, colors⟩
    else still

end Second.Landing
