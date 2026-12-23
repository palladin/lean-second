import Second.Scene
import Second.Display
import Second.Flight.Schedule
import Second.Flight.Render

namespace Second.Landing
open Flight

/-- The pad replaces only the scanned prefix of the last tall frame.
    All four palette banks still show the same six-bit landscape. -/
private def transfer (old : Pixels 320 400) (pad : Page) : Pixels 320 400 :=
  Display.lastTallScan (fun i => pad[i.val] &&& 63) old.get

/-- The final plane still holds sixteen landscape bytes on row 185
    for three refreshes before the landing program finishes copying. -/
private def firstPage (old : Pixels 320 400) (linear : Page) : Page :=
  linear.mapIdx fun i p =>
    if h : 185*320 ≤ i ∧ i < 185*320+64 ∧ i%4 == 3 then
      old[278*320+160+(i-185*320)] ||| 192
    else p

/-- The final clear runs in plane order. The last plane survives until
    the next refresh. -/
private def clear (pad ship : Page) : Page :=
  Vector.ofFn fun i => if i.val%4 == 3 then ship[i] else pad[i]

/-- At the order 11 cue the writer starts sixteen refreshes before scanout.
    The final refresh clears the moving layer for PAM. -/
def scene (hangar : Animation .landing) (pad : Page) (colors : Palette)
    (costs : Vector (Duration .video) 114) (horizon : Pixels 320 400) : Scene 1555 :=
  let landscape := Vector.ofFn fun i : Fin 256 => colors[192 + i.val%64]
  let switching := transfer horizon pad
  let linear := pad.map (· ||| 192)
  let first := firstPage horizon linear
  let still : Frame := ⟨320, 200, pad, colors⟩
  let schedule := Schedule.scanout 505 16 .pad (Schedule.landing costs)
  Scene.draw fun t =>
    if t.val < 70 then ⟨320,400,horizon,landscape⟩
    else if t.val == 70 then ⟨320,400,switching,landscape⟩
    else if t.val < 74 then ⟨320,200,linear,landscape⟩
    else if t.val < 77 then ⟨320,200,first,landscape⟩
    else if t.val < 1049 then ⟨320,200,linear,if t.val < 1032 then landscape else colors⟩
    else if h : t.val < 1554 then
      match schedule.get ⟨t.val-1049, by omega⟩ with
      | .pad => still
      | .pose i =>
        let ship := render hangar pad i
        ⟨320, 200, if t.val == 1553 then clear pad ship else ship, colors⟩
    else still

end Second.Landing
