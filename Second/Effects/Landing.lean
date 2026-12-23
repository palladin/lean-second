import Second.Effects.Alku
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
  Pixels.ofFn fun i => if i.val%4 == 3 then ship[i] else pad[i]

/-- At the order 11 cue the writer starts sixteen refreshes before scanout.
    The final refresh clears the moving layer for PAM. -/
private def scene (hangar : Animation .landing) (pad : Page) (colors : Palette)
    (costs : Vector (Duration .video) 114) (horizon : Pixels 320 400) : Scene 1555 :=
  let landscape := Vector.ofFn fun i : Fin 256 => colors[192 + i.val%64]
  let switching := transfer horizon pad
  let linear := pad.map (· ||| 192)
  let first := firstPage horizon linear
  let still : Frame := ⟨320, 200, pad, colors⟩
  let schedule := Schedule.scanout 505 16 .pad (Schedule.landing costs)
  let descent : Scene 505 := Scene.draw fun t =>
    match schedule.get t with
    | .pad => still
    | .pose i =>
      let ship := render hangar pad i
      ⟨320,200,if t.val == 504 then clear pad ship else ship,colors⟩
  Scene.hold 70 ⟨320,400,horizon,landscape⟩
    |>.seq (.hold 1 ⟨320,400,switching,landscape⟩)
    |>.seq (.hold 3 ⟨320,200,linear,landscape⟩)
    |>.seq (.hold 3 ⟨320,200,first,landscape⟩)
    |>.seq (.hold 955 ⟨320,200,linear,landscape⟩)
    |>.seq (.hold 17 ⟨320,200,linear,colors⟩)
    |>.seq descent
    |>.seq (.hold 1 still)

/-- The landing starts on ALKU's final horizon and leaves its own pad
    latched for the explosion. Neither cut needs to replay its predecessor. -/
structure Arrival where
  private mk ::
  landscape : Scene 5539
  approach : Scene 1555
  pad : Page
  colors : Palette

def prepare (opening : Alku.Art) (hangar : Animation .landing) (pad : Page) (colors : Palette)
    (costs : Vector (Duration .video) 114) : Arrival :=
  ⟨Alku.scene opening,scene hangar pad colors costs (Alku.horizon opening),pad,colors⟩

end Second.Landing
