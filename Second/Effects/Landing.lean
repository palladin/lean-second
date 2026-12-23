import Second.Scene
import Second.Display
import Second.Flight.Schedule
import Second.Flight.Render

namespace Second.Landing
open Flight

/-- During the mode switch, the upper half already holds the new page.
    The lower half is still scanned at the 704-pixel landscape stride.
    The captured start address wraps after 256 KiB across the four planes.
    All four palette banks show the same six-bit landscape at this point. -/
private def transfer (old : Pixels 320 400) (pad : Page) : Pixels 320 400 :=
  Vector.ofFn fun i =>
    let y := i.val / 320
    let x := i.val % 320
    let address := 73248 + 704*y + x
    if first : i.val < 64000 then pad[i.val] &&& 63
    else if before : address < Display.Aperture.planar.size then
      old[i.val + 10*320]'(by change address < 262144 at before; omega)
    else Display.Aperture.read .planar pad address &&& 63

/-- In the first linear scan the bottom 16 lines still have only plane
    three enabled. Its leading 16 bytes retain the landscape. -/
private def firstPage (old : Pixels 320 400) (linear : Page) : Page :=
  Vector.ofFn fun i =>
    if i.val < 184*320 then linear[i]
    else if i.val%4 != 3 then 0
    else if i.val < 184*320+64 then old[278*320+160+(i.val-184*320)] ||| 192
    else linear[i]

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
    else if t.val < 74 then ⟨320,400,switching,landscape⟩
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
