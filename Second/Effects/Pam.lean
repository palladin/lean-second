import Second.Assets
import Second.Display
import Second.Effects.Landing

namespace Second.Pam

private abbrev Page := Pixels 320 200

private def paint (page : Page) (strokes : Array Stroke) : Page := Id.run do
  let mut result := page
  for run in strokes do
    for hi : i in [run.start:run.start+run.count] do
      result := result.set i run.color (Nat.lt_of_lt_of_le hi.upper run.fits)
  return result

private def flash : Vector (Fin 64) 42 :=
  let darken : Vector (Fin 64) 8 := #v[63,32,16,8,4,2,1,0]
  let brighten : Vector (Fin 64) 12 := #v[1,2,4,6,9,14,20,28,37,46,56,63]
  darken ++ Vector.replicate 22 (0 : Fin 64) ++ brighten

structure State where
  pages : Display.Bank 2 := .clear
  front : Fin 2 := 0

def State.visible (s : State) := (s.pages.latch s.front).scan
def State.hidden (s : State) := (s.pages.latch (s.front+1)).scan

private def State.flip (s : State) (strokes : Array Stroke) : State :=
  let back := s.front+1
  let ready := (s.pages.begin back).rasterize (paint · strokes)
  ⟨s.pages.commit ready, back⟩

/-- Packet decompression can miss the first retrace in a four-tick slot.
    The palette write for the first packet follows its flip by one tick. -/
private def delay (slot : Fin 40) : Fin 3 :=
  if slot == 39 then 2 else if slot == 1 || slot.val ≥ 29 then 1 else 0

private def project (art : Art) (pages : State) (t : Fin 379) : State × Fin 42 :=
  if t.val < 200 then (pages, 0)
  else if h : t.val < 360 then
    let slot : Fin 40 := ⟨(t.val-200)/4, by omega⟩
    let latch := (delay slot).val
    let next := if t.val%4 == latch then pages.flip art.packets[slot.val] else pages
    let dac := if slot == 0 then 1 else latch
    let age := slot.val + if t.val%4 ≥ dac then 1 else 0
    (next, ⟨age,by unfold age; split <;> omega⟩)
  else (pages, 41)

/-- The landing pad stays visible through the lead-in. The projector
    advances every fourth tick and uses the first 40 of the 42 packets. -/
def scene (art : Art) (arrival : Landing.Arrival) : Scene 379 :=
  Scene.stateful ({} : State) fun t pages =>
    if t.val < 195 then (⟨320,200,arrival.pad,arrival.colors⟩, pages) else
    let (next, age) := project art pages t
    let weight := 2 * flash[age].val
    (⟨320, 200, next.visible, art.colors.map (Color.blend .white weight)⟩, next)

end Second.Pam
