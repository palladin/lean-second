import Second.Assets
import Second.Scene

namespace Second.Pam

private abbrev Page := Pixels 320 200

private def paint (page : Page) (strokes : Array Stroke) : Page := Id.run do
  let mut result := page
  for run in strokes do
    for hi : i in [run.start:run.start+run.count] do
      result := result.set i run.color (Nat.lt_of_lt_of_le hi.upper run.fits)
  return result

private def flash (age : Nat) : Nat :=
  if h : age < 8 then #v[63,32,16,8,4,2,1,0][age]
  else if age < 30 then 0
  else #v[1,2,4,6,9,14,20,28,37,46,56,63][min 11 (age-30)]'(by omega)

abbrev State := Page × Page

/-- Packet decompression can miss the first retrace in a four-tick slot.
    The palette write for the first packet follows its flip by one tick. -/
private def delay (slot : Fin 40) : Fin 3 :=
  if slot == 39 then 2 else if slot == 1 || slot.val ≥ 29 then 1 else 0

private def project (art : Art) (pages : State) (t : Fin 379) : State × Nat :=
  if t.val < 200 then (pages, 0)
  else if h : t.val < 360 then
    let slot : Fin 40 := ⟨(t.val-200)/4, by omega⟩
    let latch := (delay slot).val
    let next := if t.val%4 == latch then
        (paint pages.2 art.packets[slot.val], pages.1)
      else pages
    let dac := if slot == 0 then 1 else latch
    (next, slot.val + if t.val%4 ≥ dac then 1 else 0)
  else (pages, 41)

/-- The landing pad stays visible through the lead-in. The projector
    advances every fourth tick and uses the first 40 of the 42 packets. -/
def scene (art : Art) (landing : Frame) : Scene 379 :=
  Scene.stateful ((.replicate _ 0, .replicate _ 0) : State) fun t pages =>
    if t.val < 195 then (landing, pages) else
    let (next, age) := project art pages t
    let weight := 2 * flash age
    (⟨320, 200, next.1, art.colors.map (Color.blend .white weight)⟩, next)

end Second.Pam
