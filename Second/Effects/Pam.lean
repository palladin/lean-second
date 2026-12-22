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

/-- The landing pad stays visible through the lead-in. The projector
    advances every fourth tick and uses the first 40 of the 42 packets. -/
def scene (art : Art) (landing : Frame) : Scene 379 :=
  Scene.stateful ((.replicate _ 0, .replicate _ 0) : State) fun t pages =>
    if t.val < 196 then (landing, pages) else
    let next := if h : 200 ≤ t.val ∧ t.val ≤ 356 ∧ t.val%4 = 0 then
        let packet := art.packets.get ⟨(t.val-200)/4, by omega⟩
        (paint pages.2 packet, pages.1)
      else pages
    let weight := 2 * flash ((t.val-197)/4)
    (⟨320, 200, next.1, art.colors.map (Color.blend .white weight)⟩, next)

end Second.Pam
