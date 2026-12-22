import Second.Scene
import Second.Bytes

namespace Second.Pam

private abbrev Page := Pixels 320 200

private structure Stroke where
  start : Nat
  count : Nat
  color : UInt8
  fits : start + count ≤ 320*200

private abbrev Packets := Vector (Array Stroke) 42

/-- Each packet edits the page displayed two pictures ago. A negative
    count skips unchanged pixels. A zero command ends a complete page. -/
private def unpack (src : ByteArray) : Option Packets := do
  let mut frames := #[]
  let mut runs := #[]
  let mut input := 0
  let mut offset := 0
  for _ in [:src.size] do
    if input ≥ src.size then break
    let op := (← src[input]?).toNat
    input := input+1
    if op == 0 then
      guard (offset == 320*200)
      frames := frames.push runs
      runs := #[]
      offset := 0
      input := (input+15)/16*16
    else if op ≥ 128 then
      offset := offset + (256-op)
    else if fits : offset + op ≤ 320*200 then
      let color ← src[input]?
      runs := runs.push (⟨offset, op, color, fits⟩ : Stroke)
      input := input+1
      offset := offset+op
    else failure
  guard (offset == 0 && input ≥ src.size)
  if h : frames.size = 42 then some ⟨frames,h⟩ else none

structure Art where
  private packets : Packets
  private colors : Palette

def prepare (src : Bytes 324625) (colors : Palette)
    (complete : (unpack src.data).isSome := by native_decide) : Art :=
  ⟨(unpack src.data).get complete, colors⟩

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
