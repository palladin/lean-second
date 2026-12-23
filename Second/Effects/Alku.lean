import Second.Assets
import Second.Scene

namespace Second.Alku

private abbrev Screen := Pixels 320 400

private def panStart := 2656

/-- Hold each column for nine refreshes. The last window coincides with
    the landing background. -/
private def pan (t : Nat) : Fin 321 := ⟨min 320 ((t-panStart)/9), by omega⟩

private def skyPage (sky : Landscape) (t : Nat) : Screen := Id.run do
  let offset := (pan t).val
  let mut out := Vector.replicate (320*400) (0 : UInt8)
  for hy : y in [:150] do
    have : y < 150 := hy.upper
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let p := sky.get ⟨640*y+offset+x, by omega⟩
      let i := 320*(50+2*y)+x
      out := out.set i p (by omega)
      out := out.set (i+320) p (by omega)
  return out

/-- The VGA still scans this page while the landing program loads. -/
def horizon (art : Art) : Screen := skyPage art.sky 5538

private def levels : Vector (Fin 64) 4 := #v[0,10,30,63]

/-- Bits 0–5 address the landscape. Bits 6–7 select a bank of lettering. -/
private def palette (art : Art) (t : Nat) (light : Fin 65) : Palette := Vector.ofFn fun i =>
  let k := i.val%64
  let opacity := levels[i.val/64].val
  if t < panStart then .gray (Color.dac (opacity * light.val / 64)) else
  let sky := if h : 1 ≤ k ∧ k ≤ 3 then Color.gray levels[k] else art.colors[k]
  sky.map fun v =>
    let ink := if opacity == 0 then v.val else (opacity*63 + v.val*(63-opacity))/64
    let fade := min 128 (t-panStart)
    if fade < 128 then Color.dac (v.val * fade / 128)
    else Color.dac (((64-light.val)*v.val + light.val*ink)/64)

private def titleStarts := #v[1126,1687,2129]
private def creditStarts := #v[3223,3781,4339,4897]

private structure Caption where
  slot : Fin 7
  drift : Fin 17
  light : Fin 65

private def caption (t : Nat) : Option Caption := Id.run do
  for i in List.finRange 3 do
    let start := titleStarts[i]
    if start ≤ t && t < start + 428 then
      let age := t-(start+1)
      -- Fade-out loads the unscaled lettering before its first decrement.
      let light := if age < 364 then min 63 age else 428-age
      return some ⟨⟨i.val, by omega⟩, 0, ⟨light, by unfold light; split <;> omega⟩⟩
  for i in List.finRange 4 do
    let start := creditStarts[i]
    if start ≤ t && t < start + 512 then
      let drift := 16 - 2*((t-start)/18)
      let age := t-(start+161)
      return some ⟨⟨i.val+3, by omega⟩, ⟨drift, by omega⟩, ⟨min 64 (min age (343-age)),by omega⟩⟩
  return none

private def draw (art : Art) (t : Fin 5539) : Frame := Id.run do
  let mut out := skyPage art.sky t.val
  let mut light : Fin 65 := 0
  if let some ⟨slot, dx, brightness⟩ := caption t.val then
    light := brightness
    for (point, mask) in art.ink[slot] do
      let i : Fin (320*400) := ⟨point.val+dx.val, by omega⟩
      out := out.set i.val (out.get i ||| mask) i.isLt
  return ⟨320, 400, out, palette art t.val light⟩

def scene (art : Art) : Scene 5539 := Scene.draw (draw art)

end Second.Alku
