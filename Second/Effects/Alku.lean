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
  if t == 5536 then
    for hx : x in [:224] do
      have : x < 224 := hx.upper
      out := out.set (399*320+96+x) (sky.get ⟨offset+x, by omega⟩) (by omega)
  return out

/-- The VGA still scans this page while the landing program loads. -/
def horizon (art : Art) : Screen := skyPage art.sky 5538

private def level (bank : Nat) : Nat :=
  match bank with | 0 => 0 | 1 => 10 | 2 => 30 | _ => 63

private def dac (n : Nat) : Fin 64 := ⟨min 63 n, by omega⟩

/-- Bits 0–5 address the landscape. Bits 6–7 select a bank of lettering. -/
private def palette (art : Art) (t light : Nat) : Palette := Vector.ofFn fun i =>
  let k := i.val%64
  let opacity := level (i.val/64)
  if t < panStart then .gray (dac (opacity * light / 64)) else
  let sky := if 1 ≤ k && k ≤ 3 then Color.gray (dac (level k)) else art.colors[k]
  sky.map fun v =>
    let ink := if opacity == 0 then v.val else (opacity*63 + v.val*(63-opacity))/64
    let fade := min 128 (t-panStart)
    if fade < 128 then dac (v.val * fade / 128)
    else dac (((64-light)*v.val + light*ink)/64)

private def titleStarts := #v[1126,1687,2129]
private def creditStarts := #v[3223,3781,4339,4897]

private def caption (t : Nat) : Option (Fin 7 × Fin 17 × Nat) := Id.run do
  for i in List.finRange 3 do
    let start := titleStarts[i]
    if start ≤ t && t < start + 427 then
      let age := t-(start+1)
      return some (⟨i.val, by omega⟩, 0, min 63 (min age (428-age)))
  for i in List.finRange 4 do
    let start := creditStarts[i]
    if start ≤ t && t < start + 512 then
      let drift := 16 - 2*((t-start)/18)
      let age := t-(start+162)
      return some (⟨i.val+3, by omega⟩, ⟨drift, by omega⟩, min 64 (min age (343-age)))
  return none

private def draw (art : Art) (t : Fin 5539) : Frame := Id.run do
  let mut out := skyPage art.sky t.val
  let mut light := 0
  if let some (slot, dx, brightness) := caption t.val then
    light := brightness
    for (point, mask) in art.ink[slot] do
      let i : Fin (320*400) := ⟨point.val+dx.val, by omega⟩
      out := out.set i.val (out.get i ||| mask) i.isLt
  return ⟨320, 400, out, palette art t.val light⟩

def scene (art : Art) : Scene 5539 := Scene.draw (draw art)

end Second.Alku
