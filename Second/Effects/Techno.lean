import Second.Bytes
import Second.Scene
import Second.Effects.Bars

namespace Second.Techno

/-- Each EGA scanline holds the bitplanes side by side. The two maps
    share a center, so reflecting a quadrant completes both circles. -/
private abbrev Map := Pixels 640 400

private def maps (rings : Bytes 24000) (mask : Bytes 8000) : Map × Map := Id.run do
  let mut base := Vector.replicate (640*400) (0 : UInt8)
  let mut overlay := base
  for h : i in [:640*400] do
    let x := min (i%640) (639-i%640)
    let y := min (i/640) (399-i/640)
    let bit (b : UInt8) := (b >>> (7-x%8).toUInt8) &&& 1
    let plane (p : Fin 3) := bit (rings.get ⟨120*y + 40*p.val + x/8, by omega⟩)
    let top := bit (mask.get ⟨40*y + x/8, by omega⟩)
    base := base.set i (plane 0 ||| (plane 1 <<< 1) ||| (plane 2 <<< 2))
    overlay := overlay.set i (top <<< 3)
  return (base, overlay)

private def chase (n : Nat) : Palette := Vector.ofFn fun i =>
  let light (peak : Nat) :=
    let v := if i.val%8 == n%8 then peak else 0
    Color.dac (if n ≤ 128 then v*n/128 else v+2*(n-128))
  ⟨light 0, light 30, light 40⟩

private def interference (n : Nat) : Palette := Vector.ofFn fun i =>
  let j := (i.val + 8 - n%8) % 8
  let v := if i.val < 8 then (if j == 0 then 30 else 70 - 10*j)
           else (if j == 7 then 30 else 10*j)
  let c : Fin 64 := ⟨min 63 v, by omega⟩
  let g : Fin 64 := ⟨c.val * (if i.val < 8 then 8 else 7) / 9, by split <;> omega⟩
  ⟨c, g, c⟩

private def origin (a : Nat) : Fin 129 :=
  ⟨min 128 (64 + Trig.oscillate (.ofSteps a) 256 / 4).toNat, by omega⟩

/-- A row of the viewport fits at every origin in the larger map. -/
private def scan (base overlay : Map) (n : Nat) : Pixels 320 200 := Id.run do
  let a := 5*n
  let b := 211 + 7*n
  let x₁ := 96 + (origin a).val
  let y₁ := 36 + (origin (a+256)).val
  let y₂ := 36 + (origin (b+256)).val
  let x₂ := 89 + (origin b).val
  let depth := min 15 ((n-350)/16)
  let mut pixels := Vector.replicate (320*200) (0 : UInt8)
  for hy : y in [:200] do
    have : y < 200 := hy.upper
    let wave := Trig.oscillate (.ofSteps (7*(n+1) + 9*(y+1))) 256 / 8
    let shift := (wave * depth).tdiv 15
    let u := min 320 (x₂ + shift).toNat
    let row₁ := 640*(y₁+y) + x₁
    let row₂ := 640*(y₂+y) + u
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let p := base.get ⟨row₁+x, by omega⟩ ||| overlay.get ⟨row₂+x, by omega⟩
      pixels := pixels.set (320*y+x) p (by omega)
  return pixels

private def rings (picture : Bytes 24000) (mask : Bytes 8000) : Scene 1261 Unit :=
  let (base, overlay) := maps picture mask
  let center : Pixels 320 200 := Vector.ofFn fun i =>
    base.get ⟨640*(100+i.val/320) + 160 + i.val%320, by omega⟩
  let first : Pixels 320 200 := Vector.ofFn fun i =>
    if i.val/320 < 100 && i.val%320 < 192 then
      center[i] ||| overlay[640*(100+i.val/320) + 153 + i.val%320]
    else center[i]
  Scene.draw fun t =>
    if t.val < 277 then ⟨320, 200, center, chase (t.val - 16)⟩
    else
      let n := min 980 (t.val - 277)
      let flash := match t.val-1257 with
        | 0 => 0 | 1 => 16 | 2 => 32 | _ => 96
      -- Panning starts immediately. The palette stays put for the first
      -- nine refreshes, then rotates one entry per refresh.
      let pal := (interference (n-9)).map (Color.blend .white flash)
      ⟨320, 200, if n == 0 then first else scan base overlay n, pal⟩

def scene (picture : Bytes 24000) (mask : Bytes 8000) (troll : Logo.Picture) :
    Scene 4006 Bars.State :=
  let opening := rings picture mask
  { start := {}
    step := fun t state =>
      if h : t.val < 1261 then ((opening.step ⟨t.val,h⟩ ()).1,state)
      else if h : t.val < 3407 then Bars.draw ⟨t.val-1261,by omega⟩ state
      else (PanicEnd.entrance troll ⟨t.val-3407,by omega⟩,state) }

end Second.Techno
