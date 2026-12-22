import Second.Assets
import Second.Scene
import Second.Effects.Bars

namespace Second.Techno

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

private def rings (maps : Maps) : Scene 1261 :=
  let ⟨base, overlay⟩ := maps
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

def scene (maps : Maps) (troll : Logo.Picture)
    (period : Period .source) : Scene 4006 :=
  (rings maps)
    |>.seq (Bars.scene period)
    |>.seq (Scene.draw (PanicEnd.entrance troll))

end Second.Techno
