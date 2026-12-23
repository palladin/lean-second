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
  let radius := BoundedFixed.constant (u := .pixel) (f := 0) 64
  (radius.add ((radius.scale (Trig.sin (.ofSteps a))).down 0)).toFin 129

private def ripple (n y : Nat) : Fin 321 :=
  let x := (BoundedFixed.constant (u := .pixel) (f := 0) 89).add
    (.ofFin (origin (211+7*n)))
  let depth : BoundedFixed .scalar 0 0 15 := .ofScaled (min 15 ((n-350)/16) : Nat)
  let phase := Trig.sin (.ofSteps (7*(n+1) + 9*(y+1)))
  let radius := BoundedFixed.constant (u := .pixel) (f := 0) 32
  -- The shift rounds down before the signed division truncates.
  let wave := (radius.scale phase).down 0
  (x.add ((wave.scale depth).divBy 15)).toFin 321

/-- A row of the viewport fits at every origin in the larger map. -/
private def scan (base overlay : Map) (n : Nat) : Pixels 320 200 := Id.run do
  let a := 5*n
  let b := 211 + 7*n
  let x₁ := 96 + (origin a).val
  let y₁ := 36 + (origin (a+256)).val
  let y₂ := 36 + (origin (b+256)).val
  let mut pixels := Vector.replicate (320*200) (0 : UInt8)
  for hy : y in [:200] do
    have : y < 200 := hy.upper
    let u := (ripple n y).val
    let row₁ := 640*(y₁+y) + x₁
    let row₂ := 640*(y₂+y) + u
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let p := base.get ⟨row₁+x, by omega⟩ ||| overlay.get ⟨row₂+x, by omega⟩
      pixels := pixels.set (320*y+x) p (by omega)
  return pixels

/-- The display start moves down one row after the last overlay write.
    Reconstruct just the newly exposed row of plane three. Each previous
    pass wrote 44 bytes from a byte-aligned destination. -/
private def flashPage (base overlay : Map) : Pixels 320 200 := Id.run do
  let x := 96 + (origin (5*980)).val
  let y := 36 + (origin (5*980+256)).val + 200
  let pixels := scan base overlay 980
  let mut line : Vector UInt8 320 := Vector.ofFn fun i => base[640*y+x+i.val]
  for n in [1:981] do
    let left := 96 + (origin (5*n)).val
    let top := 36 + (origin (5*n+256)).val
    let row := y-top
    if h : row < 200 then
      let src := 640*(36+(origin (211+7*n+256)).val+row) + (ripple n row).val
      let first := left/8*8
      for hi : i in [first-x:min 320 (first+352-x)] do
        have : i < min 320 (first+352-x) := hi.upper
        let addr := src+x+i-left
        line := line.set i (base[640*y+x+i] ||| overlay[addr]) (by omega)
  return pixels.extract 320 64000 ++ line

private def rings (maps : Maps) : Scene 1261 :=
  let ⟨base, overlay⟩ := maps
  let last := flashPage base overlay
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
      ⟨320, 200, if n == 0 then first else if flash > 0 then last else scan base overlay n, pal⟩

def scene (maps : Maps) (troll : Logo.Picture)
    (period : Period .source) : Scene 4006 :=
  (rings maps)
    |>.seq (Bars.scene period)
    |>.seq (Scene.draw (PanicEnd.entrance troll))

end Second.Techno
