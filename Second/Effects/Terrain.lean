import ShowAssets
import Second.Scene
import Second.Trig

namespace Second.Terrain

private def sine (i : Int) := Trig.oscillate (.ofSteps i) 256

private def palette : Palette := Id.run do
  let mut out : Palette := .replicate _ .black
  for hi : i in [:256] do
    let gain (n : Nat) := Color.dac (n*9/6)
    let r := (40 - ((i:Int)-220).natAbs)/3
    let g := ((230-(i:Int)).tdiv 4 + (sine (4*i)).tdiv 32).toNat
    out := out.set (223-i*22/26) ⟨gain r,gain g,gain ((255-i)/3)⟩ (by omega)
  for i in [16:24] do
    out := out.set (255-i) ⟨Color.dac ((i-4)/2),0,0⟩
  return out

private abbrev Buffer := Vector UInt8 65536
private abbrev Page := Pixels 320 200

structure State where
  private heights : Buffer := .replicate _ 0
  private page : Page := .replicate _ 0
  private angle : Fixed .angle 3 := .literal 0
  private x : UInt16 := 0
  private y : UInt16 := 0

/-- The vertical integrator uses Q16 with the words swapped, so the
    fractional carry feeds back into the low word. Register wraparound
    here and on the two wave addresses is part of the effect. -/
private structure Register (kind : Kind) where
  bits : UInt32

private def register (units : Int) (h : -130 ≤ units ∧ units < 192 := by decide) : Register u :=
  let input : BoundedFixed u 0 (-130) 191 := .ofScaled units
  let scale := BoundedFixed.constant (u := .scalar) (f := 0) 2560
  let fixed := (input.scale scale).toInt32.whole.toUInt32
  ⟨(fixed <<< 16) ||| (fixed >>> 16)⟩

@[inline] private def height (z : Register .world) := z.bits.toUInt16.toInt16

-- One ray step converts vertical speed to a displacement.
@[inline] private def displacement (dz : Register .velocity) : Register .world := ⟨dz.bits⟩

@[inline] private def integrate (a b : Register u)
    (twice := false) (carry := false) (decrement := false) : Register u :=
  let first := a.bits + b.bits + carry.toUInt32
  let (sum,overflow) := if twice then
      let second := first + b.bits + (decide (first < a.bits)).toUInt32
      (second, decide (second < first))
    else (first, decide (first < a.bits))
  let low := sum.toUInt16 + overflow.toUInt16 - decrement.toUInt16
  ⟨(sum &&& 0xffff0000) ||| low.toUInt32⟩

private def slope : Register .velocity := register 1
private def triple : Register .velocity := register 3

private def ripple : Vector UInt16 192 := Vector.ofFn fun i =>
  (Trig.oscillate (.ofSteps (16*i.val)) 16 - 240).toInt16.toUInt16

/-- Intersect a single ray with the moving height field, from near to far.
    The second half takes double steps. Each run of three visible pixels
    changes the slope once, with a shorter step for the last one or two. -/
private def march (buf : Buffer) (x y dx dy dest : UInt16) : Buffer := Id.run do
  let mut out := buf
  let mut pos := dest
  let mut px := x
  let mut py := y
  let mut z : Register .world := register 0
  let mut dz : Register .velocity := register (-130)
  for h : k in [:128] do
    have : k < 128 := h.upper
    let far := decide (k ≥ 64)
    let j := if far then 2*k-64 else k
    have : j < 192 := by unfold j; split <;> omega
    px := px + (if far then 2*dx else dx)
    py := py + (if far then 2*dy else dy)
    let surface := Embedded.waveX.get px.toFin + Embedded.waveY.get py.toFin + ripple[j]
    if height z < surface.toInt16 then
      -- Lighting adds in a byte before losing the low bit.
      let light := UInt8.ofNatLT (140-j/8) (by unfold UInt8.size; omega)
      let index := (surface.toUInt8 + light) >>> 1
      let rise : Register .world := register j (by omega)
      for _ in [:137] do
        let mut last : Fin 3 := 0
        for hi : i in [:3] do
          z := integrate z rise
          out := out.set pos.toNat index pos.toNat_lt
          pos := pos-160
          last := ⟨i,hi.upper⟩
          if height z ≥ surface.toInt16 then break
        dz := match last with
          | 0 => integrate dz slope (carry := decide ((height z).toUInt16 < surface))
          | 1 => integrate dz slope (twice := true)
          | 2 => integrate dz triple
        if height z ≥ surface.toInt16 then break
    z := integrate z (displacement dz) (twice := far) (decrement := true)
  return out

private def reveal (buf : Buffer) (line : Fin 169) : Page := Id.run do
  let offset := line.val
  let mut out : Page := .replicate _ 0
  for hy : y in [:130-offset] do
    have : y < 130-offset := hy.upper
    for hx : x in [:160] do
      have : x < 160 := hx.upper
      let value := buf[(y+60)*160 + (x%2)*80 + x/2]
      let p := 320*(70+offset+y)+2*x
      out := out.set p value (by omega)
      out := out.set (p+1) value (by omega)
  return out

private def columnStart (i : Fin 160) : UInt16 :=
  UInt16.ofNatLT (199*160 + (i.val%2)*80 + i.val/2) (by unfold UInt16.size; omega)

-- The offset moves by a scanline per refresh. The ray marcher
-- publishes a new page only every third refresh.
private def offset (step : Fin 668) : Fin 169 :=
  let elapsed := 3*(step.val+1)
  ⟨(149-elapsed)+(elapsed-1836),by omega⟩

private def spin (n : Nat) : Fixed .angle 3 := .literal ((sine (4*n)).tdiv 15) rfl

private def draw (state : State) (step : Fin 668) : State := Id.run do
  let angle := state.angle + spin (step.val+1)
  let a := (angle.down 0).whole
  let fx := 160*sine a
  let fy := 160*sine (a+433)
  let rx := sine (a+256)
  let ry := -sine (a+177)
  let mut heights := state.heights
  for hi : i in [:160] do
    let delta (f r : Int) := ((f+r*((i:Int)-80)).tdiv 256).toInt16.toUInt16 &&& 0xfffe
    heights := march heights state.x state.y (delta fx rx) (delta fy ry) (columnStart ⟨i,hi.upper⟩)
  let page := reveal heights (offset step)
  for hi : i in [68*160:98*160] do
    have : i < 98*160 := hi.upper
    heights := heights.set i 0 (by omega)
  let move (p : UInt16) (d : Int) := p + ((d.tdiv 256)*4).toInt16.toUInt16
  return ⟨heights,page,angle,move state.x fx,move state.y fy⟩

def scene : Scene 2060 :=
  Scene.stateful ({} : State) fun t state =>
    let clock := t.val-26
    let next := if h : 0 < clock ∧ clock ≤ 2004 ∧ clock%3 = 0 then
        draw state ⟨clock/3 - 1,by omega⟩
      else state
    (⟨320,200,next.page,palette⟩,next)

end Second.Terrain
