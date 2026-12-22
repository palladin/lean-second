import Second.Video

namespace Second.Flight

abbrev Page := Pixels 320 200

/-- The scan converter keeps the palette index in the high byte.
    A difference of shades is signed, even across a byte boundary. -/
structure Intensity where
  private mk ::
  private bits : UInt16

namespace Intensity

def index (c : UInt8) : Intensity := ⟨c.toUInt16 <<< 8⟩
def sample (c : Intensity) : UInt8 := (c.bits >>> 8).toUInt8
def delta (a b : Intensity) : Int := (a.bits - b.bits).toInt16.toInt
def advance (c : Intensity) (amount : Int) : Intensity := ⟨c.bits + amount.toInt16.toUInt16⟩

end Intensity

structure Projected where
  x : Int
  y : Int
  ink : Intensity

namespace Raster

inductive Axis where
  | x | y

private def coord (p : Projected) : Axis → Int
  | .x => p.x
  | .y => p.y

/-- Clip from the smaller coordinate. Quantize the fraction to Q14
    before applying it to the other coordinate and the shade. -/
private def cut (axis : Axis) (edge : Int) (a b : Projected)
    (lo : coord a axis ≤ edge) (hi : edge ≤ coord b axis)
    (strict : coord a axis < coord b axis) : Projected :=
  let length := (coord b axis - coord a axis).toNat
  let offset := (edge - coord a axis).toNat
  let f : Fin 16385 := ⟨offset * 16384 / length, by
    have := Nat.mul_le_mul_right 16384 (show offset ≤ length by omega)
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    omega⟩
  let scale (d : Int) := (d * f.val) / 16384
  let shade := a.ink.advance (scale (b.ink.delta a.ink))
  match axis with
  | .x => ⟨edge, a.y + scale (b.y-a.y), shade⟩
  | .y => ⟨a.x + scale (b.x-a.x), edge, shade⟩

/-- Coincident intersections keep the first emitted shade. -/
private def append (points : Array Projected) (p : Projected) : Array Projected :=
  if h : 0 < points.size then
    let q := points[points.size-1]
    if p.x == q.x && p.y == q.y then points else points.push p
  else points.push p

private def clip (ps : Array Projected) (axis : Axis) (edge : Int) (lower : Bool) :
    Array Projected := Id.run do
  let inside (p : Projected) := if lower then decide (edge ≤ coord p axis)
                               else decide (coord p axis ≤ edge)
  if ps.all inside then return ps
  if h : 0 < ps.size then
    let mut prev := ps[0]
    let mut visible := inside prev
    let mut out := #[]
    for i in [:ps.size] do
      let cur := ps[(i+1)%ps.size]'(Nat.mod_lt _ h)
      if visible then out := append out prev
      -- A boundary point continues a visible edge. Entering from the
      -- outside requires a point strictly inside the clipping plane.
      let next := inside cur && (visible || coord cur axis != edge)
      if visible != next then
        if ab : coord prev axis ≤ edge ∧ edge ≤ coord cur axis ∧ coord prev axis < coord cur axis then
          out := append out (cut axis edge prev cur ab.1 ab.2.1 ab.2.2)
        else if ba : coord cur axis ≤ edge ∧ edge ≤ coord prev axis ∧ coord cur axis < coord prev axis then
          out := append out (cut axis edge cur prev ba.1 ba.2.1 ba.2.2)
      prev := cur
      visible := next
    return out
  return #[]

/-- VISU clips vertically before horizontally. The right and bottom
    edges are valid intersections but lie outside the half-open fill. -/
def viewport (ps : Array Projected) : Array Projected :=
  clip (clip (clip (clip ps .y 25 true) .y 174 false) .x 0 true) .x 319 false

private structure Hit where
  x : Fin 320
  ink : Intensity

/-- Start half a pixel in, divide once per edge and advance before
    sampling. Signed division truncates, the final shift rounds down. -/
private def hit (a b : Projected) (y : Nat) (_crosses : a.y ≤ y ∧ y < b.y) : Hit :=
  let height := b.y - a.y
  let rows := (y:Int) + 1 - a.y
  let step := ((b.x-a.x)*65536).tdiv height
  let x := a.x + (32768 + rows*step)/65536
  let dc := (b.ink.delta a.ink).tdiv height
  ⟨⟨min 319 x.toNat,by omega⟩, a.ink.advance (rows*dc)⟩

/-- The VGA fill works in pairs, with odd end pixels painted separately.
    Gentle gradients share four pixels, steep gradients resolve every pixel. -/
private def gradient (a b : Hit) : Nat → UInt8 :=
  let first := (a.x.val+1)/2
  let last := b.x.val/2
  let pairs := last - first
  let reciprocal := min 65535 (65536 / max 1 pairs)
  let delta := a.ink.delta b.ink
  let step := (delta * reciprocal).tdiv 65536
  fun x =>
    if x < 2*first then a.ink.sample
    else if x ≥ 2*last then b.ink.sample
    else
      let i := x/2-first
      let offset := if step.natAbs ≥ 400 then (step/2)*(2*last-x-1 : Nat)
        else if step.natAbs ≥ 128 || pairs < 4 then step*(pairs-i-1 : Nat)
        else 2*step*((pairs/2 : Nat) - ((i+first%2)/2 : Nat) - 1 : Int)
      (b.ink.advance offset).sample

private def span (page : Page) (y : Fin 200) (a b : Hit) : Page := Id.run do
  let sample := gradient a b
  let mut out := page
  for hx : x in [a.x.val:b.x.val] do
    have : x < b.x.val := hx.upper
    out := out.set (320*y.val+x) (sample x) (by omega)
  return out

/-- Follow one side from the top vertex. The original filler stops at
    the first upward turn on either side, even on a concave outline. -/
private def side (ps : Array Projected) (top : Fin ps.size) (forward : Bool) : Array Hit := Id.run do
  let mut i := top
  let mut hits := #[]
  for _ in [:ps.size] do
    let j : Fin ps.size :=
      ⟨(i.val + if forward then 1 else ps.size-1) % ps.size, Nat.mod_lt _ (Nat.zero_lt_of_lt top.isLt)⟩
    let a := ps[i]
    let b := ps[j]
    if b.y < a.y then break
    for h : y in [a.y.toNat:b.y.toNat] do
      have : a.y.toNat ≤ y := h.lower
      have : y < b.y.toNat := h.upper
      hits := hits.push (hit a b y (by omega))
    i := j
  return hits

def fill (page : Page) (polygon : Array Projected) : Page := Id.run do
  let points := viewport polygon
  if h : 3 ≤ points.size then
    let mut top : Fin points.size := ⟨0,by omega⟩
    for hi : i in [1:points.size] do
      have : i < points.size := hi.upper
      if points[i].y < points[top].y then top := ⟨i,this⟩
    let y := points[top].y.toNat
    let left := side points top false
    let right := side points top true
    let mut out := page
    for h : row in [:min (174-y) (min left.size right.size)] do
      have : row < min (174-y) (min left.size right.size) := h.upper
      have l : row < left.size := (Nat.lt_min.mp (Nat.lt_min.mp this).2).1
      have r : row < right.size := (Nat.lt_min.mp (Nat.lt_min.mp this).2).2
      let a := left[row]'l
      let b := right[row]'r
      let line : Fin 200 := ⟨y+row,by omega⟩
      out := if a.x < b.x then span out line a b else span out line b a
    return out
  return page

end Raster
end Second.Flight
