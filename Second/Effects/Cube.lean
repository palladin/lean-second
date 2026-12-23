import ShowAssets
import Second.Geometry
import Second.Scene
import Second.Display
import Second.Trig

namespace Second.Cube

open Geometry

/-- The spline uses 8192 steps per turn, independently of the Q10
    oscillator used by the texture. -/
private structure Angle13 where
  phase : Fin 8192

private def angle (steps : Int) : Angle13 := ⟨⟨(steps%8192).toNat,by omega⟩⟩
private def Angle13.sin (a : Angle13) := Embedded.angles[a.phase].toInt
private def Angle13.cos (a : Angle13) := Embedded.angles[a.phase + 2048].toInt

private structure Rotation where
  x : Angle13
  y : Angle13
  z : Angle13

private structure Light where
  latitude : Angle13
  longitude : Angle13

private structure Camera where
  translation : Vec .camera
  rotation : Rotation
  light : Light

/-- The texture oscillator has 512 steps and a peak of 127. Its signed
    samples are quantized independently of the Q15 camera angles. -/
private def wave := Trig.sineTable 127 0

private def sample (n : Nat) : Int := wave[(2*n)%1024].whole

private def offsets : Vector Int 256 := Vector.ofFn fun i => sample (2*i.val)

private def ripples : Vector (Fin 64) 512 := Vector.ofFn fun i =>
  let quarter := BoundedFixed.constant (u := .scalar) (f := 2) 1
  let value := (wave[2*i.val].scale quarter).trunc
  (value.add (.constant 32)).toFin 64

private def displacements : Vector UInt8 128 :=
  Vector.ofFn fun i => ((sample (8*i.val)).tdiv 3).toInt8.toUInt8

private def spectrum : Vector Color 192 := Vector.ofFn fun i =>
  let n := i.val%32
  let c (r g b : Nat) : Color := ⟨Color.dac r,Color.dac g,Color.dac b⟩
  match i.val/32 with
  | 0 => c 0 0 (2*n)
  | 1 => c (2*n) (2*n) 63
  | 2 => c (2*n) 0 0
  | 3 => c 63 (2*n) 0
  | 4 => c n 0 (2*n/3)
  | _ => c (31-n) (2*n) 21

private def vertices : Vector (Vec .model) 8 := Vector.ofFn fun i =>
  let x : Int := if i.val%4 ≤ 1 then 125 else -125
  let y : Int := if (i.val+1)%4 ≤ 1 then 125 else -125
  xyz x y (if i.val < 4 then 125 else -125)

private structure Quad where
  band : Fin 3
  ids : Vector (Fin 8) 4

private def faces : Vector Quad 6 := #v[
  ⟨0,#v[1,2,3,0]⟩, ⟨0,#v[7,6,5,4]⟩, ⟨1,#v[0,4,5,1]⟩,
  ⟨2,#v[1,5,6,2]⟩, ⟨1,#v[2,6,7,3]⟩, ⟨2,#v[3,7,4,0]⟩]

private def short (x : Int) := x.toInt16.toInt

private def weight15 (x : Int) : Fixed .scalar 15 := .literal x rfl

private def product (value coefficient : Int) :=
  (Fixed.ofWhole (u := .scalar) value).scale (weight15 coefficient) rfl

/-- Four neighboring knots supply the translation, orientation and
    direction of the moving light. Each coefficient has 15 fraction bits. -/
private def camera (time : Fin 2001) : Camera :=
  let pos := 1024+4*time.val
  let knot (axis : Fin 8) : Int :=
    let weighted (i : Fin 4) :=
      let k := 8*(pos/256+3-i.val)+axis.val
      product Embedded.knots[k].toInt Embedded.spline[pos%256+256*i.val].toInt
    ((weighted 0 + weighted 1 + weighted 2 + weighted 3).down 0).whole

  ⟨xyz (knot 0) (knot 1) (knot 2),
   ⟨angle (knot 3),angle (knot 4),angle (knot 5)⟩,
   ⟨angle (knot 6),angle (knot 7)⟩⟩

private def orientation (p : Rotation) : Matrix .model .camera 15 :=
  let sx := p.x.sin
  let sy := p.y.sin
  let sz := p.z.sin
  let cx := p.x.cos
  let cy := p.y.cos
  let cz := p.z.cos
  let rounded (a : Int) := (a + 16384)/32768
  let q (a : Int) := weight15 (short (a/32768))
  ⟨#v[q (cy*cz),q (cy*sz),weight15 (-sy)],
   #v[q (rounded (sx*cz)*sy-cx*sz),q (rounded (sx*sy)*sz+cx*cz),q (cy*sx)],
   #v[q (rounded (cx*cz)*sy+sx*sz),q (rounded (cx*sy)*sz-sx*cz),q (cy*cx)]⟩

private def lighting (p : Light) : Vec .camera :=
  let latitude := p.latitude.sin/256
  let axis (v : Int) := short (latitude*(v/256))/128
  xyz (axis p.longitude.sin) (p.latitude.cos/256) (axis p.longitude.cos)

private structure Corner where
  point : Vec .camera
  x : Int
  y : Int

/-- Camera space in signed Q4 words, before the perspective divide. -/
private structure Position where
  x : Int
  y : Int
  z : Int

private def transform (p : Camera) : Vector Position 8 :=
  let m := orientation p.rotation
  vertices.map fun v =>
    let fine (r : Row 15) (shift : Coord) :=
      let rotated := v.x.scale r[0] + v.y.scale r[1] + v.z.scale r[2]
      let fine := rotated.scale (Fixed.ofWhole (u := .scalar) 16)
      short ((fine.down 0).whole + 16*shift.whole)
    ⟨fine m.x p.translation.x, fine m.y p.translation.y, fine m.z p.translation.z⟩

private theorem positiveDepth : ∀ t : Fin 2000,
    let points := transform (camera t.succ)
    ∀ i : Fin 8, 0 < points[i].z := by native_decide

private def project (pan : Display.Pan) (v : {p : Position // 0 < p.z}) : Corner :=
  let ⟨x,y,z⟩ := v.val
  ⟨xyz (x/16) (y/16) (z/16), 320+pan.offset.val+(256*x).tdiv z,66+(142*y).tdiv z⟩

private def minus (a b : Vec .camera) : Vec .camera := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩

private def cross (a b : Vec .camera) : Vec .camera :=
  let pair (p q r s : Coord) := p.whole*q.whole - r.whole*s.whole
  xyz (pair a.y b.z a.z b.y) (pair a.z b.x a.x b.z) (pair a.x b.y a.y b.x)

private def dot (a b : Vec .camera) :=
  a.x.whole*b.x.whole+a.y.whole*b.y.whole+a.z.whole*b.z.whole

private abbrev Page := Pixels 640 134

-- A scanline meets each side at a subpixel position with its own pair
-- of Q16 texture coordinates. U and V share one wrapping VGA address.
private structure Hit where
  x : Int
  u : Int
  v : Int

private def uv : Vector (Int × Int) 4 := #v[(64,4),(190,4),(190,60),(64,60)]

private def hit (corners : Vector Corner 4) (p q : Fin 4) (y : Int)
    (_ : corners[p].y ≤ y ∧ y < corners[q].y) : Hit :=
  let a := corners[p]
  let b := corners[q]
  let lerp (l r : Int) :=
    l*65536 + 32768 + (y-a.y)*((r-l)*65536).tdiv (b.y-a.y)
  ⟨(lerp a.x b.x)/65536,lerp uv[p].1 uv[q].1,lerp uv[p].2 uv[q].2⟩

private def address (p : Hit) : UInt32 :=
  let u := p.u.toInt32.toUInt32
  let v := p.v.toInt32.toUInt32
  (v <<< 16) ||| ((v >>> 8) &&& (0xff00 : UInt32)) ||| ((u >>> 16) &&& (255 : UInt32))

/-- The unsigned displacement byte is added to the packed address.
    Carry out of the column advances the row before sampling the wave. -/
def texel (phase : Fin 64) (address : UInt16) : Fin 64 :=
  let row := phase.val + address.toNat/256
  let shifted := address + displacements[row%128].toUInt16
  let u := shifted.toUInt8.toFin
  let v := shifted.toNat/256
  let angle := 4*(v : Int) + offsets[u]
  ripples[(angle%512).toNat]'(by omega)

private def lookup (band : Fin 3) (phase : Fin 64) (addr : UInt32) : UInt8 :=
  UInt8.ofNatLT (64*band.val + (texel phase addr.toUInt16).val) (by unfold UInt8.size; omega)

/-- The U step doubles as the output register. Each sample overwrites
    one byte *after* the addition. This affects later fractional carries. -/
def latch (step : UInt32) (high : Bool) (index : UInt8) : UInt32 :=
  if high then (step &&& (0xffff00ff : UInt32)) ||| (index.toUInt32 <<< 8)
  else (step &&& (0xffffff00 : UInt32)) ||| index.toUInt32

/-- Cover the partial groups at either end, then step from right to left
    one four-pixel group at a time. Carry from U steps the column. Carry
    from V steps the row without touching the column. -/
private def span (buf : Page) (y : Fin 134) (lo hi : Hit) (band : Fin 3) (phase : Fin 64) :
    Page := Id.run do
  let left := lo.x.toNat
  let right := hi.x.toNat
  if bounds : 0 ≤ lo.x ∧ left ≤ right ∧ right < 640 then
    let mut out := buf
    let first := left/4
    let last := right/4
    let pixel := lookup band phase (address lo)
    for h : x in [left:min (4*first+4) (right+1)] do
      have : x < min (4*first+4) (right+1) := h.upper
      out := out.set (640*y.val+x) pixel (by omega)
    if first == last then return out
    let mut pos := address hi
    let pixel := lookup band phase pos
    for h : x in [4*last:right+1] do
      have : x < right+1 := h.upper
      out := out.set (640*y.val+x) pixel (by omega)
    let steps := last-first-1
    if steps == 0 then return out
    let delta (u v : Int) := ((u-v).tdiv steps).toInt32.toUInt32
    let dx := delta lo.u hi.u
    let dy := delta lo.v hi.v
    let mut word := (dx <<< 16) ||| (dx >>> 16)
    let col := word &&& (255 : UInt32)
    let row := ((dy >>> 16)-(col >>> 7)) &&& (255 : UInt32)
    let stride := (dy <<< 16) ||| (row <<< 8) ||| col
    let mut accum := dy
    for h : j in [:steps] do
      let x := 4*(last-j-1)
      let shade := lookup band phase pos
      for hk : k in [:4] do
        have : k < 4 := hk.upper
        out := out.set (640*y.val+x+k) shade (by omega)
      let next := accum + word
      word := latch word ((steps-j)%2 == 0) shade
      let walk := pos + stride
      let dst := walk + (decide (next < accum)).toUInt32
      pos := if walk < pos || dst < walk then (dst &&& (0xffff00ff : UInt32)) ||| ((dst+256) &&& (0xff00 : UInt32))
             else dst
      accum := next
    return out
  return buf

/-- A row between the extrema must cross a rising edge in either
    traversal. A horizontal edge can never supply the denominator. -/
private def side (p : Vector Corner 4) (a b c d : Fin 4) (y : Int)
    (covers : min (min p[a].y p[b].y) (min p[c].y p[d].y) ≤ y ∧
              y < max (max p[a].y p[b].y) (max p[c].y p[d].y)) : Hit :=
  if h : p[a].y ≤ y ∧ y < p[b].y then hit p a b y h
  else if h : p[b].y ≤ y ∧ y < p[c].y then hit p b c y h
  else if h : p[c].y ≤ y ∧ y < p[d].y then hit p c d y h
  else hit p d a y (by omega)

private def raster (page : Page) (p : Vector Corner 4) (band : Fin 3) (phase : Fin 64) :
    Page := Id.run do
  let row (i : Fin 4) := p[i].y
  let top := min (min (row 0) (row 1)) (min (row 2) (row 3))
  let bottom := max (max (row 0) (row 1)) (max (row 2) (row 3))
  let mut out := page
  for hy : y in [top.toNat:min 134 bottom.toNat] do
    have : top.toNat ≤ y := hy.lower
    have : y < min 134 bottom.toNat := hy.upper
    let left := side p 0 3 2 1 y (by unfold top bottom row at *; omega)
    let right := side p 3 0 1 2 y (by unfold top bottom row at *; omega)
    out := span out ⟨y,by omega⟩ left right band phase
  return out

private structure Visible where
  corners : Vector Corner 4
  band : Fin 3
  shade : Int

private def visible (t : Fin 2000) : Array Visible := Id.run do
  let pose := camera t.succ
  let light := lighting pose.light
  let points := transform pose
  let pan := Display.Pan.alternating t.succ.val
  let vs := Vector.ofFn fun i : Fin 8 => project pan ⟨points[i],positiveDepth t i⟩
  let mut result := #[]
  for face in faces.toArray do
    let p := face.ids.map (vs.get ·)
    let a := p[0].point
    let n := cross (minus p[1].point a) (minus p[2].point a)
    if dot a n ≥ 0 then
      result := result.push ⟨p,face.band,(dot light n).tdiv 250000 + 32⟩
  return result

/-- Cache entries follow visible rank, independently of color band.
    Check the bound after the original word rounding and culling. -/
private theorem rankBound : ∀ t : Fin 2000, (visible t).size ≤ 3 := by native_decide

structure State where
  private levels : Vector Int 3 := .replicate _ 0
  private last : Frame := .black 320 400

private def illuminate (palette : Palette) (band : Fin 3) (level : Int) : Palette := Id.run do
  let mut out := palette
  for h : i in [:64] do
    have : i < 64 := h.upper
    let k := 64*band.val+i
    let color := spectrum[k].map fun v => Color.dac (v.val*level.toNat/64)
    out := out.set k color (by omega)
  return out

private def spin (t : Fin 2000) (state : State) : Frame × State := Id.run do
  let pan := Display.Pan.alternating t.succ.val
  let phase := Fin.ofNat 64 (t.succ.val+1)
  let draw := visible t
  let mut page : Page := .fill 0
  let mut levels := state.levels
  let mut colors := state.last.palette
  for h : i in [:draw.size] do
    let rank : Fin 3 := ⟨i,Nat.lt_of_lt_of_le h.upper (rankBound t)⟩
    let face := draw[i]
    if levels[rank] != face.shade then
      levels := levels.set rank.val face.shade
      colors := illuminate colors face.band face.shade
    page := raster page face.corners face.band phase
  -- A tripled source row is clipped at scanline 400.
  let pixels : Pixels 320 400 := Pixels.ofFn fun i =>
    page[640*(i.val/960) + 160 + pan.offset.val + i.val%320]
  let frame : Frame := ⟨320,400,pixels,colors⟩
  return (frame,⟨levels,frame⟩)

def scene : Scene 2004 :=
  Scene.stateful ({} : State) fun t state =>
    if h : 0 < t.val ∧ t.val ≤ 2000 then spin ⟨t.val-1,by omega⟩ state
    else if t.val == 2001 then (state.last,state)
    else (.black 320 400,state)

end Second.Cube
