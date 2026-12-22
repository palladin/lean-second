import Media
import Second.Data
import Second.Geometry
import Second.Scene

namespace Second.Cube

open Geometry

private def tables := Data.regions 223376 Media.cube
private def knots := tables.slice 0x13894 (1088*2)
private def angles := tables.slice 0x28b10 (10240*2)

private def sine (i : Int) := angles.signed (2*(i%8192).toNat) (by omega)
private def wave (n : Int) := (sine (n*16)*127).tdiv 32759

private def texture : Pixels 256 64 := Vector.ofFn fun i =>
  let offset := wave (2*(i.val%256))
  ((wave (4*(i.val/256) + offset)).tdiv 4 + 32).toNat.toUInt8

private def displacements : Vector UInt8 128 :=
  Vector.ofFn fun i => ((wave (8*i.val)).tdiv 3).toInt8.toUInt8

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
private def camera (coeff : Bytes 2048) (time : Fin 2001) : Vector Int 8 :=
  let pos := 1024+4*time.val
  Vector.ofFn fun axis =>
    let weighted (i : Fin 4) :=
      let k := 8*(pos/256+3-i.val)+axis.val
      product (knots.signed (2*k)) (coeff.signed (2*(pos%256+256*i.val)))
    ((weighted 0 + weighted 1 + weighted 2 + weighted 3).down 0).whole

private def orientation (sine : Int → Int) (p : Vector Int 8) : Matrix .model .camera 15 :=
  let sx := sine p[3]
  let sy := sine p[4]
  let sz := sine p[5]
  let cx := sine (p[3]+2048)
  let cy := sine (p[4]+2048)
  let cz := sine (p[5]+2048)
  let rounded (a : Int) := (a + 16384)/32768
  let q (a : Int) := weight15 (short (a/32768))
  ⟨#v[q (cy*cz),q (cy*sz),weight15 (-sy)],
   #v[q (rounded (sx*cz)*sy-cx*sz),q (rounded (sx*sy)*sz+cx*cz),q (cy*sx)],
   #v[q (rounded (cx*cz)*sy+sx*sz),q (rounded (cx*sy)*sz-sx*cz),q (cy*cx)]⟩

private def lighting (p : Vector Int 8) : Vec .camera :=
  let latitude := sine p[6]/256
  let axis (v : Int) := short (latitude*(v/256))/128
  xyz (axis (sine p[7])) (sine (p[6]+2048)/256) (axis (sine (p[7]+2048)))

private structure Corner where
  point : Vec .camera
  x : Int
  y : Int

private def transform (p : Vector Int 8) (pan : Int) : Vector Corner 8 :=
  let m := orientation sine p
  vertices.map fun v =>
    let fine (r : Row 15) (i : Fin 8) :=
      let rotated := v.x.scale r[0] + v.y.scale r[1] + v.z.scale r[2]
      let fine := rotated.scale (Fixed.ofWhole (u := .scalar) 16)
      short ((fine.down 0).whole + 16*p[i])
    let x := fine m.x 0
    let y := fine m.y 1
    let z := fine m.z 2
    ⟨xyz (x/16) (y/16) (z/16), 320+pan+(256*x).tdiv z,66+(142*y).tdiv z⟩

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

private def hit (corners : Vector Corner 4) (p q : Fin 4) (y : Int) : Hit :=
  let a := corners[p]
  let b := corners[q]
  let lerp (l r : Int) :=
    l*65536 + 32768 + (y-a.y)*((r-l)*65536).tdiv (b.y-a.y)
  ⟨(lerp a.x b.x)/65536,lerp uv[p].1 uv[q].1,lerp uv[p].2 uv[q].2⟩

private def address (p : Hit) : UInt32 :=
  let u := p.u.toInt32.toUInt32
  let v := p.v.toInt32.toUInt32
  (v <<< 16) ||| ((v >>> 8) &&& (0xff00 : UInt32)) ||| ((u >>> 16) &&& (255 : UInt32))

private def lookup (band : UInt8) (phase : Nat) (addr : UInt32) : UInt8 :=
  let pos := addr.toUInt16.toNat
  let i := pos + displacements[(phase+pos/256)%128].toNat
  if h : i < 16384 then band + texture[i] else 0

/-- Cover the partial groups at either end, then step from right to left
    one four-pixel group at a time. Carry from U steps the column. Carry
    from V steps the row without touching the column. -/
private def span (buf : Page) (y : Fin 134) (lo hi : Hit) (band : UInt8) (phase : Nat) :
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
    let word := (dx <<< 16) ||| (dx >>> 16)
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
      let walk := pos + stride
      let dst := walk + (decide (next < accum)).toUInt32
      pos := if walk < pos || dst < walk then (dst &&& (0xffff00ff : UInt32)) ||| ((dst+256) &&& (0xff00 : UInt32))
             else dst
      accum := next
    return out
  return buf

private def raster (page : Page) (p : Vector Corner 4) (band : Fin 3) (phase : Nat) :
    Page := Id.run do
  let start := p.toArray.foldl (fun low c => min low c.y.toNat) 134
  let stop := p.toArray.foldl (fun high c => max high c.y.toNat) 0
  let mut out := page
  for hy : y in [start:min 134 stop] do
    have : y < min 134 stop := hy.upper
    let mut left := none
    let mut right := none
    for i in List.finRange 4 do
      let j := i+1
      if p[i].y ≤ y && y < p[j].y then right := some (hit p i j y)
      if p[j].y ≤ y && y < p[i].y then left := some (hit p j i y)
    if let (some a,some b) := (left,right) then
      out := span out ⟨y,by omega⟩ a b (64*band.val).toUInt8 phase
  return out

structure State where
  private levels : Vector Int 6 := .replicate _ 0
  private colors : Palette := .replicate _ .black

private def illuminate (palette : Palette) (band : Fin 3) (level : Int) : Palette := Id.run do
  let mut out := palette
  for h : i in [:64] do
    have : i < 64 := h.upper
    let k := 64*band.val+i
    let color := spectrum[k].map fun v => Color.dac (v.val*level.toNat/64)
    out := out.set k color (by omega)
  return out

private def spin (coefficients : Bytes 2048) (t : Fin 2001) (state : State) :
    Frame × State := Id.run do
  let pan := 2*(t.val%2)
  let pose := camera coefficients t
  let light := lighting pose
  let vs := transform pose pan
  let mut page : Page := .replicate _ 0
  let mut next := state
  let mut rank := 0
  for face in faces.toArray do
    let p := face.ids.map (vs.get ·)
    let a := p[0].point
    let n := cross (minus p[1].point a) (minus p[2].point a)
    if dot a n < 0 then continue
    let shade := (dot light n).tdiv 250000 + 32
    -- The palette cache follows the order of the visible faces.
    if ok : rank < 6 then
      if next.levels[rank] != shade then
        next := ⟨next.levels.set rank shade ok,illuminate next.colors face.band shade⟩
    rank := rank+1
    page := raster page p face.band ((t.val+1)%64)
  -- Each source row occupies three display scanlines. Keeping all 400
  -- rows preserves the alternating two-pixel pan at the native aspect.
  let pixels : Pixels 320 400 := Vector.ofFn fun i =>
    page[640*(i.val/960) + 160+pan+i.val%320]
  return (⟨320,400,pixels,next.colors⟩,next)

def scene (coefficients : Bytes 2048) : Scene 2004 :=
  Scene.stateful ({} : State) fun t state =>
    if h : 0 < t.val ∧ t.val < 2001 then spin coefficients ⟨t.val,h.2⟩ state
    else (.black 320 400,state)

end Second.Cube
