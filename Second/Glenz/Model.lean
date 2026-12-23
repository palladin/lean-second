import Second.Geometry
import Second.Trig

namespace Second.Glenz

open Geometry

/-- The drawing loop starts after the platform settles and ends on the music cue. -/
abbrev drawTicks := 2155
abbrev Tick := Fin drawTicks

/-- Each square face of the cube is replaced by a four-sided pyramid. -/
private def pyramid (tip a b c d : Fin 14) : Vector (Face 14) 4 :=
  #v[#v[a,b,tip], #v[b,c,tip], #v[c,d,tip], #v[d,a,tip]]

private def solid (r tip : Int) : Mesh 14 24 :=
  let corners : Vector (Vec .model) 8 := #v[xyz (-r) (-r) (-r), xyz r (-r) (-r), xyz r r (-r), xyz (-r) r (-r),
                    xyz (-r) (-r) r, xyz r (-r) r, xyz r r r, xyz (-r) r r]
  let peaks : Vector (Vec .model) 6 := #v[xyz 0 0 (-tip), xyz 0 0 tip, xyz tip 0 0, xyz (-tip) 0 0,
                  xyz 0 tip 0, xyz 0 (-tip) 0]
  let faces := #v[pyramid 8 0 1 2 3, pyramid 10 2 1 5 6, pyramid 12 2 6 7 3,
                  pyramid 11 0 3 7 4, pyramid 13 5 1 0 4, pyramid 9 5 4 7 6]
  ⟨corners ++ peaks, faces.flatten⟩

private abbrev Factor := Fixed .scalar 15

private def product (a b : Factor) : Factor := (a.scale b rfl).down 15

/-- Rotate by one tenth of a degree in Q40. The assembly lookup table
    adds half a unit before truncation, even for negative values. -/
private def circle : Vector Factor 3600 := Id.run do
  let scale : Int := 2^40
  let c : Int := 1099509953124
  let s : Int := 1919008833
  let round (v : Int) := (v+scale/2)/scale
  let mut x := scale
  let mut y : Int := 0
  let mut table := Vector.replicate 3600 (Fixed.literal 0 : Factor)
  for h : i in [:3600] do
    let value := match i with
      | 300 | 1500 => 16383
      | 2100 => -16382
      | 3300 => -16383
      | _ => (32767*y + scale/2).tdiv scale
    table := table.set i (.literal value rfl) h.upper
    let nx := round (c*x-s*y)
    y := round (s*x+c*y)
    x := nx
  return table

private def orientation (time : Nat) (outer : Bool) : Matrix .model .world 15 :=
  let axis (speed : Nat) :=
    let a := speed*time%10800
    let turn := if outer then 3600-a/3 else a
    (circle[turn%3600],circle[(turn+900)%3600])
  let (sx,cx) := axis 7
  let (sy,cy) := axis 32
  let one := circle[900]
  let xx := product cy one
  ⟨#v[xx,product one (product sx sy),-product cx sy],
   #v[.literal 0,product cx one,sx],
   #v[product sy one,-product xx sx,product cx cy]⟩

private def stretch (radius height : Int) : Matrix .world .camera 9 :=
  let r : Fixed .scalar 9 := .literal radius
  let zero : Fixed .scalar 9 := .literal 0
  ⟨#v[r,zero,zero], #v[zero,.literal height,zero], #v[zero,zero,r]⟩

structure Point where
  x : Int16
  y : Int16

structure Triangle where
  a : Point
  b : Point
  c : Point

/-- The VGA routine subtracts projected words, then multiplies and
    subtracts the products at double width. Zero is front-facing. -/
def Triangle.area (t : Triangle) : Int32 :=
  (t.b.x - t.a.x).toInt32 * (t.c.y - t.a.y).toInt32 -
    (t.b.y - t.a.y).toInt32 * (t.c.x - t.a.x).toInt32

/-- Each triangle crosses two edges per covered row, and adjacent
    triangles share edges. This sum counts the scan converter's work. -/
def Triangle.rows (t : Triangle) : Nat :=
  let clip (p : Point) := min 200 p.y.toInt.toNat
  let a := clip t.a
  let b := clip t.b
  let c := clip t.c
  max a (max b c) - min a (min b c)

abbrev Surface := Vector Triangle 24

private def project (center : Vec .camera) (floor : Bool) (v : Vec .camera) : Point :=
  let p := center + v
  let depth := max 128 p.z.whole
  let y := if floor then min 1500 p.y.whole else p.y.whole
  ⟨(160 + (256*p.x.whole).tdiv depth).toInt16, (130 + (213*y).tdiv depth).toInt16⟩

private def short (x : Int) := x.toInt16.toInt

private structure Bounce where
  y : Int := -9000
  speed : Int := 0
  rebounds : Nat := 0
  squash : Int := 0
  spring : Int := 0
  width : Int := 120
  height : Int := 120

/-- On impact the velocity product wraps to a word before division.
    Preserve the squash for this frame and integrate the next one. -/
private def move (b : Bounce) (n : Nat) : Bounce := Id.run do
  let mut y := b.y
  let mut speed := b.speed
  let mut count := b.rebounds
  let mut squash := b.squash
  let mut spring := b.spring
  if n < 710 then
    speed := short (speed+31)
    let target := y + speed.tdiv 40
    if target > -300 then
      speed := (short (-speed*(6+2*count : Nat))).tdiv (7+count : Nat)
      count := count+1
    else y := target
    if y > -900 && speed > 0 then
      squash := ((y+900)*5).tdiv 3
      spring := 0
  else y := y + 16 * (-2800-y).sign
  let deformation := squash.tdiv 30
  let next := short (squash+spring)
  if squash*next < 0 then spring := (short (spring*5)).tdiv 6
  return ⟨y,speed,count,next,spring-next.tdiv 20,120+deformation,120-deformation⟩

private def flight : Vector Bounce 801 := Id.run do
  let mut path := Vector.replicate 801 ({} : Bounce)
  let mut b : Bounce := {}
  for h : i in [1:801] do
    b := move b i
    path := path.set i b h.upper
  return path

private def center (n : Nat) (b : Bounce) (outer : Bool) : Vec .camera :=
  let origin : Vec .camera := xyz 0 (b.y+1500) 7500
  if n ≤ 900 then origin else
  let wave (t speed : Nat) := Trig.oscillate (.ofSteps (speed*t)) 256
  let t := n-900
  if outer then
    let j := if n ≤ 1800 then t else min 1024 (n-1800+64)
    let r : Int := if n ≤ 1800 then 40 else j
    origin + xyz ((-wave j 6*r).tdiv 40) ((-wave j 7*r).tdiv 40) (((wave j 8+128)*r).tdiv 40)
  else
    let r : Int := min 50 t
    let escape : Int := min 99 (n-1800 : Nat)
    origin + xyz ((wave t 3*r).tdiv 10) ((wave t 5*r).tdiv 10 - escape^2/2)
      ((((wave t 4).tdiv 2+128)*r).tdiv 16)

/-- The shell grows around the glass. The glass shrinks away first. -/
inductive Pose where
  | glass (inner : Surface)
  | both (inner shell : Surface) (brighter : Bool)
  | shell (outer : Surface)

def Pose.work : Pose → Nat
  | .glass mesh | .shell mesh => mesh.foldl (fun sum t => sum + t.rows) 0
  | .both inner outer _ => (inner ++ outer).foldl (fun sum t => sum + t.rows) 0

def Pose.needsBank (shape : Pose) (i : Fin 24) : Bool :=
  match shape with
  | .glass mesh | .both mesh _ _ => mesh[i].area ≥ 0
  | .shell _ => false

def shrink (t : Tick) : Nat := t.val + 1 - 2009

def pose (t : Tick) : Pose :=
  let n := t.val + 1
  let b := flight.get ⟨min 800 n, by omega⟩
  let loss : Int := shrink t
  let inner := b.width-loss
  let shell := (min 180 (2*(n-800)) : Nat) - loss
  let screen (outer : Bool) : Surface :=
    let scale := if outer then stretch shell shell else stretch inner (b.height-loss)
    let turn := orientation n outer
    let view := project (center n b outer) (n < 800)
    let shape := if outer then solid 5940 10395 else solid 5000 8500
    let pts := shape.points.map (view ∘ scale.apply ∘ turn.apply)
    shape.triangles.map fun f => ⟨pts[f[0]],pts[f[1]],pts[f[2]]⟩
  if shell ≤ 4 then .glass (screen false)
  else if inner ≤ 4 then .shell (screen true)
  else .both (screen false) (screen true) (shell > inner)

end Second.Glenz
