import Second.Effects.Logo
import Second.Data
import Second.Geometry
import Second.Trig

namespace Second.Glenz

open Geometry

private abbrev Page := Pixels 320 200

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

private structure Point where
  x : Int
  y : Int

private def project (center : Vec .camera) (floor : Bool) (v : Vec .camera) : Point :=
  let p := center + v
  let depth := max 128 p.z.whole
  let y := if floor then min 1500 p.y.whole else p.y.whole
  ⟨160 + (256*p.x.whole).tdiv depth, 130 + (213*y).tdiv depth⟩

/-- A triangle toggles the material bits at both ends of each scanline.
    Half-open edges count a shared vertex just once. -/
private def edge (page : Page) (p q : Point) (ink : UInt8) : Page := Id.run do
  let (a,b) := if p.y < q.y then (p,q) else (q,p)
  let dx := ((b.x-a.x)*65536).tdiv (b.y-a.y)
  let mut out := page
  for hy : y in [a.y.toNat:min 200 b.y.toNat] do
    have : y < min 200 b.y.toNat := hy.upper
    let x := max 1 (min 319 (a.x + ((y-a.y)*dx)/65536))
    if h : x.toNat < 320 then
      let i : Fin (320*200) := ⟨320*y + x.toNat, by omega⟩
      out := out.set i.val (out.get i ^^^ ink) i.isLt
  return out

/-- A visible face keeps its group of sixteen palette entries until it
    turns away. The four lower bits carry the floor or the red solid. -/
structure State where
  private groups : Vector (Fin 17) 24 := .replicate _ 0
  private used : Vector Bool 17 := .replicate _ false
  private colors : Palette := .replicate _ .black

private def available (used : Vector Bool 17) : Fin 17 := Id.run do
  for h : i in [1:16] do
    have : i < 16 := h.upper
    if !used[i] then return ⟨i,by omega⟩
  return 16

private def short (x : Int) := x.toInt16.toInt

private def shade (area : Int) (second : Bool) : Nat :=
  let value := if !second then area/128 else
    let k := area/256
    k + k/2 + (area/65536%2)*32768
  min 63 (short value).toNat

private def material (s : State) (face : Fin 24) (area : Int) (second : Bool)
    (floor : Palette) : UInt8 × State := Id.run do
  let even := face.val%2 == 0
  let old := s.groups[face]
  if area < 0 then
    return (if even then 4 else 0,
            {s with groups := s.groups.set face.val 0,used := s.used.set old.val false})
  let group := if old == 0 then available s.used else old
  let base := group.val%16*16
  let blue := if old == 0 then 0 else shade area second
  let red := if !even then blue else if old == 0 then 16-group.val else if second then 10 else 7
  let green := if even then blue/2 else blue
  let mut palette := s.colors
  for h : i in [:16] do
    have : i < 16 := h.upper
    let back := floor[i]
    let add (v : Nat) (c : Fin 64) := Color.dac (v+c.val/4)
    palette := palette.set (base+i) ⟨add red back.r,add green back.g,add blue back.b⟩ (by omega)
  return (base.toUInt8, ⟨s.groups.set face.val group,s.used.set group.val true,palette⟩)

private def glass (page : Page) (shape : Mesh 14 24) (screen : Vec .model → Point)
    (state : State) (outer second : Bool) (palette : Palette) : Page × State := Id.run do
  let points := shape.points.map screen
  let mut out := page
  let mut next := state
  for i in List.finRange 24 do
    let face := shape.triangles[i]
    let a := points[face[0]]
    let b := points[face[1]]
    let c := points[face[2]]
    let area := (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x)
    let (ink,updated) := if outer then
        let color := if area < 0 then (if i.val%2 == 0 then 4 else 2) else (i.val%2).toUInt8
        (color,next)
      else material next i area second palette
    next := updated
    if ink != 0 then out := edge (edge (edge out a b ink) b c ink) c a ink
  return (out,next)

private def composite (edges back : Page) : Page := Id.run do
  let mut result := edges
  for hy : y in [:200] do
    have : y < 200 := hy.upper
    let mut ink := (0 : UInt8)
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let i : Fin (320*200) := ⟨320*y+x, by omega⟩
      ink := ink ^^^ result.get i
      result := result.set i.val (ink ||| back.get i) i.isLt
  return result

private def ruby : Palette := Vector.ofFn fun i =>
  let a := i.val
  let gray := a/8%2*16
  let red := gray + a%2*10 + a/2%2*30 + a/4%2*20
  ⟨Color.dac red, Color.dac gray, Color.dac gray⟩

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

private def blank : Page := .replicate _ 0

private def solids (n : Nat) (back : Page) (colors : Palette) (s : State) : Frame × State := Id.run do
  let b := flight.get ⟨min 800 n, by omega⟩
  let shrink : Int := (n-2009 : Nat)
  let inner := b.width-shrink
  let shell := (min 180 (2*(n-800)) : Nat) - shrink
  let floor := if n < 786 then colors else ruby
  let gain := if n < 791 then min 64 (765-n) else min 64 (2134-n)
  let mut palette := s.colors
  for h : i in [:16] do
    have : i < 16 := h.upper
    palette := palette.set i (Color.blend .black (128-2*gain) floor[i])
  let mut state := {s with colors := palette}
  let mut buf := blank
  for outer in [false,true] do
    let r := if outer then shell else inner
    if r ≤ 4 then continue
    let scale := stretch r (if outer then shell else b.height-shrink)
    let turn := orientation n outer
    let view := project (center n b outer) (n < 800)
    let shape := if outer then solid 5940 10395 else solid 5000 8500
    let (page,next) := glass buf shape (view ∘ scale.apply ∘ turn.apply)
      state outer (shell > inner) floor
    state := next
    buf := page
  let image := composite buf back
  return (⟨320,200,image,state.colors⟩,state)

/-- The platform bounces into the lower part of the display in sixteenths of a pixel. -/
private def heights : Vector (Fin 49) 178 := Id.run do
  let mut y : Int := 0
  let mut speed : Int := 0
  let mut values := Vector.replicate 178 (48 : Fin 49)
  for h : i in [:178] do
    speed := speed + 1
    if y+speed > 48*16 then speed := (-2*speed).tdiv 3 else y := y+speed
    values := values.set i ⟨min 48 (y.toNat/16), by omega⟩ h.upper
  return values

private def checkerboard (src : Page) (size : Fin 49) : Page := Id.run do
  let top := 130 + size.val/2
  let mut out := blank
  for hy : y in [:min size.val (200-top)] do
    have : y < min size.val (200-top) := hy.upper
    let v := Logo.rescale 100 (⟨y, by omega⟩ : Fin size.val)
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      out := out.set (320*(top+y)+x) (src.get ⟨320*v.val+x, by omega⟩) (by omega)
  let base := top + size.val
  for hy : y in [:min 8 (200-base)] do
    have : y < min 8 (200-base) := hy.upper
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      out := out.set (320*(base+y)+x) (src.get ⟨320*(100+y)+x, by omega⟩) (by omega)
  return out

private def wipe (title : Logo.Picture) (t : Nat) : Frame :=
  let q := (t+1)/4
  let top := min 260 (2*q*(q-1)+q*((t+1)%4+1))
  let bottom := top*125/260
  let pixels := title.pixels.mapIdx fun i p =>
    let y := i/320
    if (t > 0 && y ≤ top) || y ≥ 399-bottom then 255 else p
  -- The wipe uses the title’s black entry 255. Only the lower half of
  -- the DAC changes, one refresh after the scanline update.
  let colors := Vector.ofFn fun i : Fin 256 =>
    if i.val == 255 then Color.black
    else if i.val ≥ 128 then title.palette[i]
    else Color.blend (.gray 30) (4*min 32 (t-1)) title.palette[i]
  ⟨320,400,pixels,colors⟩

def scene (title : Logo.Picture) (platform : Page) (colors : Palette)
    (_low : platform.toArray.all (· < 16) = true := by native_decide) : Scene 3074 State :=
  let settled := checkerboard platform heights[176]
  let initial : Palette := Vector.ofFn fun i =>
    if i.val < 16 then colors[i] else
    colors[i.val%8].map fun c => Color.dac (c.val + (if i.val%16 ≥ 8 then 16 else 0))
  let inherited : Frame := ⟨320,400,title.pixels,title.palette⟩
  { start := {colors := initial}
    step := fun t state =>
      if t.val < 462 then (inherited,state) else
      if t.val < 509 then (wipe title (t.val-462),state) else
      let n := t.val - 912
      let back := if h : t.val-509 < 177 then checkerboard platform heights[t.val-509]
                  else if n < 765 then settled else blank
      if n == 0 then (⟨320,200,back,initial⟩,state)
      else solids n back colors state }

end Second.Glenz
