import Second.Flight.Model
import Second.Video

namespace Second.Flight

open Geometry

abbrev Page := Pixels 320 200

private def transform (src dst : Space) (obj : Transform) : Affine src dst :=
  let v := obj.values
  let row (r : Fin 3) : Row 14 := Vector.ofFn fun c =>
    .literal (v.get ⟨3+3*r.val+c.val, by omega⟩) rfl
  ⟨⟨row 0,row 1,row 2⟩, xyz v[0] v[1] v[2]⟩

private structure Surface where
  pos : Vec .camera
  light : Nat

private structure ScreenPoint where
  x : Int
  y : Int
  shade : Int
  deriving Inhabited

private def interpolate (a b k n : Int) := a + ((b-a)*k).tdiv n

/-- Clip polygons to the camera's near plane before the perspective divide. -/
private def crossing (a b : Surface) : Surface :=
  let atPlane (x y : Int) := interpolate x y (512-a.pos.z.whole) (b.pos.z.whole-a.pos.z.whole)
  let p := xyz (atPlane a.pos.x.whole b.pos.x.whole) (atPlane a.pos.y.whole b.pos.y.whole) 512
  ⟨p, (atPlane a.light b.light).toNat⟩

private def illuminate (face : Polygon nv nn) (light : Nat) : Int :=
  let shade := min 30 (max 1 (light >>> face.shift.val))
  (face.base.toNat + shade : Nat)

/-- The city uses a narrower field of view. Correct the vertical
    projection for the 225/256 pixel aspect ratio. -/
private def project (route : Route) (face : Polygon nv nn) (flat : Nat) (v : Surface) : ScreenPoint :=
  let p := v.pos
  let depth := max 512 p.z.whole
  let shade := illuminate face (if face.smooth then v.light else flat)
  let fx : Int := match route with | .landing => 360 | .city => 446
  let fy := 225*fx/256
  ⟨159 + (p.x.whole*fx).tdiv depth, 99 + (p.y.whole*fy).tdiv depth, shade * 256⟩

private def outline (route : Route) (face : Polygon nv nn) (points : Vector Surface nv) (flat : Nat) :
    Array ScreenPoint := Id.run do
  let corners := face.corners
  have enough : 3 ≤ corners.size := face.enough
  let mut previous := points.get corners[corners.size-1]
  let mut shape := #[]
  for index in corners do
    let current := points.get index
    if decide (previous.pos.z.whole < 512) != decide (current.pos.z.whole < 512) then
      shape := shape.push (project route face flat (crossing previous current))
    if current.pos.z.whole ≥ 512 then
      shape := shape.push (project route face flat current)
    previous := current
  return shape

private structure Intersection where
  x : Int
  shade : Int

/-- Interpolate both boundaries on the same scanline. Horizontal clipping
    changes the endpoints of the loop, not the gradient across the face. -/
private def span (page : Page) (y : Fin 200) (a b : Intersection) : Page := Id.run do
  let mut out := page
  let high := min 320 b.x.toNat
  for hx : x in [a.x.toNat:high] do
    have : x < high := hx.upper
    let shade := interpolate a.shade b.shade (x-a.x) (b.x-a.x)
    out := out.set (320*y.val+x) (shade.toNat / 256).toUInt8 (by omega)
  return out

private def raster (page : Page) (points : Array ScreenPoint) : Page := Id.run do
  let some last := points.back? | return page
  let top := points.foldl (fun low p => min low p.y) last.y
  let bottom := points.foldl (fun high p => max high p.y) last.y
  let mut out := page
  for hy : y in [max 25 top.toNat:min 175 bottom.toNat] do
    have : y < min 175 bottom.toNat := hy.upper
    let mut previous := last
    let mut left : Intersection := ⟨320,0⟩
    let mut right : Intersection := ⟨0,0⟩
    for current in points do
      let (a,b) := if previous.y < current.y then (previous,current) else (current,previous)
      if a.y ≤ y && y < b.y then
        let lerp (u v : Int) := interpolate u v ((y:Int)+1-a.y) (b.y-a.y)
        let hit : Intersection := ⟨lerp a.x b.x, lerp a.shade b.shade⟩
        if hit.x < left.x then left := hit
        if hit.x > right.x then right := hit
      previous := current
    if left.x < right.x then out := span out ⟨y,by omega⟩ left right
  return out

private def light : Normal .camera := normal 12118 10603 3030

private structure Instance where
  model : Model
  view : Affine .model .camera
  depth : Int

private def draw (route : Route) (page : Page) (obj : Instance) : Page := Id.run do
  let model := obj.model
  let normals := model.normals.map obj.view.direction
  let vertices := model.points.map fun p =>
    let level := p.normal.elim 128 fun i => (normals.get i).brightness light
    (⟨obj.view.point p.position,level⟩ : Surface)
  let depth (i : Fin 9) := (vertices.get model.orders[i].center).pos.z.whole
  let mut nearest : Fin 9 := 1
  for h : k in [2:9] do
    let i : Fin 9 := ⟨k,h.upper⟩
    if depth i < depth nearest then nearest := i
  let mut image := page
  for index in model.orders[nearest].sequence.toArray do
    let face := model.faces.get index
    let n := normals.get face.normal
    let vertex := vertices.get (face.corners[0]'(by have := face.enough; omega))
    if n.facesEye vertex.pos then
      image := raster image (outline route face vertices (n.brightness light))
  return image

/-- The selected mesh is shared across instances. Its transform and
    painter's order depend on the pose of both the object and camera. -/
def render (flight : Animation route) (background : Page) (step : Fin route.frames) : Page := Id.run do
  let pose := flight.motion.get step
  let camera := transform .world .camera pose[0]
  let mut visible : Array Instance := #[]
  for i in List.finRange route.count do
    let obj := pose[i.val+1]
    if obj.active then
      let model := flight.models.get (flight.instances.get i)
      let view := camera.compose (transform .model .world obj)
      let center := model.points.get model.orders[0].center
      let depth := match route with
        | .city =>
          if model.background then 1000000000
          else if model.saucer && 900 ≤ step.val && step.val < 1099 then 1
          else (view.point center.position).z.whole
        | .landing => (view.point center.position).z.whole
      visible := visible.push ⟨model,view,depth⟩
  let sorted := visible.insertionSort fun a b => a.depth > b.depth
  return sorted.foldl (draw route) background

end Second.Flight
