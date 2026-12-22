import Second.Flight.Model
import Second.Flight.Raster

namespace Second.Flight
open Geometry

private def light : Normal .camera := normal 12118 10603 3030

private structure Surface where
  pos : Vec .camera
  ink : Intensity

/-- Only points on the visible side can reach the perspective divide. -/
private abbrev Front := { p : Surface // 512 ≤ p.pos.z.whole }
private abbrev Behind := { p : Surface // p.pos.z.whole < 512 }

/-- Start at the farther endpoint in both directions. Reversing this
    division changes which way a fractional intersection is rounded. -/
private def crossing (a : Front) (b : Behind) (ink : Intensity) : Front :=
  let dz := a.val.pos.z.whole - b.val.pos.z.whole
  let offset := a.val.pos.z.whole - 512
  let atPlane (x y : Int) := x + ((y-x)*offset).tdiv dz
  let pos : Vec .camera := xyz
    (atPlane a.val.pos.x.whole b.val.pos.x.whole)
    (atPlane a.val.pos.y.whole b.val.pos.y.whole) 512
  ⟨⟨pos,ink⟩, by exact Int.le_refl 512⟩

private def illuminate (face : Polygon nv nn) (level : Fin 256) : Intensity :=
  let color := face.ramp.color level
  Intensity.index (UInt8.ofNatLT _ color.isLt)

/-- Q8 cotangent entries for the two camera angles. Apply the 225/256
    pixel aspect correction after truncating the horizontal multiplier. -/
private def project (route : Route) (v : Front) : Projected :=
  let p := v.val.pos
  let cotangent : Int := match route with | .landing => 577 | .city => 715
  let fx := 160*cotangent/256
  let fy := 225*fx/256
  ⟨159 + (p.x.whole*fx).tdiv p.z.whole, 99 + (p.y.whole*fy).tdiv p.z.whole, v.val.ink⟩

private def outline (route : Route) (face : Polygon nv nn)
    (points : Vector (Vec .camera) nv) (levels : Vector (Fin 256) nn) :
    Array Projected := Id.run do
  let corner (i : Fin face.count) : Surface :=
    let normal := match face.shading with
      | .flat => face.normal
      | .gouraud ids => ids.get i
    ⟨points.get (face.corners.get i), illuminate face (levels.get normal)⟩
  have := face.enough
  -- A near-plane intersection copies the preceding output shade. Until
  -- the first visible vertex has been emitted, the shade register is zero.
  let mut prev := corner ⟨0, by omega⟩
  let mut ink : Intensity := match face.shading with
    | .flat => prev.ink
    | .gouraud _ => .index 0
  let mut shape := #[]
  for i in List.finRange face.count do
    let cur := corner ⟨(i.val+1)%face.count, Nat.mod_lt _ (by omega)⟩
    if front : 512 ≤ prev.pos.z.whole then
      ink := prev.ink
      shape := shape.push (project route ⟨prev,front⟩)
      if back : cur.pos.z.whole < 512 then
        shape := shape.push (project route (crossing ⟨prev,front⟩ ⟨cur,back⟩ ink))
    else if visible : 512 ≤ cur.pos.z.whole then
      shape := shape.push (project route (crossing ⟨cur,visible⟩ ⟨prev,by omega⟩ ink))
    prev := cur
  return shape

private structure Instance where
  model : Model
  view : Affine .model .camera
  depth : Int

private def draw (route : Route) (page : Page) (obj : Instance) : Page := Id.run do
  let model := obj.model
  let normals := model.normals.map obj.view.direction
  let levels := normals.map (·.brightness light)
  let points := model.points.map obj.view.point
  let depth (i : Fin 9) := (points.get model.orders[i].center).z.whole
  let mut nearest : Fin 9 := 1
  for h : k in [2:9] do
    let i : Fin 9 := ⟨k,h.upper⟩
    if depth i < depth nearest then nearest := i
  let mut image := page
  for index in model.orders[nearest].sequence.toArray do
    let face := model.faces.get index
    let vertex := points.get (face.corners[0]'(by have := face.enough; omega))
    if (normals.get face.normal).facesEye vertex then
      image := Raster.fill image (outline route face points levels)
  return image

/-- The selected mesh is shared across instances. Its transform and
    painter's order depend on the pose of both the object and camera. -/
def render (flight : Animation route) (background : Page) (step : Fin route.frames) : Page := Id.run do
  let pose := flight.motion.get step
  let mut visible : Array Instance := #[]
  for i in List.finRange route.count do
    if let .visible placement := pose.objects.get i then
      let model := flight.models.get (flight.instances.get i)
      let view := pose.camera.compose placement
      let center := model.points.get model.orders[0].center
      let depth := match route with
        | .city =>
          if model.background then 1000000000
          else if model.saucer && 900 ≤ step.val && step.val < 1099 then 1
          else (view.point center).z.whole
        | .landing => (view.point center).z.whole
      visible := visible.push ⟨model,view,depth⟩
  let sorted := visible.insertionSort fun a b => a.depth > b.depth
  return sorted.foldl (draw route) background

end Second.Flight
