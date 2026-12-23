import Std.Data.HashMap.Basic
import AssetCompiler.Flight
import AssetCompiler.Source
import AssetCompiler.Media
import AssetCompiler.Emit

namespace AssetCompiler.Flight
open Second Second.Flight Second.Geometry

def hangar := prepare .landing
  #v[model Source.model1, model Source.model2, model Source.model3]
  Source.objects Source.scenes Source.flight

def city := prepare .city (models Media.models) Media.city Media.directory Media.motion

private def vectorTerm (v : Vector (Fin n) k) := Emit.vector (v.toArray.map Emit.fin)

private def polygon (p : Polygon nv nn) : String :=
  let ramp := match p.ramp with
    | .narrow base => s!".narrow {Emit.fin base}"
    | .wide base => s!".wide {Emit.fin base}"
  let shading := match p.shading with
    | .flat => ".flat"
    | .gouraud refs => s!".gouraud {vectorTerm refs}"
  s!"(⟨{p.count}, by decide, {vectorTerm p.corners}, {Emit.fin p.normal}, " ++
    s!"{ramp}, {shading}⟩ : Flight.Polygon {nv} {nn})"

private def order (o : Order nv nf) :=
  s!"order (nv := {nv}) {Emit.fin o.center} {Emit.values o.sequence.toArray}"

private def component (v : Fixed .scalar 14) : UInt16 :=
  let (whole, fraction) := v.split
  (whole * 16384 + fraction.val).toInt16.toUInt16

private def mesh (m : Model) : String :=
  let points (get : Vec .model → Coord) := Emit.signed (m.points.toArray.map fun v => (get v).whole)
  let normals (i : Fin 3) := Emit.i16 (m.normals.toArray.map fun v => component v.direction[i])
  s!"⟨{m.background}, {m.saucer}, {m.nv}, {m.nn}, {m.nf}, " ++
  s!"positions {points Vec.x} {points Vec.y} {points Vec.z}, " ++
  s!"directions {normals 0} {normals 1} {normals 2}, " ++
  s!"{Emit.vector (m.faces.toArray.map polygon)}, {Emit.vector (m.orders.toArray.map order)}⟩"

private def transforms (basis : String) (data : Array Transform) :=
  let axis (k : Fin 3) := Emit.signed (data.map fun t => t.values[k.val])
  let matrix := (Vector.ofFn fun k : Fin 9 =>
    Emit.i16 (data.map fun t => t.values[3+k.val].toInt16.toUInt16)).toArray
  s!"(transforms {basis} (positions {axis 0} {axis 1} {axis 2}) {Emit.vector matrix})"

/-- A static object often occurs in hundreds of consecutive poses.
    Intern equal transforms once and emit only proven indices into the pool. -/
private def animation (name route : String) (film : Film r) : String := Id.run do
  let mut cache : Std.HashMap (List Int) Nat := {}
  let mut pool := #[]
  let mut ids := #[]
  for frame in film.motion.toArray do
    for i in List.finRange r.count do
      let obj := frame[i.val+1]
      if !obj.active then ids := ids.push 0
      else if let some k := cache[obj.values.toList]? then ids := ids.push k
      else
        pool := pool.push obj
        cache := cache.insert obj.values.toList pool.size
        ids := ids.push pool.size
  let cameras := transforms ".world .camera" (film.motion.toArray.map fun f => f[0])
  let objects := transforms ".model .world" pool
  let poses := s!"motion .{route} {cameras} {objects} {Emit.column (1+pool.size) ids}"
  let modelName (n : Nat) := s!"{name}Mesh{n}"
  let defs := film.models.toArray.mapIdx fun i m =>
    s!"set_option maxHeartbeats 3000000 in\nprivate def {modelName i} : Flight.Model := {mesh m}\n"
  let names := Emit.vector ((Array.range film.models.size).map modelName)
  return String.join defs.toList ++
    s!"def {name} : Flight.Animation .{route} := ⟨{names}, {Emit.values film.instances.toArray}, {poses}⟩\n"

def emit : String :=
  let palette := (Media.city.slice 16 768).colors
  s!"def cityPalette : Palette := {Emit.palette palette}\n" ++
    animation "hangar" "landing" hangar ++ animation "city" "city" city

end AssetCompiler.Flight
