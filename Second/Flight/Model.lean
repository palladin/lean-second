import Second.Geometry

namespace Second.Flight
open Geometry

/-- Smooth shading consumes one normal per corner. A flat face uses its
    own normal both for culling and illumination. -/
inductive Shading (normals corners : Nat) where
  | flat
  | gouraud (indices : Vector (Fin normals) corners)

/-- VISU uses two palette ramps. Entry zero is reserved and the
    32-level ramp saturates at shade 30. Even the brightest permitted
    shade must fit in the eight-bit palette without wrapping. -/
inductive Ramp where
  | narrow (base : Fin 241)
  | wide (base : Fin 226)

def Ramp.color (ramp : Ramp) (light : Fin 256) : Fin 256 :=
  match ramp with
  | .narrow base => ⟨base.val + max 1 (light.val/16), by omega⟩
  | .wide base => ⟨base.val + min 30 (max 1 (light.val/8)), by omega⟩

structure Polygon (vertices normals : Nat) where
  count : Nat
  enough : 3 ≤ count
  corners : Vector (Fin vertices) count
  normal : Fin normals
  ramp : Ramp
  shading : Shading normals count

structure Order (vertices faces : Nat) where
  center : Fin vertices
  sequence : Vector (Fin faces) faces
  unique : sequence.toList.Nodup

/-- ORD0 identifies the center. The other eight lists order the same
    polygons for different directions of view. -/
structure Model where
  background : Bool
  saucer : Bool
  nv : Nat
  nn : Nat
  nf : Nat
  points : Vector (Vec .model) nv
  normals : Vector (Normal .model) nn
  faces : Vector (Polygon nv nn) nf
  orders : Vector (Order nv nf) 9

inductive Route where
  | landing | city

namespace Route

def meshes : Route → Nat | .landing => 3 | .city => 42
def count : Route → Nat | .landing => 5 | .city => 57
def frames : Route → Nat | .landing => 521 | .city => 1801
end Route

inductive Placement where
  | hidden
  | visible (view : Affine .model .world)

structure Pose (route : Route) where
  camera : Affine .world .camera
  objects : Vector Placement route.count

structure Animation (route : Route) where
  models : Vector Model route.meshes
  instances : Vector (Fin route.meshes) route.count
  motion : Vector (Pose route) route.frames

end Second.Flight
