import Second.Geometry
import Second.Data

namespace Second.Flight

open Geometry

structure Vertex (normals : Nat) where
  position : Vec .model
  normal : Option (Fin normals)

structure Polygon (vertices normals : Nat) where
  corners : Array (Fin vertices)
  enough : 3 ≤ corners.size
  normal : Fin normals
  base : UInt8
  shift : Fin 7
  smooth : Bool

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
  points : Vector (Vertex nn) nv
  normals : Vector (Normal .model) nn
  faces : Vector (Polygon nv nn) nf
  orders : Vector (Order nv nf) 9

structure Transform where
  active : Bool := false
  values : Vector Int 12 := .replicate _ 0

inductive Route where
  | landing | city

namespace Route

def meshes : Route → Nat | .landing => 3 | .city => 42
def count : Route → Nat | .landing => 5 | .city => 57
def frames : Route → Nat | .landing => 521 | .city => 1801
def bytes : Route → Nat | .landing => 16081 | .city => 77069
def angle : Route → Nat | .landing => 34 | .city => 28

end Route

/-- Each pose has a camera followed by the transforms of the instances. -/
abbrev Pose (route : Route) := Vector Transform (route.count+1)

structure Animation (route : Route) where
  models : Vector Model route.meshes
  instances : Vector (Fin route.meshes) route.count
  motion : Vector (Pose route) route.frames

namespace Decode

open Data

private def chunk (src : ByteArray) (name : String) : Read ByteArray := do
  guard ((← take src 4).data == name.toUTF8)
  let data ← take src (← long src)
  return data.data

private def normals (data : ByteArray) : Option (Σ n, Vector (Normal .model) n) := do
  let (count, _) ← (word data).run 0
  guard (count > 0)
  if h : data.size = 4 + 8*count then
    let src : Bytes (4 + 8*count) := ⟨data,h⟩
    return ⟨count, Vector.ofFn fun i =>
      let axis (k : Fin 3) := (src.word (4 + 8*i.val + 2*k.val)).toUInt16.toInt16.toInt
      normal (axis 0) (axis 1) (axis 2)⟩
  else none

private def vertices (data : ByteArray) (nn : Nat) : Option (Σ n, Vector (Vertex nn) n) := do
  let (count, _) ← (word data).run 0
  if h : data.size = 4 + 16*count then
    let src : Bytes (4 + 16*count) := ⟨data,h⟩
    let points ← Vector.ofFnM fun i : Fin count => do
      let p := 4 + 16*i.val
      let axis (k : Fin 3) := (src.dword (p + 4*k.val)).toUInt32.toInt32.toInt
      let index := src.word (p+12)
      let n ← if index == 65535 then pure none else some <$> bounded nn index
      return (⟨xyz (axis 0) (axis 1) (axis 2), n⟩ : Vertex nn)
    return ⟨count,points⟩
  else none

private def polygons (src : ByteArray) (nv nn : Nat) :
    Read (Array (Nat × Polygon nv nn)) := do
  guard ((← word src) == 0)
  let mut result := #[]
  for _ in [:src.size/6] do
    let offset ← get
    if offset + 6 > src.size then break
    let count ← byte src
    let flags ← byte src
    let base ← word src
    let normal ← liftM (bounded nn (← word src))
    -- Both flights use one-sided, flat or Gouraud-shaded faces.
    guard (base < 256 && (flags == 8 || flags == 12 || flags == 24 || flags == 28))
    let mut ids := #[]
    for _ in [:count] do
      ids := ids.push (← liftM (bounded nv (← word src)))
    if h : 3 ≤ ids.size then
      let shift : Fin 7 := ⟨6 - (flags/4)%4, by omega⟩
      let face : Polygon nv nn := ⟨ids,h,normal,base.toUInt8,shift,flags ≥ 16⟩
      result := result.push (offset,face)
    else failure
  guard (!result.isEmpty)
  if (← get) < src.size then guard ((← word src) == 0)
  guard ((← get) == src.size)
  return result

private def order (src : ByteArray) (nv : Nat) (offsets : Vector Nat nf) : Read (Order nv nf) := do
  guard ((← word src) == nf+3)
  let center ← liftM (bounded nv (← word src))
  let sequence ← Vector.ofFnM fun _ : Fin nf => do
    let address ← word src
    liftM (bounded nf (offsets.toArray.idxOf address))
  guard ((← word src) == 0)
  if (← get) < src.size then guard ((← word src) == 0)
  guard ((← get) == src.size)
  if unique : sequence.toList.Nodup then return ⟨center, sequence, unique⟩
  else failure

private def mesh (src : ByteArray) : Read Model := do
  discard <| chunk src "VERS"
  let name ← chunk src "NAME"
  let background := name[1]? == some 95
  let saucer := name.extract 1 4 == "s01".toUTF8
  let coords ← chunk src "VERT"
  let ⟨nn, ns⟩ ← liftM (normals (← chunk src "NORM"))
  let ⟨nv, vs⟩ ← liftM (vertices coords nn)
  let (faces, _) ← liftM ((polygons (← chunk src "POLY") nv nn).run 0)
  let offsets := faces.toVector.map Prod.fst
  let orders ← Vector.ofFnM fun i : Fin 9 => do
    let raw ← chunk src (if i.val == 0 then "ORD0" else "ORDE")
    let (list, _) ← liftM ((order raw nv offsets).run 0)
    return list
  discard <| chunk src "END "
  guard ((← get) == src.size)
  return ⟨background,saucer,nv,nn,faces.size,vs,ns,faces.toVector.map Prod.snd,orders⟩

def model (src : Bytes n) (valid : ((mesh src.data).run 0).isSome := by native_decide) : Model :=
  (((mesh src.data).run 0).get valid).1

/-- Translation deltas carry their own widths. The nine matrix entries
    use one mask bit apiece and share the signed byte/word selector. -/
private def delta (src : ByteArray) (mask : Nat) (i : Fin 12) : Read Int := do
  let width := if i.val < 3 then (mask >>> (2*i.val)) % 4
    else if mask &&& (16 <<< i.val) == 0 then 0
    else if mask &&& 64 == 0 then 1 else 2
  match width with
  | 0 => return 0
  | 1 => return (← byte src).toUInt8.toInt8.toInt
  | 2 => return (← word src).toUInt16.toInt16.toInt
  | _ => return (← long src).toUInt32.toInt32.toInt

private def pose (src : ByteArray) (prior : Pose route) : Read (Pose route) := do
  let mut bank := 0
  let mut result := prior
  for _ in [:src.size] do
    let mut op ← byte src
    if op == 255 then
      op ← byte src
      if op == route.angle then return result
      guard (op ≥ 128 && op < 255)
    -- City records switch between banks of sixteen objects.
    if op ≥ 192 then
      bank := 16*(op%64)
      op ← byte src
    let id ← liftM (bounded (route.count+1) (bank+op%16))
    let obj := result.get id
    let active := if op < 64 then obj.active else op ≥ 128
    let mut mask := 0
    for j in [:(op/16)%4] do
      mask := mask + ((← byte src) <<< (8*j))
    let values ← Vector.ofFnM fun i => do
      let x := obj.values.get i + (← delta src mask i)
      guard (-(2^31) ≤ x && x < 2^31)
      return x
    result := result.set id.val ⟨active,values⟩ id.isLt
  failure

private def motion (route : Route) (src : ByteArray) : Option (Vector (Pose route) route.frames) :=
  parse src do
    let mut current : Pose route := .replicate _ {}
    let mut frames := Vector.replicate route.frames current
    for h : i in [:route.frames] do
      current ← pose src current
      frames := frames.set i current h.upper
    guard ((← word src) == 65535)
    return frames

private def library (files : Vector (Σ n, Bytes n) count) : Option (Vector Model count) :=
  files.mapM fun file => (mesh file.2.data).run' 0

def models (files : Vector (Σ n, Bytes n) count)
    (ok : (library files).isSome := by native_decide) : Vector Model count :=
  (library files).get ok

def prepare (route : Route) (objects : Vector Model route.meshes)
    (master : Bytes (786+2*route.count)) (list : Bytes 8) (path : Bytes route.bytes)
    (_scene : list.dword 0 = 1 ∧ list.dword 4 = 0xffffffff := by native_decide)
    (_layout : master.dword 4 = 784 ∧ master.word 784 = route.count+1 := by native_decide)
    (indices : ∀ i : Fin route.count, let id := master.word (786 + 2*i.val)
                                      1 ≤ id ∧ id ≤ route.meshes := by native_decide)
    (valid : (motion route path.data).isSome := by native_decide) : Animation route :=
  let ids := Vector.ofFn fun i : Fin route.count =>
    let id := master.word (786 + 2*i.val)
    (⟨id-1, by have := indices i; dsimp at this; omega⟩ : Fin route.meshes)
  ⟨objects, ids, (motion route path.data).get valid⟩

end Decode
end Second.Flight
