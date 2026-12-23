import Second.Flight.Model
import AssetCompiler.Data

namespace AssetCompiler.Flight
open Second Second.Flight Second.Geometry Second.Data

/-- The on-disk vertex format uses 0xffff for a missing normal.
    Resolve this distinction before constructing a smooth polygon. -/
private structure Vertex (normals : Nat) where
  position : Vec .model
  normal : Option (Fin normals)

structure Transform where
  active : Bool := false
  values : Vector Int 12 := .replicate _ 0

def bytes : Route → Nat | .landing => 16081 | .city => 77069
def angle : Route → Nat | .landing => 34 | .city => 28

abbrev RawPose (route : Route) := Vector Transform (route.count+1)

structure Film (route : Route) where
  models : Vector Model route.meshes
  instances : Vector (Fin route.meshes) route.count
  motion : Vector (RawPose route) route.frames

private def chunk (name : String) : Read size ByteArray := do
  guard ((← take 4).data == name.toUTF8)
  let data ← take (← long)
  return data.data

private def normals (data : ByteArray) : Option (Σ n, Vector (Normal .model) n) := do
  let count ← readAt data 0 word
  guard (count > 0)
  if h : data.size = 4 + 8*count then
    let src : Bytes (4 + 8*count) := ⟨data,h⟩
    return ⟨count, Vector.ofFn fun i =>
      let axis (k : Fin 3) := (src.word (4 + 8*i.val + 2*k.val)).toUInt16.toInt16
      normal (axis 0) (axis 1) (axis 2)⟩
  else none

private def vertices (data : ByteArray) (nn : Nat) : Option (Σ n, Vector (Vertex nn) n) := do
  let count ← readAt data 0 word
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

private def polygons (vertices : Vector (Vertex nn) nv) :
    Read size (Array (Nat × Polygon nv nn)) := do
  guard ((← word) == 0)
  let mut result := #[]
  for _ in [:size/6] do
    let offset ← position
    if offset + 6 > size then break
    let count ← byte
    let flags ← byte
    let base ← word
    let normal ← liftM (bounded nn (← word))
    -- Both flights use one-sided, flat or Gouraud-shaded faces.
    let ramp ← match flags with
      | 8 | 24 => Ramp.narrow <$> liftM (bounded 241 base)
      | 12 | 28 => Ramp.wide <$> liftM (bounded 226 base)
      | _ => failure
    let mut ids := #[]
    for _ in [:count] do
      ids := ids.push (← liftM (bounded nv (← word)))
    if h : 3 ≤ ids.size then
      let corners := ids.toVector
      let shading : Shading nn ids.size ← if flags ≥ 16 then do
          let normals ← liftM (corners.mapM fun i => (vertices.get i).normal)
          pure (.gouraud normals)
        else pure .flat
      let face : Polygon nv nn := ⟨ids.size,h,corners,normal,ramp,shading⟩
      result := result.push (offset,face)
    else failure
  guard (!result.isEmpty)
  if (← position) < size then guard ((← word) == 0)
  return result

private def order (nv : Nat) (offsets : Vector Nat nf) : Read size (Order nv nf) := do
  guard ((← word) == nf+3)
  let center ← liftM (bounded nv (← word))
  let sequence ← Vector.ofFnM fun _ : Fin nf => do
    let address ← word
    liftM (bounded nf (offsets.toArray.idxOf address))
  guard ((← word) == 0)
  if (← position) < size then guard ((← word) == 0)
  if unique : sequence.toList.Nodup then return ⟨center, sequence, unique⟩
  else failure

private def mesh : Read size Model := do
  let version ← chunk "VERS"
  guard (version.size ≥ 2 && readAt version 0 word == some 0x100)
  let name ← chunk "NAME"
  let background ← if fits : 1 < name.size then pure (name[1] == 95) else failure
  let saucer := name.extract 1 4 == "s01".toUTF8
  let coords ← chunk "VERT"
  let ⟨nn, ns⟩ ← liftM (normals (← chunk "NORM"))
  let ⟨nv, vs⟩ ← liftM (vertices coords nn)
  let faces ← liftM (parse (← chunk "POLY") (polygons vs))
  let offsets := faces.toVector.map Prod.fst
  let orders ← Vector.ofFnM fun i : Fin 9 => do
    let raw ← chunk (if i.val == 0 then "ORD0" else "ORDE")
    liftM (parse raw (order nv offsets))
  discard <| chunk "END "
  return ⟨background,saucer,nv,nn,faces.size,vs.map (·.position),ns,faces.toVector.map Prod.snd,orders⟩

def model (src : Bytes n) (valid : (parse src.data mesh).isSome := by native_decide) : Model :=
  (parse src.data mesh).get valid

/-- Translation deltas carry their own widths. The nine matrix entries
    use one mask bit apiece and share the signed byte/word selector. -/
private def delta (mask : Nat) (i : Fin 12) : Read size Int := do
  let width := if i.val < 3 then (mask >>> (2*i.val)) % 4
    else if mask &&& (16 <<< i.val) == 0 then 0
    else if mask &&& 64 == 0 then 1 else 2
  match width with
  | 0 => return 0
  | 1 => return (← byte).toUInt8.toInt8.toInt
  | 2 => return (← word).toUInt16.toInt16.toInt
  | _ => return (← long).toUInt32.toInt32.toInt

private def pose (prior : RawPose route) : Read size (RawPose route) := do
  let mut bank := 0
  let mut result := prior
  for _ in [:size] do
    let mut op ← byte
    if op == 255 then
      op ← byte
      if op == angle route then return result
      guard (op ≥ 128 && op < 255)
    -- City records switch between banks of sixteen objects.
    if op ≥ 192 then
      bank := 16*(op%64)
      op ← byte
    let id ← liftM (bounded (route.count+1) (bank+op%16))
    let obj := result.get id
    let active := if op < 64 then obj.active else op ≥ 128
    let mut mask := 0
    for j in [:(op/16)%4] do
      mask := mask + ((← byte) <<< (8*j))
    let values ← Vector.ofFnM fun i => do
      let x := obj.values.get i + (← delta mask i)
      -- World translations are signed dwords. Rotation coefficients
      -- in the two embedded routes also fit a signed Q14 word.
      let bits := if i.val < 3 then 31 else 15
      guard (-(2^bits) ≤ x && x < 2^bits)
      return x
    result := result.set id.val ⟨active,values⟩ id.isLt
  failure

private def motion (route : Route) (src : ByteArray) : Option (Vector (RawPose route) route.frames) :=
  parse src do
    let mut current : RawPose route := .replicate _ {}
    let mut frames := Vector.replicate route.frames current
    for h : i in [:route.frames] do
      current ← pose current
      frames := frames.set i current h.upper
    guard ((← word) == 65535)
    return frames

private def library (files : Vector (Σ n, Bytes n) count) : Option (Vector Model count) :=
  files.mapM fun file => parse file.2.data mesh

def models (files : Vector (Σ n, Bytes n) count)
    (ok : (library files).isSome := by native_decide) : Vector Model count :=
  (library files).get ok

def prepare (route : Route) (objects : Vector Model route.meshes)
    (master : Bytes (786+2*route.count)) (list : Bytes 8) (path : Bytes (bytes route))
    (_scene : list.dword 0 = 1 ∧ list.dword 4 = 0xffffffff := by native_decide)
    (_layout : master.dword 4 = 784 ∧ master.word 784 = route.count+1 := by native_decide)
    (indices : ∀ i : Fin route.count, let id := master.word (786 + 2*i.val)
                                      1 ≤ id ∧ id ≤ route.meshes := by native_decide)
    (valid : (motion route path.data).isSome := by native_decide) : Film route :=
  let ids := Vector.ofFn fun i : Fin route.count =>
    let id := master.word (786 + 2*i.val)
    (⟨id-1, by have := indices i; dsimp at this; omega⟩ : Fin route.meshes)
  ⟨objects, ids, (motion route path.data).get valid⟩

end AssetCompiler.Flight
