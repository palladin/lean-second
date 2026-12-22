import Second.Flight.Model

namespace Second.Embedded
open Flight Geometry

def positions (x y z : Vector Int n) : Vector (Vec basis) n :=
  Vector.ofFn fun i => xyz x[i] y[i] z[i]

def directions (x y z : Vector Int16 n) : Vector (Normal .model) n :=
  Vector.ofFn fun i => normal x[i] y[i] z[i]

def order (center : Fin nv) (sequence : Vector (Fin nf) nf)
    (unique : sequence.toList.Nodup := by native_decide) : Order nv nf :=
  ⟨center, sequence, unique⟩

/-- Each column is a signed Q14 matrix coefficient or a translation
    in the destination basis. No file flags or deltas reach the renderer. -/
def transforms (src dst : Space) (offsets : Vector (Vec dst) n)
    (columns : Vector (Vector Int16 n) 9) : Vector (Affine src dst) n :=
  Vector.ofFn fun i =>
    let row (r : Fin 3) : Row 14 := Vector.ofFn fun c =>
      .literal (columns[3*r.val+c.val].get i).toInt rfl
    ⟨⟨row 0,row 1,row 2⟩, offsets[i]⟩

/-- Share recurring object placements. The leading entry is the explicit
    hidden state, so even an inactive slot is a valid table index. -/
def motion (route : Route) (cameras : Vector (Affine .world .camera) route.frames)
    (pool : Vector (Affine .model .world) n)
    (indices : Vector (Fin (1+n)) (route.frames * route.count)) : Vector (Pose route) route.frames :=
  let slots := #v[Placement.hidden] ++ pool.map Placement.visible
  Vector.ofFn fun i =>
    let objects := Vector.ofFn fun j : Fin route.count =>
      let k : Fin (route.frames * route.count) := ⟨i.val * route.count + j.val, by
        have := Nat.mul_le_mul_right route.count i.isLt
        rw [Nat.succ_mul] at this
        omega⟩
      slots.get (indices.get k)
    ⟨cameras.get i,objects⟩

end Second.Embedded
