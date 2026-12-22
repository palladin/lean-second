import Second.Fixed

namespace Second.Geometry

inductive Space where
  | model | world | camera

abbrev Coord := Fixed .world 0

/-- The basis is part of a coordinate, so translations must be in the same space. -/
structure Vec (basis : Space) where
  x : Coord
  y : Coord
  z : Coord

def xyz (x y z : Int) : Vec basis := ⟨.ofWhole x, .ofWhole y, .ofWhole z⟩

instance : Add (Vec basis) :=
  ⟨fun p q => ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩⟩

abbrev Row (frac : Nat) := Vector (Fixed .scalar frac) 3

structure Matrix (src dst : Space) (frac : Nat) where
  x : Row frac
  y : Row frac
  z : Row frac

/-- Accumulate the three terms at full precision. Only the row sum is rounded. -/
def Matrix.apply (m : Matrix src dst f) (p : Vec src) : Vec dst :=
  let dot (row : Row f) : Coord :=
    (p.x.scale row[0] + p.y.scale row[1] + p.z.scale row[2]).down 0 (by omega) (by
      unfold ShiftFits
      exact Nat.lt_succ_self _)
  ⟨dot m.x, dot m.y, dot m.z⟩

abbrev Face (vertices : Nat) := Vector (Fin vertices) 3

structure Mesh (vertices faces : Nat) where
  points : Vector (Vec .model) vertices
  triangles : Vector (Face vertices) faces

/-- A direction has no translation and retains fourteen fractional bits. -/
structure Normal (basis : Space) where
  private mk ::
  direction : Row 14

def normal (x y z : Int16) : Normal basis :=
  ⟨#v[.literal x.toInt rfl, .literal y.toInt rfl, .literal z.toInt rfl]⟩

private def dot (a b : Row 14) : Fixed .scalar 28 :=
  a[0].scale b[0] + a[1].scale b[1] + a[2].scale b[2]

def Normal.brightness (n light : Normal basis) : Fin 256 :=
  let v := (dot n.direction light.direction).wrapDword.scale (.literal (f := 0) 128)
  ⟨min 255 ((v.down 0).whole + 128).toNat, by omega⟩

def Normal.facesEye (n : Normal .camera) (p : Vec .camera) : Bool :=
  let d := n.direction
  decide (p.x.scale d[0] + p.y.scale d[1] + p.z.scale d[2] < .literal 0)

structure Affine (src dst : Space) where
  rotation : Matrix src dst 14
  translation : Vec dst

def Affine.point (a : Affine src dst) (v : Vec src) : Vec dst :=
  let p := a.rotation.apply v + a.translation
  ⟨p.x.wrapDword, p.y.wrapDword, p.z.wrapDword⟩

def Affine.direction (a : Affine src dst) (n : Normal src) : Normal dst :=
  -- Vertex rotation uses dwords, normal rotation uses their signed low words.
  let rotate (row : Row 14) :=
    ((dot (row.map Fixed.wrapWord) n.direction).wrapDword.down 14).wrapWord
  ⟨#v[rotate a.rotation.x, rotate a.rotation.y, rotate a.rotation.z]⟩

def Affine.compose (a : Affine mid dst) (b : Affine src mid) : Affine src dst :=
  let row (r : Row 14) : Row 14 := Vector.ofFn fun i =>
    (dot r #v[b.rotation.x[i], b.rotation.y[i], b.rotation.z[i]]).wrapDword.down 14
  ⟨⟨row a.rotation.x, row a.rotation.y, row a.rotation.z⟩, a.point b.translation⟩

end Second.Geometry
