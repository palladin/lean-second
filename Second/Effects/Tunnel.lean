import Second.Bytes
import Second.Scene

namespace Second.Tunnel

private abbrev Coordinate := Fixed .pixel 0 UInt16
private abbrev Point := Coordinate × Coordinate
private abbrev Circle := Vector Point 64
private abbrev Page := Pixels 320 200
private abbrev Address := Fin (320*200)
private abbrev Trail := Vector (Option Address) 64

abbrev State := Page × Vector Trail 77

/-- Each ring passes through 77 depths, from 80 down to 4. The path
    supplies its center and the depth selects a circle from the point data. -/
private structure Geometry where
  center : Nat → Point
  circles : Vector Circle 77

private def geometry (path : Bytes (2*(4097+2049))) (points : Bytes (138*64*4)) : Geometry :=
  let sine := (path.slice 0 (2*4096)).words.map (Fixed.ofWhole (u := .pixel))
  let cosine := (path.slice (2*4097) (2*2048)).words.map (Fixed.ofWhole (u := .pixel))
  let wave (n : Nat) := sine.get (Fin.ofNat 4096 n)
  let center (t : Nat) := (-wave (3*t), wave (2*t) - cosine.get (Fin.ofNat 2048 t) + wave 0)
  let circles := Vector.ofFn fun i : Fin 77 =>
    let depth := 80 - i.val
    let radius : Fin 138 := ⟨16384 / (7*depth + 95), by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      omega⟩
    Vector.ofFn fun j : Fin 64 =>
      let offset := 4 * (64 * radius.val + j.val)
      (Fixed.ofWhole (points.word offset).toUInt16, Fixed.ofWhole (points.word (offset+2)).toUInt16)
  ⟨center, circles⟩

private def palette : Palette := Vector.ofFn fun i =>
  let k := i.val
  if k == 255 then ⟨0, 63, 0⟩
  else if blank : k ≤ 64 ∨ k = 68 ∨ k = 132 then .black
  else if bright : k < 128 then .gray ⟨128-k, by omega⟩
  else .gray ⟨(192-k)*3/5, by omega⟩

private def address (p shift : Point) : Option Address :=
  let x := (p.1 + shift.1).whole.toNat
  let y := (p.2 + shift.2).whole.toNat
  if h : x < 320 ∧ y < 200 then some ⟨320*y + x, by omega⟩ else none

/-- Erase and redraw each dot together. This order determines the color
    at intersections, including when a dot moves outside the viewport. -/
private def stroke (shape : Circle) (shift : Point) (ink : UInt8) (old : Trail) :
    StateM Page Trail :=
  Vector.ofFnM fun i => do
    if let some prev := old.get i then modify (·.set prev.val 0)
    let next := address (shape.get i) shift
    if let some dst := next then modify (·.set dst.val ink)
    return next

private def draw (g : Geometry) (t : Fin 1061) (state : State) : Frame × State :=
  let (page, history) := state
  let eye := if t.val < 95 then (.ofWhole 0, .ofWhole 0) else g.center (t.val - 95)
  -- A ring born at tick b is visible at ages 20 through 96. Births stop
  -- at tick 957. Index the trails by the order of the visible rings.
  let youngest := max 20 (t.val - 957)
  let ring (slot : Nat) (old : Trail) : StateM Page Trail := do
    let age := youngest + slot
    if outside : age > 96 ∨ age > t.val then return old
    else
      let born := t.val - age
      let (x, y) := g.center born
      let shape := g.circles.get ⟨age - 20, by omega⟩
      let ramp := if (born+1) % 16 < 8 then 64 else 128
      let ink := UInt8.ofNatLT (ramp + (10*(100-age) + 6)/13) (by
        unfold UInt8.size
        dsimp [ramp]
        split <;> omega)
      stroke shape (x - eye.1, y - eye.2) ink old
  let (trails, pixels) := (history.mapIdxM ring).run page
  (⟨320, 200, pixels, palette⟩, pixels, trails)

def scene (path : Bytes (2*(4097+2049))) (points : Bytes (138*64*4)) : Scene 1061 :=
  Scene.stateful ((.replicate _ 0, .replicate _ (.replicate _ none)) : State)
    (draw (geometry path points))

end Second.Tunnel
