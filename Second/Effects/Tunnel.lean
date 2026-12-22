import Second.Assets
import Second.Scene

namespace Second.Tunnel

private abbrev Page := Pixels 320 200
private abbrev Address := Fin (320*200)
private abbrev Trail := Vector (Option Address) 64

abbrev State := Page × Vector Trail 77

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
  let eye := if t.val < 95 then (.ofWhole 0, .ofWhole 0) else g.centers.get ⟨t.val-95,by omega⟩
  -- A ring born at tick b is visible at ages 20 through 96. Births stop
  -- at tick 957. Index the trails by the order of the visible rings.
  let youngest := max 20 (t.val - 957)
  let ring (slot : Nat) (old : Trail) : StateM Page Trail := do
    let age := youngest + slot
    if outside : age > 96 ∨ age > t.val then return old
    else
      let born := t.val - age
      let (x, y) := g.centers.get ⟨born,by omega⟩
      let shape := g.circles.get ⟨age - 20, by omega⟩
      let ramp := if (born+1) % 16 < 8 then 64 else 128
      let ink := UInt8.ofNatLT (ramp + (10*(100-age) + 6)/13) (by
        unfold UInt8.size
        dsimp [ramp]
        split <;> omega)
      stroke shape (x - eye.1, y - eye.2) ink old
  let (trails, pixels) := (history.mapIdxM ring).run page
  (⟨320, 200, pixels, palette⟩, pixels, trails)

def scene (geometry : Geometry) : Scene 1061 :=
  Scene.stateful ((.replicate _ 0, .replicate _ (.replicate _ none)) : State)
    (draw geometry)

end Second.Tunnel
