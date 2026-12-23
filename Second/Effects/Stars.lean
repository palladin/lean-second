import ShowAssets
import Second.Scene

namespace Second.Stars

private abbrev Page := Pixels 320 100
private def blank : Page := .replicate _ 0

private abbrev Coordinate := BoundedFixed .world 0 (-512) 511
private abbrev Scale := BoundedFixed .scalar 14 0 31457

private structure Star where
  x : Coordinate
  y : Coordinate
  depth : UInt8

structure State where
  private points : Vector Star 1024
  private seed : UInt32
  private waiting : Fin 1025
  private pages : Vector Page 64

-- The full product supplies the coordinate. Only the low 32 bits of
-- the multiply-add feed back into the random number generator.
private def coordinate (seed : UInt32) : Coordinate × UInt32 :=
  let product := seed.toUInt64 * 0x343fd
  let value := (product >>> 32).toNat%1024
  (.ofScaled ((value:Int)-512),product.toUInt32 + 0x269ec3)

private def spawn (z : UInt8) (seed : UInt32) : Star × UInt32 :=
  let (x,s) := coordinate seed
  let (y,s) := coordinate s
  (⟨x,y,z⟩,s)

private def projection (focal : Fin 145) : Vector Scale 256 :=
  Vector.ofFn fun i =>
    let k := focal.val*32768/(150+4*i.val)
    have : k < 31458 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 150+4*i.val)).2 (by omega)
    .ofFin (⟨k,this⟩ : Fin 31458)

private def horizontal := projection 144
private def vertical := projection 108

private def illuminate (p : Page) (i : Fin 32000) (shade : UInt8) :=
  p.set i.val (p.get i ||| shade) i.isLt

/-- After the first text mark each star also writes to a second page
    seventeen slots ahead. Overlapping stars combine their intensity bits. -/
private def advance (s : State) (slot : Fin 64) (double : Bool) : State := Id.run do
  let count := if double then 1024 else 512
  let waiting : Fin 1025 := ⟨s.waiting.val-(if double then 4 else 1),by omega⟩
  let other := slot+17
  let (front,pages) := s.pages.swapAt slot.val blank
  let (echo,pages) := pages.swapAt other.val blank
  let mut a := front
  let mut b := echo
  let mut seed := s.seed
  let mut stars := s.points
  for h : i in [:count] do
    have cap : count ≤ 1024 := by unfold count; split <;> decide
    have : i < 1024 := Nat.lt_of_lt_of_le h.upper cap
    let p := stars[i]
    -- Depth wraps in a byte. A crossing respawns at 254 or 255.
    let z := p.depth-2
    if p.depth < 2 then
      let (next,rng) := spawn z seed
      stars := stars.set i next
      seed := rng
      continue
    stars := stars.set i {p with depth := z}
    if count-i < waiting.val then continue
    let x := 160 + ((p.x.scale (horizontal.get z.toFin)).down 0).whole
    let y := 100 + ((p.y.scale (vertical.get z.toFin)).down 0).whole
    if fits : 0 ≤ x ∧ x < 320 ∧ 0 ≤ y ∧ y < 100 then
      let index : Fin 32000 := ⟨320*y.toNat+x.toNat,by omega⟩
      let shade := if z ≥ 180 then 1 else if z ≥ 110 then 2 else 3
      a := illuminate a index shade
      if double then b := illuminate b index shade
  return ⟨stars,seed,waiting,(pages.set slot.val a).set other.val b⟩

private def start : State := Id.run do
  let mut seed : UInt32 := 0
  let mut points := Vector.replicate 1024 (spawn 0 0).1
  for hi : i in [:1024] do
    let depth := UInt8.ofNatLT (255-i%256) (by unfold UInt8.size; omega)
    let (p,rng) := spawn depth seed
    points := points.set i p hi.upper
    seed := rng
  let mut state : State := ⟨points,seed,512,.replicate _ blank⟩
  for i in [1:101] do state := advance state (Fin.ofNat 64 i) false
  return state

private def strip := Embedded.starStrip

private def colors (tick : Nat) : Palette :=
  let base : Vector Color 8 := #v[.black,⟨17,21,26⟩,⟨25,32,38⟩,⟨42,53,63⟩,
                                .black,⟨10,20,35⟩,⟨20,30,45⟩,⟨30,40,60⟩]
  Vector.ofFn fun i =>
    if h : i.val < 4 then base[i.val].map fun v =>
      Color.dac (v.val * min 255 ((tick+1)*8) / 256)
    else if h : i.val < 8 then base[i.val] else .black

private def display (s : State) (tick : Nat) : Pixels 320 400 := Id.run do
  let mut page : Pixels 320 400 := .replicate _ 0
  if tick == 0 then return page
  let top := s.pages[(100+tick)%64]
  let bottom := s.pages[(132+tick)%64]
  let second := tick ≥ 3199
  let age := tick - (if second then 3198 else 1198)
  let height := min 99 (min (age-256) (1500-age))
  let first := 151-height
  let row := if second then 101 else 1
  have limit : row ≤ 101 := by unfold row; split <;> decide
  for hy : y in [:200] do
    have : y < 200 := hy.upper
    let stars := if y < 100 then top else bottom
    let r := min y (199-y)
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let dest := 640*y+x
      if !(y == 149 && (height == 1 || height == 2)) then
        page := page.set dest stars[320*r+x] (by omega)
      if visible : first ≤ y ∧ y ≤ 146 then
        page := page.set (dest+320) strip[320*(row+y-first)+x] (by omega)
  return page

/-- DDSTARS is independent of the show clock. Use the reference player's
    finite window for both interactive playback and headless rendering. -/
def scene : Scene 8000 :=
  Scene.stateful start fun t s =>
    let frame := t.val+1
    let output : Frame := ⟨320,400,display s t.val,colors t.val⟩
    let state := if frame == 1500 then {s with waiting := 1024} else s
    let next := if frame ≤ 900 || frame > 1200 then
        advance state (Fin.ofNat 64 (100+frame)) (frame > 1200)
      else state
    (output,next)

end Second.Stars
