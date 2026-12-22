import Second.Trig
import Second.Scene

namespace Second.Balls

abbrev Coordinate := BoundedFixed .world 4 (-16384) 16383
abbrev Height := BoundedFixed .world 4 (-32768) 32767
abbrev Gravity := BoundedFixed .velocity 4 0 3

/-- Launch speed is at most 300. Only gravity can increase its magnitude. -/
abbrev Speed (steps : Nat) :=
  BoundedFixed .velocity 4 (-300 - 3 * steps) (300 + 3 * steps)

structure Particle (steps : Nat) where
  x : Coordinate := .ofScaled 0
  y : Height := .ofScaled (-19440)
  z : Coordinate := .ofScaled 0
  vy : Speed steps := .ofScaled 0

structure State where
  steps : Nat := 0
  cloud : Vector (Particle steps) 512

-- A launch is independent of the simulation step at which it is used.
private abbrev Launch := Particle 0

private def nextSeed (seed : UInt32) := seed * 214013 + 2531011

private def random : StateM UInt32 (Fin 32768) := fun seed =>
  let next := nextSeed seed
  (Fin.ofNat 32768 (next >>> 16).toNat, next)

private def emissionOrder : StateM UInt32 (Vector (Fin 512) 512) := do
  let mut order := Vector.finRange 512
  for _ in [:500] do
    let a ← random
    let b ← random
    order := order.swap (a.val % 512) (b.val % 512)
  return order

private abbrev Radius := BoundedFixed .world 4 (-14080) 14080

private def wave (radius : Radius) (phase : Trig.Sine) : Coordinate :=
  ((radius.scale phase).down 4).widen (-16384) 16383

private def orbit (angle : Angle) (radius : Radius) (y : Height) (vy : Speed 0) : Launch :=
  ⟨wave radius (Trig.cos angle), y, wave radius (Trig.sin angle), vy⟩

private def sweep (t : Fin 499) : Launch :=
  let height : BoundedFixed .world 4 4000 22000 := .ofScaled (max 4000 (22000 - t.val*100) : Nat)
  let amplitude := BoundedFixed.constant (u := .world) (f := 4) 2560
  let vertical := (amplitude.scale (Trig.cos (.ofSteps (t.val*13)))).down 4
  let axis (rate : Nat) := wave (.ofScaled 10240) (Trig.sin (.ofSteps (t.val*rate)))
  ⟨axis 11, (vertical.sub height).widen (-32768) 32767, axis 17, .ofScaled 0⟩

private def ring (t : Fin 400) : Launch :=
  orbit (.ofSteps (t.val*15)) (.ofScaled 14080) (.ofScaled 4000) (.ofScaled (-260))

private def vortex (t : Fin 800) : Launch :=
  let peak := BoundedFixed.constant (u := .world) (f := 0) 32
  let r := (peak.scale (Trig.sin (.ofSteps (900+t.val)))).trunc
  let radius := (r.scale (BoundedFixed.constant (f := 4) 256)).widen (-14080) 14080
  orbit (.ofSteps ((400+t.val)*66)) radius (.ofScaled 8000) (.ofScaled (-300))

private def scatter : StateM UInt32 Launch := do
  let coord (n : Fin 32768) : Coordinate := .ofScaled ((n.val : Int) - 16384)
  let x ← random
  let y ← random
  let z ← random
  return ⟨coord x, .ofScaled (8000 - (y.val : Int)/2), coord z, .ofScaled 0⟩

/-- Compose four local clocks into the launch sequence. The second shuffle
    of identical starting points consumes 1,000 draws before the scatter. -/
private def launches : Vector (Fin 512 × Launch) 2359 :=
  let (slots, seed) := emissionOrder.run 1
  let spray : Vector Launch 660 := (Vector.ofFnM fun _ => scatter).run' (Nat.repeat nextSeed 1000 seed)
  let path := Vector.ofFn sweep ++ Vector.ofFn ring ++ Vector.ofFn vortex ++ spray
  path.mapIdx fun i p => (slots.get (Fin.ofNat 512 (88+i)), p)

private def inject (age : Nat) (cloud : Vector (Particle n) 512) : Vector (Particle n) 512 :=
  match launches[age]? with
  | none => cloud
  | some (slot, p) =>
    let fresh : Particle n := { p with vy := p.vy.widen _ _ (by omega) (by omega) }
    cloud.set slot.val fresh

private def bounce (p : Particle n) (gravity : Gravity) : Particle (n+1) :=
  let vy : Speed (n+1) := (p.vy.add gravity).widen _ _ (by omega) (by omega)
  let y := (p.y.add vy.displacement).wrap16
  if y < .ofScaled 8105 then { p with y, vy }
  else
    let damping := BoundedFixed.constant (u := .scalar) (f := 4) (-13)
    let rebound : Speed (n+1) := ((vy.scale damping).down 4).widen _ _
      (by unfold BoundedFixed.productLo; omega) (by unfold BoundedFixed.productHi; omega)
    { p with y := (y.add rebound.displacement).wrap16, vy := rebound }

-- Each rotated term has magnitude at most 4096 at Q2. The camera is
-- far enough away that even their difference leaves a positive depth.
private abbrev Depth := BoundedFixed .world 2 (9000 - 8192) (9000 + 8192)
private abbrev Axis := BoundedFixed .world 10 (-(9 * 2^18)) (9 * 2^18)

/-- Quantize each depth term separately, but retain the full product
    precision of the horizontal sum until after rotation. -/
private def rotate (p : Particle n) (c s : Trig.Rotation) : Axis × Depth :=
  let (x, z) := (p.x, p.z)
  let origin := BoundedFixed.constant (u := .world) (f := 2) 9000
  let depth := (origin.add ((z.scale c).down 2)).sub ((x.scale s).down 2)
  let u := ((x.scale c).add (z.scale s)).down 10
  let eighth := BoundedFixed.constant (u := .scalar) (f := 3) 1
  (u.add ((u.scale eighth).down 10), depth)

private def screen (center : Int) (axis : BoundedFixed .world 10 lo hi) (depth : Depth) : Int :=
  let focal := BoundedFixed.constant (u := .pixel) (f := 0) 256
  let offset := focal.scale (axis.ratio depth 24)
  center + offset.trunc.whole

private abbrev Page := Pixels 320 200

private def floor : Page := Vector.ofFn fun i =>
  let y := i.val / 320
  if y < 100 then 0 else (64 + y - 100).toUInt8

private def palette : Palette := Vector.ofFn fun i =>
  let k := i.val
  if k < 64 then
    let light := 100 + k/4 * 9
    let shade (v : Nat) := Fin.ofNat 64 (v * light / 256)
    match k % 4 with
    | 1 => ⟨4, shade 25, shade 30⟩
    | 2 => ⟨8, shade 40, shade 45⟩
    | 3 => ⟨16, shade 55, shade 60⟩
    | _ => .black
  else
    let c := 64 - 256 / (k - 64 + 4)
    .gray (Fin.ofNat 64 (c*c / 256))

private def lighting (tick : Nat) : Palette :=
  let frame := tick - 130
  if tick < 130 then
    palette.map fun c => c.map fun v => Fin.ofNat 64 (v.val - (65 - (tick+1)/2))
  else if frame < 2360 then palette
  else if frame < 2400 then
    let lift (v : Fin 64) (n : Nat) := Fin.ofNat 64 (min 63 (v.val + n*(frame-2360)))
    palette.map fun c => ⟨lift c.r 3, lift c.g 3, lift c.b 4⟩
  else .replicate 256 (.gray (Fin.ofNat 64 (63 - 2*(frame-2400))))

private def ball (page : Page) (x y : Int) (depth : Depth) : Page :=
  let shade := (((depth.down 0).whole / 64 - 31)*3).tdiv 4 + 8
  let rim := (2 + 4 * (15 - min 15 shade.toNat)).toUInt8
  let row (p : Page) (u v : Int) (c : UInt8) :=
    Pixels.plot (Pixels.plot p u v c) (u+1) v c
  let a := row page (x+1) y rim
  let b := Pixels.plot (row (Pixels.plot a x (y+1) rim) (x+1) (y+1) (rim+1)) (x+3) (y+1) rim
  row b (x+1) (y+2) rim

private def stepParticle (c s : Trig.Rotation) (gravity : Gravity) (p : Particle n) :
    StateM Page (Particle (n+1)) := do
  let (u, depth) := rotate p c s
  let x := screen 160 u depth
  let shadow := screen 100 (BoundedFixed.constant 524288) depth
  if x < 0 || x ≥ 320 || shadow < 0 || shadow ≥ 200 then
    return { p with vy := p.vy.widen _ _ (by omega) (by omega) }
  modify fun page => Pixels.plot (Pixels.plot page x shadow 87) (x+1) shadow 87
  let next := bounce p gravity
  let y := screen 100 (next.y.up 10) depth
  if 0 ≤ y && y < 200 then modify fun page => ball page x y depth
  return next

/-- The camera oscillates, then gains one angular step per tick every
    64 ticks. Sum the completed groups and the current partial group. -/
private def camera (age : Nat) : Angle :=
  let base := Trig.oscillate (.ofSteps (2 * min 1900 age)) 256
  let spin := age - 1900
  let groups := spin / 64
  let distance := (groups + 1) * (32 * groups + spin % 64)
  .ofSteps (base - distance)

private def draw (tick : Fin 2580) (state : State) : Frame × State :=
  let colors := lighting tick.val
  if tick.val < 130 then (⟨320, 200, floor, colors⟩, state)
  else
    let age := tick.val - 130
    let cloud := inject age state.cloud
    let angle := camera age
    let c := Trig.coefficient (Trig.cos angle)
    let s := Trig.coefficient (Trig.sin angle)
    let gravity : Gravity := .ofScaled (3 - ((age+1)/32 - 59) : Nat)
    let (next, page) := (cloud.mapM (stepParticle c s gravity)).run floor
    (⟨320, 200, page, colors⟩, ⟨state.steps+1, next⟩)

def scene : Scene 2580 State :=
  ⟨{ cloud := .replicate _ {} }, draw⟩

/-- The water cue arrives as soon as the white flash has faded to black. -/
def complete : Scene 2572 State where
  start := scene.start
  step t := scene.step (t.castLE (by decide))

end Second.Balls
