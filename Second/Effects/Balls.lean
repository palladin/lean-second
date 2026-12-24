import Second.Trig
import Second.Scene
import Second.Scanout
import Second.Display

namespace Second.Balls

open Scanout

abbrev stores := 512 * 8

abbrev Coordinate := BoundedFixed .world 4 (-32768) 32767
abbrev Height := Coordinate
abbrev Gravity := BoundedFixed .velocity 4 0 3

/-- Launch speed is at most 300. Only gravity can increase its magnitude. -/
abbrev Speed (steps : Nat) :=
  BoundedFixed .velocity 4 (-300 - 3 * steps) (300 + 3 * steps)

structure Motion (steps : Nat) where
  x : Coordinate := .ofScaled 0
  y : Height := .ofScaled (-19440)
  z : Coordinate := .ofScaled 0
  vy : Speed steps := .ofScaled 0

/-- The erase addresses belong to the slot, even across a new launch.
    Address zero is a real write in the first frame. -/
structure Particle (steps : Nat) extends Motion steps where
  shadow : Address := 0
  body : Address := 0

abbrev Cloud (steps : Nat) := Vector (Particle steps) 512

-- A launch is independent of the simulation step at which it is used.
private abbrev Launch := Motion 0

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

/-- The retail emitter reads an uninitialised cursor before reducing
    it modulo 512. In the Staging run that first record aliases the
    sine table. Model just its four signed writes, local to this scene. -/
private def sine (a : Angle) : BoundedFixed .scalar 8 (-19440) 256 :=
  match a.phase.val with
  | 427 | 429 | 434 => .ofScaled 0
  | 428 => .ofScaled (-19440)
  | _ => (Trig.sin a).widen _ _

private def cosine (a : Angle) := sine (a + .literal 256)

private def wave (radius : BoundedFixed .world 4 lo hi)
    (phase : BoundedFixed .scalar 8 (-19440) 256) : Coordinate :=
  ((radius.scale phase).down 4).wrap16

private def orbit (angle : Angle) (radius : BoundedFixed .world 4 lo hi)
    (y : Height) (vy : Speed 0) : Launch :=
  ⟨wave radius (cosine angle), y, wave radius (sine angle), vy⟩

private def sweep (t : Fin 499) : Launch :=
  let height : BoundedFixed .world 4 4000 22000 := .ofScaled (max 4000 (22000 - t.val*100) : Nat)
  let amplitude := BoundedFixed.constant (u := .world) (f := 4) 2560
  let vertical := (amplitude.scale (cosine (.ofSteps (t.val*13)))).down 4
  let axis (rate : Nat) := wave (.constant 10240) (sine (.ofSteps (t.val*rate)))
  ⟨axis 11, (vertical.sub height).wrap16, axis 17, .ofScaled 0⟩

private def ring (t : Fin 400) : Launch :=
  orbit (.ofSteps (t.val*15)) (.constant 14080) (.ofScaled 4000) (.ofScaled (-260))

private def vortex (t : Fin 800) : Launch :=
  let peak := BoundedFixed.constant (u := .world) (f := 0) 32
  let r := (peak.scale (sine (.ofSteps (900+t.val)))).trunc
  let radius := r.scale (BoundedFixed.constant (f := 4) 256)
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
  -- Launch zero leaves the identical starting particles untouched.
  -- The next launch uses position 76 in the shuffled array.
  path.mapIdx fun i p => (slots.get (Fin.ofNat 512 (75+i)), p)

private def inject (cloud : Cloud n) : Cloud n :=
  if h : n < 2359 then
    let (slot, p) := launches[n]
    let fresh : Motion n := { p with vy := p.vy.widen _ _ (by omega) (by omega) }
    cloud.set slot.val { cloud[slot] with toMotion := fresh }
  else cloud

private def bounce (p : Motion n) (gravity : Gravity) : Motion (n+1) :=
  let vy : Speed (n+1) := (p.vy.add gravity).widen _ _ (by omega) (by omega)
  let y := (p.y.add vy.displacement).wrap16
  if y < .ofScaled 8105 then { p with y, vy }
  else
    let damping := BoundedFixed.constant (u := .scalar) (f := 4) (-13)
    let rebound : Speed (n+1) := ((vy.scale damping).down 4).widen _ _
      (by unfold BoundedFixed.productLo; omega) (by unfold BoundedFixed.productHi; omega)
    { p with y := (y.add rebound.displacement).wrap16, vy := rebound }

private abbrev Depth := BoundedFixed .world 2 1 (9000 + 16384)
private abbrev Axis := BoundedFixed .world 10 (-(9 * 2^19)) (9 * 2^19)

/-- Quantize each depth term separately, but retain the full product
    precision of the horizontal sum until after rotation. -/
private def rotate (p : Particle n) (c s : Trig.Rotation) : Axis × BoundedFixed .world 2 (9000-16384) (9000+16384) :=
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

/-- The drawing routine also reads the word under a clipped sprite.
    Two reads beyond the floor affect visible erases in Staging.
    The words at offsets 77 and 99 past the page differ. -/
private def background (pos : Nat) : Fin 191 :=
  let y := pos / 320
  if y < 100 then 0 else if h : y < 200 then ⟨64 + y - 100,by omega⟩
  else if pos == 64099 || pos == 64100 then 190 else 187

private def floor : Page := Pixels.ofFn fun i =>
  UInt8.ofNatLT (background i.val).val (by unfold UInt8.size; omega)

/-- On a rejected projection the last two bytes read by the body
    restore become the next shadow address, in little-endian order. -/
def clippedShadow (body : Address) : Address :=
  let lo := background (body.val + 640)
  let hi := background (body.val + 641)
  ⟨lo.val + 256*hi.val,by omega⟩

private def palette : Palette := Vector.ofFn fun i =>
  let k := i.val
  if k < 64 then
    let light := 100 + k/4 * 9
    let shade (v : Nat) := Color.dac (v * light / 256)
    match k % 4 with
    | 1 => ⟨4, shade 25, shade 30⟩
    | 2 => ⟨8, shade 40, shade 45⟩
    | 3 => ⟨16, shade 55, shade 60⟩
    | _ => .black
  else if k < 164 then
    let c := 64 - 256 / (k - 64 + 4)
    .gray (Color.dac (c*c / 256))
  else if k == 255 then ⟨31,0,15⟩
  else Display.mode13[i]

private def lighting (tick : Fin 2580) : Palette :=
  let frame := tick.val - 130
  if tick.val < 130 then
    palette.map fun c => c.map fun v => ⟨v.val - (65 - (tick.val+1)/2),by omega⟩
  else if frame < 2360 then palette
  else if frame < 2400 then
    let lift (v : Fin 64) (n : Nat) := Color.dac (v.val + n*(frame-2360))
    palette.map fun c => ⟨lift c.r 3, lift c.g 3, lift c.b 4⟩
  else .replicate 256 (.gray ⟨63 - 2*(frame-2400),by omega⟩)

/-- Eight store positions per slot. The two shadow stores precede
    three rows of background restoration and three rows of new pixels. -/
private def store (slot : Fin 512) (part : Fin 8) : Fin stores :=
  ⟨8*slot.val + part.val,by unfold stores; omega⟩

@[inline] private def restore (k : Fin stores) (base width : Nat) : Paint stores Unit :=
  Paint.each width fun i => do
    let pos := base+i.val
    if h : pos < 320*200 then Paint.put k ⟨pos,h⟩ floor[pos]

private def eraseBody (slot : Fin 512) (base : Address) : Paint stores Unit :=
  Paint.each 3 fun row =>
    restore (store slot ⟨2+row.val,by omega⟩) (base.val+320*row.val) 4

private def ball (slot : Fin 512) (base : Address) (depth : Depth) :
    Paint stores Unit := do
  let shade := (((depth.down 0).whole / 64 - 31)*3).tdiv 4 + 8
  let rim := UInt8.ofNatLT (2 + 4 * (15 - min 15 shade.toNat)) (by unfold UInt8.size; omega)
  let pair (part : Fin 8) (offset : Nat) (a b : UInt8) : Paint stores Unit := do
    let k := store slot part
    Paint.write k (base.val+offset) a
    Paint.write k (base.val+offset+1) b
  pair 5 1 rim rim
  pair 6 320 rim (rim+1)
  pair 6 322 (rim+1) rim
  pair 7 641 rim rim

private def address (x y : Int) (hx : 0 ≤ x ∧ x < 320) (hy : 0 ≤ y ∧ y < 200) : Address :=
  ⟨320*y.toNat + x.toNat,by omega⟩

private def stepParticle (slot : Fin 512)
    (c s : Trig.Rotation) (gravity : Gravity) (p : Particle n) :
    Paint stores (Particle (n+1)) := do
  let (u, distance) := rotate p c s
  -- A depth of one already puts the shadow well below the screen.
  let depth : Depth := distance.clip 1 (9000+16384)
  let x := screen 160 u depth
  let ground := screen 100 (BoundedFixed.constant 524288) depth
  if h : (0 ≤ x ∧ x < 320) ∧ (0 ≤ ground ∧ ground < 200) then
    let shadow := address x ground h.1 h.2
    restore (store slot 0) p.shadow.val 2
    Paint.write (store slot 1) shadow.val 87
    Paint.write (store slot 1) (shadow.val+1) 87
    let next := bounce p.toMotion gravity
    let y := screen 100 (next.y.up 10) depth
    eraseBody slot p.body
    if hy : 0 ≤ y ∧ y < 200 then
      let body := address x y h.1 hy
      ball slot body depth
      return ⟨next,shadow,body⟩
    else return ⟨next,shadow,p.body⟩
  else
    eraseBody slot p.body
    restore (store slot 5) p.shadow.val 2
    let frozen : Motion (n+1) := { p.toMotion with vy := p.vy.widen _ _ (by omega) (by omega) }
    return ⟨frozen,clippedShadow p.body,p.body⟩

/-- The camera oscillates, then gains one angular step per tick every
    64 ticks. Sum the completed groups and the current partial group. -/
private def camera (age : Nat) : Angle :=
  let base := ((BoundedFixed.constant (u := .scalar) (f := 0) 256).scale
    (sine (.ofSteps (2 * min 1900 age)))).trunc.whole
  let spin := age - 1900
  let groups := spin / 64
  let distance := (groups + 1) * (32 * groups + spin % 64)
  .ofSteps (base - distance)

/-- A launch overwrites motion in one slot. Erases and new draws then
    run in slot order, so a late erase may cut into an earlier sprite. -/
def paint (t : Fin 2450) (cloud : Cloud t.val) :
    Paint stores (Cloud (t.val+1)) :=
  let angle := camera t.val
  -- The DOS shift stores a signed word. The overwritten height thus
  -- produces a small positive coefficient, inside the usual Q14 range.
  let coefficient (a : Angle) : Trig.Rotation :=
    ((sine a).up 14).wrap16.clip (-16384) 16384
  let c := coefficient (angle + .literal 256)
  let s := coefficient angle
  let gravity : Gravity := .ofScaled (3 - ((t.val+1)/32 - 59) : Nat)
  let launched := inject cloud
  Vector.ofFnM fun slot => stepParticle slot c s gravity launched[slot]

structure State (steps : Nat) where
  cloud : Cloud steps := .replicate _ {}
  page : Memory := ⟨floor⟩

abbrev Timing := Scanout.Timing stores 2442

/-- The water cue cuts the full show eight ticks before the end of
    the short version. Those last eight ticks are already black. -/
def simulation (timing : Timing) : Scene 2450 :=
  let deadlines := timing ++ Vector.replicate 8 (Sweep.complete (n := stores))
  Scene.indexed (fun t => State t.val) {} fun t state =>
    let (next,pages) := deadlines[t].run state.page (paint t state.cloud)
    (⟨320,200,pages.visible.pixels,lighting ⟨130+t.val,by omega⟩⟩, ⟨next,pages.memory⟩)

/-- The cloud (including erase addresses) and the page survive every
    refresh identically under any two scan schedules. -/
theorem simulation_stateAt (a b : Timing) (t : Fin 2451) :
    (simulation a).stateAt t = (simulation b).stateAt t := by
  apply Scene.indexed_stateAt_congr
  intro i state
  exact congrArg (fun r : Cloud (i.val+1) × Memory => State.mk r.1 r.2)
    (Sweep.retained_eq _ _ _ _)

def scene (timing : Timing) : Scene 2580 :=
  -- The cube's tripled rows persist for two black refreshes.
  let transfer : Pixels 320 400 := Pixels.ofFn fun i =>
    floor[320*(i.val/960) + i.val%320]
  let lead : Scene 130 := Scene.draw fun t =>
    if t.val < 2 then ⟨320,400,transfer,.replicate _ .black⟩
    else ⟨320,200,floor,lighting (t.castLE (by decide))⟩
  lead.seq (simulation timing)

end Second.Balls
