import Second.Effects.PanicEnd
import Second.Trig

namespace Second.Ice

private abbrev Height := Fixed .pixel 4

private structure Spring where
  top : Height := .literal 0
  bottom : Height := .literal (399*16)
  topSpeed : Height := .literal 500
  bottomSpeed : Height := .literal 500

private def rest : Height := .literal (400*16)

private def eighths (x : Height) (n : Int) : Height :=
  let value := x.scale (.literal (f := 3) n)
  if value < .literal 0 then -((-value).down 4) else value.down 4

/-- Two endpoints with gravity, a spring between them, and a damped floor. -/
private def advance (s : Spring) (i : Nat) : Spring :=
  let gravity : Height := .literal 16
  let top := s.top + s.topSpeed
  let contact := rest < s.bottom + s.bottomSpeed
  let bottom := if contact then s.bottom - gravity else s.bottom + s.bottomSpeed
  let error := bottom - top - rest
  -- The spring starts extended. Damp the first compression as well as
  -- later crossings of the rest length.
  let compressed := i != 0 && decide (s.bottom - s.top < rest)
  let flipped := decide (error < .literal 0) != compressed
  let push := eighths error 1
  let v := s.topSpeed + gravity
  let w := s.bottomSpeed + gravity
  let rebound := if contact then eighths (-w) (if i == 0 then 1 else 4) else w
  if i > 90 then
    let base := if bottom < rest - gravity then bottom else rest
    ⟨base-rest, base, .literal 0, if base == rest then .literal 0 else .literal 8⟩
  else
    ⟨top, bottom, (if flipped then eighths v 7 else v) + push, rebound - push⟩

private def motion : Vector Spring 129 := Id.run do
  let mut spring : Spring := {}
  let mut path := Vector.replicate 129 spring
  for h : i in [:129] do
    spring := advance spring i
    path := path.set i spring h.upper
  return path

private def bounds (t : Fin 785) : Int × Int :=
  if t.val < 87 then
    let elapsed := t.val-2
    let offset : Int := (25600 - 64*elapsed - 3*elapsed*(elapsed-1) : Nat) / 64
    (-offset, 400-offset)
  else
    let age := min 511 (t.val-86)
    let a := motion.get ⟨age/4, by omega⟩
    let b := motion.get ⟨age/4+1, by omega⟩
    let mix (l r : Height) :=
      let f : Int := (age%4 : Nat)
      let scaled (x : Height) := ((x.scale (Fixed.ofWhole (u := .scalar) 16)).down 0).whole
      ((scaled l*(3-f)+scaled r*f).tdiv 3).tdiv 16
    (mix a.top b.top, mix a.bottom b.bottom)

private structure Row where
  source : Fin 400
  radius : Fin 128
  deriving BEq

private inductive Line where
  | empty
  | visible (key : Row)
  | cleared (key : Row)
  deriving BEq

private abbrev Cache := Vector Line 400
private abbrev Page := Pixels 320 400
private def blank : Page := .fill 0
private def empty : Cache := .replicate _ .empty

private def stretch (v : Fin 400) (compression : Int) : Row :=
  let phase := v.val*32/25
  let wave := if phase == 256 then 255 else Trig.oscillate (.ofSteps phase) 256
  let width := (184 + (4*compression*wave+128).tdiv 256).toNat
  ⟨v, ⟨min 127 (width/2), by omega⟩⟩

private def paint (picture : Logo.Picture) (page : Page) (y : Fin 400) (row : Row) : Page := Id.run do
  let radius := row.radius.val
  let left := 160-radius
  let span := 2*radius+1
  let mut pixels := page
  for hx : x in [:span] do
    have : x < span := hx.upper
    let u := min 184 ((x*185+radius)/span)
    let ink := if u == 184 then 65 else
      let c := picture.pixels.atXY ⟨70 + u, by omega⟩ row.source
      if c == 0 then 64 else c
    pixels := pixels.set (320*y.val + left + x) ink (by omega)
  return pixels

/-- Blanking a line leaves the scaler's last source and width intact.
    When the spring reverses, a cache hit can leave that line blank. -/
private def deform (picture : Logo.Picture) (top bottom : Int) (cache : Cache) : Page × Cache := Id.run do
  let height := (bottom-top).toNat
  let compression := (400 - (bottom-top)).tdiv 8
  let mut pixels := blank
  let mut keys := cache
  for y in List.finRange 400 do
    let row := (y.val : Int) - top
    if h : 0 ≤ row ∧ row.toNat < height then
      let v := Logo.rescale 400 (⟨row.toNat, h.2⟩ : Fin height)
      let key := stretch v compression
      if cache[y] == .cleared key then continue
      keys := keys.set y.val (.visible key)
      pixels := paint picture pixels y key
    else if let .visible key := cache[y] then
      keys := keys.set y.val (.cleared key)
  return (pixels, keys)

/-- The city inherits the settled page, including its palette. Both
    the animation and this direct entry point use the same picture. -/
structure Handoff where
  private mk ::
  scene : Scene 785
  settled : Logo.Picture

def prepare (picture : Logo.Picture) : Handoff :=
  let colors := (PanicEnd.colors picture).set 64 .black
  let scene : Scene 785 := Scene.stateful empty fun t state =>
    let (a,b) := bounds t
    -- The initial drop uses a plain copy. Only the spring uses the scaler.
    let (page,keys) := deform picture a b state
    (⟨320,400,page,colors⟩,if t.val < 87 then empty else keys)
  ⟨scene,⟨(deform picture 0 400 empty).1,colors⟩⟩

end Second.Ice
