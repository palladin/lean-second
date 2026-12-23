import Second.Audio.DMA
import Second.Display
import Second.Effects.PanicEnd

namespace Second.Bars

abbrev Page := Pixels 320 200
private def blank : Page := .replicate _ 0

/-- The first pulse follows the white flash by 54 refreshes and six
    source pairs. Subsequent pulses share the soundtrack's clock. -/
private def origin : Instant .video := 54
private def offset : Duration .source := 6

private def pulse (period : Period .source) (i : Nat) : Instant .video :=
  origin + Audio.DMA.refreshes (offset + period.times i)

private def intensity (period : Period .source) (t : Instant .video) : Nat :=
  -- Light changes on the refresh after the pulse.
  let played := Audio.DMA.elapsed (t.since origin.next)
  let n := period.cycles ⟨played.val - offset.val⟩
  if n < 5 then 0 else 15 - (t.since (pulse period n).next).val

private def wipe (period : Period .source) (t : Instant .video) : Frame := Id.run do
  let mut out : Page := .replicate _ 15
  let mut flash := 128
  for hb : b in [:4] do
    have : b < 4 := hb.upper
    let start := pulse period b + (if b == 0 then 0 else 4 : Duration .video)
    if t.val < start.val then break
    let k := (t.since start).val
    let height := min 200 ((k+1)*(k+2)/2)
    for hy : y in [:height] do
      have : y < height := hy.upper
      for hx : x in [:80] do
        have : x < 80 := hx.upper
        out := out.set (320*y+80*b+x) 0 (by omega)
    flash := match (t.since (pulse period (b+1))).val with
      | 0 => 128-16*(k-1) | 1 => 16 | 2 => 32 | 3 => 96 | _ => 128
  let colors := Vector.ofFn fun i : Fin 256 =>
    let level (k : Nat) := Color.dac (i.val*k/2)
    Color.blend .white flash ⟨level 6,level 7,level 8⟩
  return ⟨320,200,out,colors⟩

private def palette (light : Nat) : Palette := Vector.ofFn fun i =>
  let mask := i.val
  let n := mask%2 + mask/2%2 + mask/4%2 + mask/8%2
  let (r,g,b) := #v[(0,0,0),(38,33,44),(52,45,58),(67,61,73),(83,77,89)][n]
  let shine (base gain : Nat) := Color.dac ((base*64/111)*(10 + light*gain/9)/10)
  ⟨shine r 9, shine g 7, shine b 5⟩

private structure Point where
  x : Int
  y : Int
  deriving BEq

/-- Intersect the polygon with one screen axis before rounding the
    scanline crossings. The swapped coordinates make the second pass
    identical to the first. -/
private def trim (vertices : Array Point) (last : Int) : Array Point := Id.run do
  let some endPoint := vertices.back? | return #[]
  let project (a b : Point) : Point :=
    let y := max 0 (min a.y last)
    if a.y == y then a else ⟨a.x + ((b.x-a.x)*(y-a.y)).tdiv (b.y-a.y),y⟩
  let mut fromPoint := endPoint
  let mut result := #[]
  for toPoint in vertices do
    if max fromPoint.y toPoint.y ≥ 0 && min fromPoint.y toPoint.y ≤ last then
      let start := project fromPoint toPoint
      let stop := project toPoint start
      for p in [start,stop] do
        let next := {x := p.y, y := p.x : Point}
        if result.back? != some next then result := result.push next
    fromPoint := toPoint
  if result[0]? == result.back? then result := result.pop
  -- The second clipping pass would reclip a line once and trace it
  -- twice. Both XOR toggles cancel, even at rounded intersections.
  return if result.size < 3 then #[] else result

/-- Count a shared vertex only at the top end of its edge. -/
private def edge (page : Page) (p q : Point) : Page := Id.run do
  let (a,b) := if p.y < q.y then (p,q) else (q,p)
  let rise := (b.y-a.y).toNat
  let run := (b.x-a.x).natAbs
  let mut dst := page
  for hy : y in [a.y.toNat:min b.y.toNat 199] do
    have : y < min b.y.toNat 199 := hy.upper
    let offset := ((y:Int)-a.y).toNat
    let step := if offset == 0 then 0 else (offset*run+(rise+1)/2)/rise
    let col := min 319 (if a.x < b.x then a.x+step else a.x-step).toNat
    let i := 320*y+col
    dst := dst.set i (dst[i] ^^^ 1) (by omega)
  return dst

/-- Eleven long rectangles rotate about a common centre. The two axes
    have radii 256 and 16 and are measured in sixteenths of a pixel. -/
private def boxes (angle : Nat) (spacing : Int) (center : Point) : Page := Id.run do
  let wave (n : Nat) := Trig.oscillate (.ofSteps (angle+n)) 256
  let aspect (x : Int) := (x*6).tdiv 5
  let (u,v) := (wave 0, wave 256)
  let across := (aspect v * spacing).tdiv 100
  let down := (wave 512 * spacing).tdiv 100
  let point (a b : Int) : Point :=
    ⟨center.x + (aspect (16*u)*a + across*b).tdiv 16,
     center.y + (16*v*a + down*b).tdiv 16⟩
  let mut out := blank
  for k in [:11] do
    let atY := 4*(k:Int) - 20
    let a := point (-1) (atY-1)
    let b := point (-1) (atY+1)
    let c := point 1 (atY+1)
    let d := point 1 (atY-1)
    let polygon := trim (trim #[a,b,c,d] 199) 319
    if let some tail := polygon.back? then
      let mut prev := tail
      for corner in polygon do
        out := edge out prev corner
        prev := corner
  return out

private def fill (old edges : Page) (plane : Fin 4) : Page := Id.run do
  let bit := (1:UInt8) <<< plane.val.toUInt8
  let mut out := old
  for hy : y in [:200] do
    have : y < 200 := hy.upper
    let mut ink := 0
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let i := 320*y+x
      ink := ink ^^^ (edges[i] * bit)
      out := out.set i ((out[i] &&& ~~~bit) ||| ink)
  return out

structure State where
  pages : Display.Bank 8 := .clear
  angle : Nat := 45
  spin : Nat := 10
  gap : Int := 50
  velocity : Int := 0

private def center (n : Nat) : Point :=
  let phase := 17*n
  let radius := if phase < 32 then 32*phase else 64
  let drift (p : Nat) := Trig.oscillate (.ofSteps p) radius
  ⟨160+drift phase,100+drift (phase+256)⟩

private def depart (image : Page) (n : Nat) : Page :=
  let span := 320-PanicEnd.slide (n-647)
  let fine := (320-PanicEnd.slide (n-648))%8
  let dx := 320-(span/8*8+fine)
  if dx == 0 then image else
    Vector.ofFn fun i => if i.val%320 < dx then 0 else image[i.val-dx]

/-- Rotate one bitplane on each visit to a page. Between visits the
    remaining three planes supply the trail of earlier orientations. -/
private def draw (period : Period .source) (elapsed : Fin 2146) (s : State) : Frame × State := Id.run do
  let t := elapsed.val
  if t == 2145 then return (⟨320,200,blank,Display.mode13⟩,s)
  if t < 189 then return (wipe period ⟨t⟩,s)
  if t == 189 then return (.black 320 200,s)
  let colors := palette (intensity period ⟨t⟩)
  if t == 610 then return ((s.pages.latch 3).frame colors,s)
  if t == 1451 then return (.black 320 200,{gap := 6400})
  let s := if t == 611 then {s with angle := 50,spin := 10,gap := 6400,velocity := 0} else s
  let first := t < 611
  let spiral := t ≥ 1452
  let n := t - (if first then 190 else if spiral then 1452 else 611)
  let count := if spiral then 4 else 8
  let index (i : Nat) : Fin 8 := ⟨i%count,by unfold count; split <;> omega⟩
  -- The display address is latched one page behind the writer. On the
  -- first reversal both addresses still belong to the preceding loop.
  let slot := if t == 611 then 4 else index n
  let display := if t == 611 then 3 else index (n-1)
  let pos := if spiral then center n else ⟨160,100⟩
  let edges := boxes s.angle (if first then s.gap else s.gap.tdiv 64) pos
  let page := (s.pages.begin slot).rasterize fun old => fill old edges (Fin.ofNat 4 (n/count))
  let bounce := decide (s.gap+s.velocity < if first then 25 else 0)
  let next := { s with
    pages := s.pages.commit page
    angle := s.angle + (if first then 2 else s.spin/10)
    spin := s.spin+1
    gap := if bounce then s.gap else s.gap+s.velocity
    velocity := (if bounce then -s.velocity else s.velocity)-1 }
  let visible := (next.pages.latch display).scan
  return (⟨320,200,if spiral then depart visible n else visible,colors⟩,next)

def scene (period : Period .source) : Scene 2146 :=
  Scene.stateful ({} : State) (draw period)

end Second.Bars
