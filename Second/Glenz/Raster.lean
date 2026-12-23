import Second.Glenz.Schedule
import Second.Scanout

namespace Second.Glenz

abbrev Page := Pixels 320 200
def blank : Page := .fill 0

/-- Two shared edges can cancel all their color bits and still cost
    time to process. Keep the two quantities in separate planes. -/
structure Edges where
  toggles : Page := blank
  crossings : Page := blank

/-- Half-open edges count a shared vertex just once. Divide the Q16
    slope toward zero, then take the high word of the running position. -/
def Edges.line (edges : Edges) (p q : Point) (ink : UInt8) : Edges := Id.run do
  if p.y == q.y then return edges
  let (a,b) := if p.y < q.y then (p,q) else (q,p)
  let dx := ((b.x-a.x).toInt * 65536).tdiv (b.y.toInt-a.y.toInt)
  let mut ⟨bits,counts⟩ := edges
  for hy : y in [a.y.toInt.toNat:min 200 b.y.toInt.toNat] do
    have : y < min 200 b.y.toInt.toNat := hy.upper
    let x := max 1 (min 319 (a.x.toInt + ((y-a.y.toInt)*dx)/65536))
    let i : Fin (320*200) := ⟨320*y + x.toNat, by omega⟩
    bits := bits.set i.val (bits.get i ^^^ ink)
    counts := counts.set i.val (counts.get i + 1)
  return ⟨bits,counts⟩

def Edges.triangle (edges : Edges) (t : Triangle) (ink : UInt8) : Edges :=
  ((edges.line t.a t.b ink).line t.b t.c ink).line t.c t.a ink

/-- A double-word area is shifted into a signed word. In the bright
    mode the second shift still receives bit zero of the high word. -/
def brightness (area : Int32) (bright : Bool) : Fin 64 :=
  let a := area.toUInt32
  let k := (a >>> 8).toUInt16
  let level := if bright then k + ((k >>> 1) ||| ((a >>> 1).toUInt16 &&& 0x8000))
               else (a >>> 7).toUInt16
  Color.dac level.toInt16.toInt.toNat

/-- Allocating a bank consumes the light register. On the first draw
    the blue component is zero and red uses the remaining search count. -/
private def material (face : Fin 24) (area : Int32) (lease : Lease) (bright : Bool)
    (floor colors : Palette) : UInt8 × Palette := Id.run do
  let even := face.val % 2 == 0
  let (bank,red,blue) ← match lease with
    | .back => return (if even then 4 else 0, colors)
    | .fresh b => pure (b,15-b.slot.val,0)
    | .held b => pure (b,if bright then 10 else 7,(brightness area bright).val)
  let mut out := colors
  for low in List.finRange 16 do
    let bg := floor[low.val]
    let add (v : Nat) (c : Fin 64) := Color.dac (v+c.val/4)
    let color := if even then ⟨add red bg.r,add (blue/2) bg.g,add blue bg.b⟩
                 else ⟨add blue bg.r,add blue bg.g,add blue bg.b⟩
    out := out.set (bank.index low).val color
  return ((bank.index 0).val.toUInt8, out)

private def glass (mesh : Surface) (layout : Layout) (bright : Bool)
    (floor colors : Palette) : Edges × Palette := Id.run do
  let mut out : Edges := {}
  let mut palette := colors
  for i in List.finRange 24 do
    let t := mesh[i]
    let (ink,next) := material i t.area layout[i] bright floor palette
    palette := next
    out := out.triangle t ink
  return (out,palette)

private def ruby (mesh : Surface) (edges : Edges) : Edges := Id.run do
  let mut out := edges
  for i in List.finRange 24 do
    let t := mesh[i]
    let ink := if t.area < 0 then (if i.val%2 == 0 then 4 else 2) else (i.val%2).toUInt8
    out := out.triangle t ink
  return out

def raster (shape : Pose) (banks : Assignment shape) (floor colors : Palette) : Edges × Palette :=
  match shape with
  | .glass mesh => glass mesh banks.layout false floor colors
  | .both inner shell bright =>
    let (edges,palette) := glass inner banks.layout bright floor colors
    (ruby shell edges,palette)
  | .shell mesh => (ruby mesh {},colors)

/-- The renderer compares old and new spans and writes directly into
    video memory. Scanout can see a mix, but the next draw always reads
    the completed page, never the transient picture sent to the display. -/
structure Display where
  ink : Page := blank
  vram : Scanout.Memory
  colors : Palette

/-- Finish the entire span merge, including writes that scanout misses.
    Each byte is visited once in increasing address order. -/
def merge (previous : Display) (edges : Edges) (colors : Palette)
    (board : Page) (t : Tick) : Display := Id.run do
  let mut bits := edges.toggles
  let mut memory := previous.vram.pixels
  let n := t.val+1
  let clearing := 765 ≤ n && n < 790
  let first := 320*(150+2*(n-765))
  for hy : y in [:200] do
    have : y < 200 := hy.upper
    let mut ink := (0 : UInt8)
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      let i : Fin (320*200) := ⟨320*y+x, by omega⟩
      ink := ink ^^^ bits.get i
      bits := bits.set i.val ink
      if clearing && first ≤ i.val && i.val < first+640 then
        memory := memory.set i.val 0
      if ink != previous.ink.get i then
        let paper := if n < 765 || i.val ≥ first+640 then board.get i else 0
        memory := memory.set i.val (ink ||| paper)
  return ⟨bits,⟨memory⟩,colors⟩

/-- Span merging visits addresses in increasing order. The first
    unfinished address on each line separates new pixels from old ones. -/
abbrev Timing := Scanout.Timing 64000 drawTicks

def scan (previous current : Scanout.Memory) (sweep : Scanout.Sweep 64000) : Scanout.Visible := Id.run do
  if sweep.samples.isEmpty then
    if sweep.first.val == 64000 then return ⟨current.pixels⟩
    if sweep.first.val == 0 then return ⟨previous.pixels⟩
  let limits := sweep.lines
  let mut visible := current.pixels
  for hy : y in [:200] do
    let start := max (320*y) limits[y].val
    for hx : i in [start:320*(y+1)] do
      have : y < 200 := hy.upper
      have : i < 320*(y+1) := hx.upper
      visible := visible.set i previous.pixels[i] (by omega)
  return ⟨visible⟩

end Second.Glenz
