import Second.Effects.Logo
import Second.Assets
import Second.Display
import Second.Glenz.Raster

namespace Second.Glenz

private def ruby : Palette := Vector.ofFn fun i =>
  let a := i.val
  let gray := a/8%2*16
  let red := gray + a%2*10 + a/2%2*30 + a/4%2*20
  ⟨Color.dac red, Color.dac gray, Color.dac gray⟩

/-- The platform bounces into the lower part of the display in sixteenths of a pixel. -/
private def heights : Vector (Fin 49) 178 := Id.run do
  let mut y : Int := 0
  let mut speed : Int := 0
  let mut values := Vector.replicate 178 (48 : Fin 49)
  for h : i in [:178] do
    speed := speed + 1
    if y+speed > 48*16 then speed := (-2*speed).tdiv 3 else y := y+speed
    values := values.set i ⟨min 48 (y.toNat/16), by omega⟩ h.upper
  return values

/-- Quantize the row stride once to Q8 before advancing through the
    texture. Dividing independently at every row moves checker edges. -/
def platformRow (y : Fin height) : Fin 100 :=
  let step := 25600 / height
  ⟨step*y.val / 256, by
    have := Nat.div_mul_le_self 25600 height
    have below : step*y.val < 25600 := by
      by_cases h : step = 0
      · simp [h]
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left y.isLt (Nat.pos_of_ne_zero h)) this
    omega⟩

private def checkerboard (src : Page) (size : Fin 49) : Page := Id.run do
  let top := 130 + size.val/2
  let mut out := blank
  for hy : y in [:min size.val (200-top)] do
    have : y < min size.val (200-top) := hy.upper
    let v := platformRow (⟨y, by omega⟩ : Fin size.val)
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      out := out.set (320*(top+y)+x) (src.get ⟨320*v.val+x, by omega⟩) (by omega)
  let base := top + size.val
  for hy : y in [:min 8 (200-base)] do
    have : y < min 8 (200-base) := hy.upper
    for hx : x in [:320] do
      have : x < 320 := hx.upper
      out := out.set (320*(base+y)+x) (src.get ⟨320*(100+y)+x, by omega⟩) (by omega)
  return out

private def wipe (title : Logo.Picture) (t : Nat) : Frame :=
  let q := (t+1)/4
  let top := min 260 (2*q*(q-1)+q*((t+1)%4+1))
  let bottom := top*125/260
  let pixels := title.pixels.mapIdx fun i p =>
    let y := i/320
    if (t > 0 && y ≤ top) || y ≥ 399-bottom then 255 else p
  -- The wipe uses the title’s black entry 255. Only the lower half of
  -- the DAC changes, one refresh after the scanline update.
  let colors := Vector.ofFn fun i : Fin 256 =>
    if i.val == 255 then Color.black
    else if i.val ≥ 128 then title.palette[i]
    else Color.blend (.gray 30) (4*min 32 (t-1)) title.palette[i]
  ⟨320,400,pixels,colors⟩

/-- While the display still scans 400 lines, the new linear page
    wraps at the 64 KiB VGA aperture. -/
private def switching (page : Page) (palette : Palette) : Frame :=
  let pixels : Pixels 320 400 := Vector.ofFn fun i =>
    Display.Aperture.read .linear page i.val
  ⟨320,400,pixels,palette⟩

private def entrance (title : Logo.Picture) (board : Platform) (settled : Page) : Scene 912 :=
  let inherited : Frame := ⟨320,400,title.pixels,title.palette.set 255 .black⟩
  let transfer := switching (checkerboard board.pixels 0) board.colors
  Scene.draw fun t =>
    if t.val < 462 then inherited
    else if t.val < 509 then wipe title (t.val-462)
    else if t.val == 509 then .black 320 400
    else if t.val < 513 then transfer
    else if h : t.val-509 < 177 then
      ⟨320,200,checkerboard board.pixels heights[t.val-509],board.colors⟩
    else ⟨320,200,settled,board.colors⟩

def initial (platform : Platform) : Display :=
  let board := checkerboard platform.pixels heights[176]
  let colors := platform.colors
  let palette := Vector.ofFn fun i : Fin 256 =>
    if i.val < 16 then colors[i] else
    colors[i.val%8].map fun c => Color.dac (c.val + (if i.val%16 ≥ 8 then 16 else 0))
  { vram := board, colors := palette }

def update (board : Page) (colors : Palette) (tick : Tick) (state : Display) : Display :=
  match schedule[tick] with
  | .finish => state
  | .draw shape layout =>
    let n := tick.val+1
    let floor := if n < 786 then colors else ruby
    let gain := if n < 790 then min 64 (764-n) else min 64 (2133-n)
    let palette := (List.finRange 16).foldl (fun p i =>
      p.set i.val (Color.blend .black (128-2*gain) floor[i.val])) state.colors
    let (edges,next) := raster shape layout floor palette
    merge state edges next board tick

/-- In the final fade the DAC changes after line 26. The glass has
    left the screen, so a spare bank can hold the earlier ruby shades.
    Only the displayed picture uses this bank. VRAM remains untouched. -/
private def fadeFrame (pixels : Page) (prior colors : Palette) : Frame := Id.run do
  let mut palette := colors
  for i in List.finRange 16 do
    palette := palette.set (16+i.val) prior[i.val]
  let mut image := pixels
  for h : i in [:27*320] do
    have : i < 27*320 := h.upper
    if pixels[i] != 0 then image := image.set i (pixels[i] ||| 16)
  return ⟨320,200,image,palette⟩

private def solids (start : Display) (colors : Palette) (timing : Timing) : Scene 2162 :=
  Scene.stateful start fun t state =>
    if h : t.val < drawTicks then
      let tick : Tick := ⟨t.val,h⟩
      let next := update start.vram colors tick state
      let visible := scan state.vram next.vram timing[tick]
      let frame := if t.val < 2133-64 then ⟨320,200,visible,next.colors⟩
                   else fadeFrame visible state.colors next.colors
      (frame,next)
    else if t.val < 2160 then (⟨320,200,state.vram,state.colors⟩,state)
    else (.black 320 200,state)

def scene (title : Logo.Picture) (board : Platform) (timing : Timing) : Scene 3074 :=
  let start := initial board
  (entrance title board start.vram).seq (solids start board.colors timing)

end Second.Glenz
