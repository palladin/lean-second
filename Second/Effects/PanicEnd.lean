import Second.Effects.Logo
import Second.Display
import Second.Trig

namespace Second.PanicEnd

abbrev Memory := Pixels 640 400

/-- Only the first 512 components are sent to the DAC. -/
def colors (pic : Logo.Picture) : Palette := Vector.ofFn fun i =>
  if i.val < 170 then pic.palette[i]
  else if i.val == 170 then { pic.palette[i] with b := 0 }
  else .black

def slide (ticks : Nat) : Nat :=
  let v := ticks/4
  2*v*(v-1)+v*(ticks%4)

private def shake (t : Nat) : Int := Id.run do
  let mut phase := 0
  let mut speed := 8
  let mut offset := 0
  for _ in [:t+1] do
    speed := if speed ≥ 1024 then 1024 else speed*5/4
    offset := (Trig.oscillate (.ofSteps phase) 256).tdiv speed
    phase := phase+speed+100
  return offset

private def pan (pic : Logo.Picture) (dx : Int) : Pixels 320 400 :=
  if dx == 0 then pic.pixels else
  Vector.ofFn fun i =>
    let x := (i.val%320 : Nat) + dx
    if h : 0 ≤ x ∧ x < 320 then pic.pixels[320*(i.val/320)+x.toNat] else 0

/-- The box planes slide away before the troll enters, overshoots and
    settles. This still image belongs to the end of TECHNO. -/
def entrance (pic : Logo.Picture) (age : Fin 599) : Frame :=
  let t := age.val
  if t == 0 then .black 320 200
  else if t < 52 then .black 320 400
  else
    let shift : Int := if t < 105 then (min 320 (slide (t-51)) : Nat) - (320:Int)
      else if t < 155 then shake (t-105) else 0
    let intensity := if t < 105 then 0 else 45-3*(t-105)
    let pal := if intensity == 0 then colors pic else
      colors {pic with palette := pic.palette.map fun c => c.map fun v => Color.dac (v.val+intensity)}
    ⟨320,400,pan pic shift,pal⟩

-- The original occupies the right half of memory. The left contains
-- every fourth row, centered around the middle scanline.
private def prepare (picture : Logo.Picture) : Memory := Vector.ofFn fun i =>
  let x := i.val%640
  let y := i.val/640
  if h : x ≥ 320 then picture.pixels.atXY ⟨x-320,by omega⟩ ⟨y,by omega⟩
  else if hh : 150 ≤ y ∧ y < 250 then picture.pixels.atXY ⟨x,by omega⟩ ⟨4*(y-150),by omega⟩
  else 0

/-- VGA latches duplicate the second group of four pixels in each word.
    Forward copy order matters when the source and destination overlap. -/
private def transfer (mem : Memory) (src dst : Nat)
    (_ : src + 640 ≤ 640*400 := by omega) (_ : dst + 640 ≤ 640*400 := by omega) :
    Memory := Id.run do
  let mut out := mem
  for h : i in [:320] do
    have : i < 320 := h.upper
    let p := 8*(i/4) + i%4
    let color := out[src+p+4]
    out := out.set (dst+p) color (by omega)
    out := out.set (dst+p+4) color (by omega)
  return out

private def squeeze (mem : Memory) (height : Fin 33) : Memory := Id.run do
  let n := height.val
  let mut out := mem
  for h : i in [n/2:n+1] do
    have : i < n+1 := h.upper
    out := transfer out 0 (1280*(100-i))
    out := transfer out 0 (1280*(100+i))
  for h : y in [:n] do
    have : y < n := h.upper
    have : 400*y/n < 399 := (Nat.div_lt_iff_lt_mul (by omega : n > 0)).2 (by omega)
    out := transfer out (320+640*(400*y/n)) (1280*(100+y-n/2))
  if n == 3 then
    out := transfer (transfer out 0 (202*640)) 0 (198*640)
  return out

private def display (mem : Memory) (palette : Palette) : Frame :=
  let page : Pixels 320 200 := Vector.ofFn fun i =>
    mem[1280*(i.val/320)+i.val%320]
  ⟨320,200,page,palette⟩

/-- One DAC cycle of floor(32 + 31 cos(π a / 20)). The original's
    truncated value of π puts the second zero crossing just below 32. -/
private def pulse : Vector (Fin 64) 40 := #v[
  63,62,61,59,57,53,50,46,41,36,32,27,22,17,13,10,6,4,2,1,
  1,1,2,4,6,10,13,17,22,27,31,36,41,46,50,53,57,59,61,62]

private def point (colors : Palette) (age : Fin 60) : Frame :=
  let light := pulse[age.val % 40]
  let page : Pixels 320 200 := .replicate _ 0
  ⟨320,200,page.set 32160 1,colors.set 1 (.gray light)⟩

private def fade (pal : Palette) (amount : Fin 64) :=
  (pal.map (Color.blend .white (amount.val*2))).set 0 .black

/-- Only the scanned rows have the shifted start address and brightened
    colors. Select the old palette with bit seven for the retained rows. -/
private def switching (pic : Logo.BankedPicture) (mem : Memory) (pal : Palette) : Frame :=
  let bright := (fade pal 3).set 0 .white
  let colors := bright.extract 0 128 ++ pal.extract 0 128
  let pixels := Display.lastTallScan
    (fun i : Fin (320*183) => mem[640*(100+i.val/320)+i.val%320])
    (fun i => pic.pixels[i] ||| 128)
  ⟨320,400,pixels,colors⟩

private def collapse (pic : Logo.BankedPicture) (pal : Palette) : Scene 60 :=
  Scene.stateful (prepare pic.toPicture) fun t mem => Id.run do
    if t.val == 0 then return (switching pic mem pal,mem)
    if t.val < 3 then return (display mem (fade pal 20),mem)
    let heights : Vector (Fin 33) 11 := #v[32,26,21,17,14,11,9,7,5,4,3]
    let mut ram := mem
    if h : t.val < 14 then
      let n := heights[t.val-3]
      ram := squeeze ram n
      return (display ram (fade pal ⟨63-n.val,by omega⟩),ram)
    else
      let x := 20 + 3*(t.val-14)
      for hi : i in [:4] do
        have : i < 4 := hi.upper
        ram := ram.set (128000+x+i) 0 (by omega)
        ram := ram.set (128320-x-i) 0 (by omega)
      return (display ram (fade pal 60),ram)

def scene (pic : Logo.BankedPicture) : Scene 440 :=
  let pal := colors pic.toPicture
  let dot := point (fade pal 60)
  collapse pic pal
    |>.seq (.hold 1 (dot 0))
    |>.seq (.draw dot)
    |>.seq (.hold 317 (dot 59))
    |>.seq (.hold 2 ⟨320,200,.replicate _ 0,Display.mode13⟩)

end Second.PanicEnd
