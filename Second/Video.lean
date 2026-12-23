import Second.Fixed

namespace Second

/-- Each component is a six-bit VGA DAC value. -/
structure Color where
  r : Fin 64
  g : Fin 64
  b : Fin 64
  deriving BEq, Inhabited

namespace Color

def gray (v : Fin 64) : Color := ⟨v, v, v⟩
def black := gray 0
def white := gray 63

def map (f : Fin 64 → Fin 64) (c : Color) : Color := ⟨f c.r, f c.g, f c.b⟩

/-- Keep the weights as singleton intervals. Their sum is exactly one,
    so the result still fits the DAC after quantization. -/
def blend (dst : Color) (weight : Nat) (src : Color) : Color :=
  let w : Int := 2 * (min 128 weight : Nat)
  let channel (v : Fin 64) := BoundedFixed.ofFin (u := .shade) (f := 0) v
  let gain (n : Int) := BoundedFixed.constant (u := .scalar) (f := 8) n
  let mix (a b : Fin 64) :=
    let left := (channel a).scale (gain (256-w))
    let right := (channel b).scale (gain w)
    let shade := (left.add right).down 0
    shade.toFin 64 (by unfold BoundedFixed.productLo; omega)
      (by unfold BoundedFixed.productHi; omega)
  ⟨mix src.r dst.r, mix src.g dst.g, mix src.b dst.b⟩

private def expand (v : Fin 64) : UInt8 := ((v.val * 255 + 31) / 63).toUInt8

def bytes (c : Color) : UInt8 × UInt8 × UInt8 := (expand c.r, expand c.g, expand c.b)

end Color

abbrev Palette := Vector Color 256
abbrev Pixels (width height : Nat) := Vector UInt8 (width * height)

/-- A scanline edge interpolates position and colour independently. -/
structure Edge where
  target : Nat
  x : Pixel
  dx : Pixel
  color : Shade
  dc : Shade
  deriving Inhabited

def Edge.advance (e : Edge)
    (hx : e.x.SumFits e.dx := by decide +kernel)
    (hc : e.color.SumFits e.dc := by decide +kernel) : Edge :=
  { e with x := e.x.addExact e.dx hx, color := e.color.addExact e.dc hc }

namespace Pixels

@[inline] def index (x : Fin w) (y : Fin h) : Fin (w*h) :=
  ⟨y.val * w + x.val, by
    have := Nat.mul_le_mul_right w y.isLt
    rw [Nat.succ_mul, Nat.mul_comm h w] at this
    omega⟩

@[inline] def atXY (p : Pixels w h) (x : Fin w) (y : Fin h) : UInt8 :=
  p.get (index x y)

/-- A signed coordinate outside the viewport is clipped before indexing. -/
@[inline] def plot (p : Pixels w h) (x y : Int) (c : UInt8) : Pixels w h :=
  if fits : 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h then
    let i := index (⟨x.toNat,by omega⟩ : Fin w) (⟨y.toNat,by omega⟩ : Fin h)
    p.set i.val c i.isLt
  else p

end Pixels

/-- Carry each raster's native dimensions through to the presenter. -/
structure Frame where
  width : Nat
  height : Nat
  pixels : Pixels width height
  palette : Palette

def Frame.tint (frame : Frame) (f : Color → Color) : Frame :=
  { frame with palette := frame.palette.map f }

def Frame.rgb (frame : Frame) : ByteArray := Id.run do
  let table := frame.palette.map Color.bytes
  let mut rgb := ByteArray.emptyWithCapacity (3 * frame.pixels.size)
  for pixel in frame.pixels.toArray do
    let (r, g, b) := table.get pixel.toFin
    rgb := ((rgb.push r).push g).push b
  return rgb

def Color.dac (n : Nat) : Fin 64 := ⟨min n 63, by omega⟩

def Frame.black (w h : Nat) : Frame := ⟨w,h,.replicate _ 0,.replicate _ .black⟩

end Second
