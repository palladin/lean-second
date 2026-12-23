import Second.Fixed
import Second.Bytes

namespace Second

/-- Each component is a six-bit VGA DAC value. -/
structure Color where
  r : Fin 64
  g : Fin 64
  b : Fin 64
  deriving BEq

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

/-- Row stride is part of the type, even for equal-sized allocations. -/
structure Pixels (width height : Nat) where
  data : Vector UInt8 (width * height)
  deriving BEq

/-- A scanline edge interpolates position and colour independently. -/
structure Edge where
  target : Nat
  x : Pixel
  dx : Pixel
  color : Shade
  dc : Shade

def Edge.advance (e : Edge)
    (hx : e.x.SumFits e.dx := by decide +kernel)
    (hc : e.color.SumFits e.dc := by decide +kernel) : Edge :=
  { e with x := e.x.addExact e.dx hx, color := e.color.addExact e.dc hc }

namespace Pixels

@[inline] def fill (ink : UInt8) : Pixels w h := ⟨.replicate _ ink⟩
@[inline] def ofFn (f : Fin (w*h) → UInt8) : Pixels w h := ⟨Vector.ofFn f⟩
@[inline] def toArray (p : Pixels w h) := p.data.toArray
@[inline] def get (p : Pixels w h) (i : Fin (w*h)) := p.data.get i
@[inline] def set (p : Pixels w h) (i : Nat) (v : UInt8) (fits : i < w*h := by get_elem_tactic) :
    Pixels w h := ⟨p.data.set i v fits⟩
@[inline] def map (p : Pixels w h) (f : UInt8 → UInt8) : Pixels w h := ⟨p.data.map f⟩
@[inline] def mapIdx (p : Pixels w h) (f : Nat → UInt8 → UInt8) : Pixels w h :=
  ⟨p.data.mapIdx f⟩

instance : GetElem (Pixels w h) Nat UInt8 (fun _ i => i < w*h) where
  getElem p i fits := p.data[i]'fits

/-- Only an explicit change of stride reinterprets the same storage. -/
def reshape (p : Pixels w h) (width height : Nat) (same : w*h = width*height := by decide) :
    Pixels width height := ⟨same ▸ p.data⟩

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

def Frame.rgb (frame : Frame) : Bytes (frame.width * frame.height * 3) :=
  let table := frame.palette.map Color.bytes
  let size := frame.width * frame.height
  let rec loop (i : Nat) (fits : i ≤ size) (buf : Bytes (i*3)) : Bytes (size*3) :=
    if more : i < size then
      let (r,g,b) := table.get (frame.pixels.get ⟨i,more⟩).toFin
      loop (i+1) more ⟨((buf.data.push r).push g).push b, by
        simp only [ByteArray.size_push,buf.size_eq]; omega⟩
    else by
      have eq : i = size := by omega
      exact eq ▸ buf
  termination_by frame.width * frame.height - i
  loop 0 (Nat.zero_le _) ⟨ByteArray.emptyWithCapacity (size*3),rfl⟩

def Color.dac (n : Nat) : Fin 64 := ⟨min n 63, by omega⟩

def Frame.black (w h : Nat) : Frame := ⟨w,h,.fill 0,.replicate _ .black⟩

end Second
