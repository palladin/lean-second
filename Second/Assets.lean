import Second.Video

/- Data shared by the asset compiler and the renderer. These are the
   dimensions and units of the effects after decoding the source files. -/
namespace Second

structure Platform where
  pixels : Pixels 320 200
  colors : Palette
  low : pixels.toArray.all (· < 16) = true

namespace Alku
abbrev Landscape := Pixels 640 150
abbrev Ink := Array (Fin (320*400 - 16) × UInt8)
structure Art where
  sky : Landscape
  colors : Palette
  ink : Vector Ink 7
end Alku

namespace Pam
structure Stroke where
  start : Nat
  count : Nat
  color : UInt8
  fits : start + count ≤ 320*200

abbrev Packets := Vector (Array Stroke) 42

structure Art where
  packets : Packets
  colors : Palette
end Pam

namespace Credits
structure Card where
  picture : Pixels 160 100
  caption : Pixels 320 100
  colors : Palette

end Credits

namespace Scroll
/-- The window slides one column each time all three projection maps
    have been displayed. Water starts one column into each scanline. -/
structure Layout where
  private mk ::
  start : Nat
  draws : Nat
  tail : Nat
  height : Nat
  width : Nat
  window : Nat
  margin : Nat
  last : Nat
  water : Bool

def hills : Layout := ⟨136,1864,24,31,640,237,104,640,false⟩
def lake : Layout := ⟨675,1396,3,34,400,158,159,390,true⟩

def Layout.ticks (l : Layout) := l.start + l.draws + l.tail
def Layout.travel (l : Layout) := (l.draws - 1) / 3
def Layout.stores (l : Layout) := if l.water then 8537 else 5210

structure Tap (l : Layout) where
  row : Fin l.height
  column : Fin (l.window+1)
  screen : Fin (320*200)

abbrev Strip (l : Layout) := Pixels (l.window + 1 + l.travel) l.height

structure Art (l : Layout) where
  back : Pixels 320 200
  colors : Palette
  strip : Strip l
  passes : Vector (Array (Tap l)) 3
  fits : ∀ i : Fin 3, passes[i].size ≤ l.stores
end Scroll

namespace Lens
structure Refraction where
  read : UInt16
  write : UInt16
  bank : UInt8

abbrev stores := 13986

/-- The first pass of each row consists of aligned word writes. The
    three remaining passes are byte writes. All address pairs are in
    drawing order, alternating from the top and bottom of the lens. -/
structure Row where
  y : Fin 116
  start : Nat
  core : Nat
  count : Nat
  fits : core ≤ count ∧ start + count ≤ stores

structure Plan where
  samples : Vector Refraction stores
  rows : Vector Row 116
end Lens

namespace Zoom
-- The quarter turn can negate the most negative path word.
abbrev Position := BoundedFixed .texture 16 (-(2^31)) (2^31)
abbrev Delta := BoundedFixed .texture 16 (-(2^21)) (2^21)

structure Pose where
  x : Position
  y : Position
  dx : Delta
  dy : Delta

def Pose.ofWords (x y dx dy : Int16) : Pose :=
  let pos (v : Int16) : Position := ((BoundedFixed.ofInt16 (f := 0) v).up 16).widen (-(2^31)) (2^31)
  let delta (v : Int16) : Delta := ((BoundedFixed.ofInt16 (f := 10) v).up 16).widen (-(2^21)) (2^21)
  ⟨pos x, pos y, delta dx, delta dy⟩

structure Portrait where
  page : Pixels 320 200
  palette : Palette
  tinted : Palette
  lensPath : Vector (Int16 × Int16) 715
  motion : Vector Pose 2000
end Zoom

namespace Tunnel
abbrev Coordinate := Fixed .pixel 0 UInt16

/-- The tunnel computes signed displacements in 16-bit registers before
    clipping. A negative displacement can wrap back onto the screen. -/
@[inline] def addWord (x y : Coordinate) : Coordinate := .ofWhole (x.whole + y.whole)
@[inline] def subWord (x y : Coordinate) : Coordinate := .ofWhole (x.whole - y.whole)
@[inline] def negWord (x : Coordinate) : Coordinate := .ofWhole (-x.whole)

theorem addWord_toNat (x y : Coordinate) :
    (addWord x y).whole.toNat = (x.whole.toNat + y.whole.toNat) % 65536 :=
  UInt16.toNat_add x.whole y.whole

theorem subWord_toNat (x y : Coordinate) :
    (subWord x y).whole.toNat = (65536 - y.whole.toNat + x.whole.toNat) % 65536 :=
  UInt16.toNat_sub x.whole y.whole

theorem negWord_toNat (x : Coordinate) :
    (negWord x).whole.toNat = (65536 - x.whole.toNat) % 65536 :=
  UInt16.toNat_neg x.whole

abbrev Point := Coordinate × Coordinate
abbrev Circle := Vector Point 64
structure Geometry where
  centers : Vector Point 1061
  circles : Vector Circle 71
end Tunnel

namespace Plasma
abbrev Wave := Vector (Fin 2048) 8192

structure Tables where
  narrow : Wave
  broad : Wave
  phase : Vector (Fin 128) 16384
  ramp : Vector (Fin 64) 129

end Plasma

namespace Techno
abbrev Map := Pixels 640 400
structure Maps where
  base : Map
  overlay : Map
end Techno

end Second
