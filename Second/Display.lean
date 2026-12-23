import Second.Video

namespace Second.Display

/-- A mode change can interrupt a refresh. Staging keeps the unscanned
    rows of the previous picture until the new mode starts. Only the
    prefix before the interruption may read from the incoming page. -/
def splitScan (rows : Fin (h+1)) (incoming : Fin (320*rows.val) → UInt8)
    (previous : Fin (320*h) → UInt8) : Pixels 320 h :=
  Vector.ofFn fun i =>
    if h : i.val < 320*rows.val then incoming ⟨i.val,h⟩ else previous i

/-- In both the landing and the CRT collapse, the 400-line scan stops
    just before line 183. The following refresh has 200 lines. -/
def lastTallScan := splitScan (h := 400) 183

/-- In a linear mode the scan address wraps at one 64 KiB segment.
    Interleaving four planes makes four times as many bytes visible. -/
inductive Aperture where
  | linear | planar

def Aperture.size : Aperture → Nat
  | .linear => 65536
  | .planar => 4 * 65536

/-- The unused tail of an aperture scans as zero. The address counter
    wraps at the hardware boundary even for a shorter image. -/
@[inline] def Aperture.read (mode : Aperture) (image : Vector UInt8 n) (address : Nat)
    (_fits : n ≤ mode.size := by decide) : UInt8 :=
  let index := address % mode.size
  if h : index < n then image[index] else 0

/-- The 256-color mode starts with the 16 text colors, 16 grays,
    nine 24-hue ramps, then eight black entries. Effects often update
    only part of the DAC and read back the rest for a fade. -/
def mode13 : Palette :=
  let text : Vector Color 16 := #v[
    ⟨0,0,0⟩, ⟨0,0,42⟩, ⟨0,42,0⟩, ⟨0,42,42⟩, ⟨42,0,0⟩, ⟨42,0,42⟩, ⟨42,21,0⟩, ⟨42,42,42⟩,
    ⟨21,21,21⟩, ⟨21,21,63⟩, ⟨21,63,21⟩, ⟨21,63,63⟩, ⟨63,21,21⟩, ⟨63,21,63⟩, ⟨63,63,21⟩, ⟨63,63,63⟩]
  let gray : Vector (Fin 64) 16 := #v[0,5,8,11,14,17,20,24,28,32,36,40,45,50,56,63]
  let ramps : Vector (Vector (Fin 64) 5) 9 := #v[
    #v[0,16,31,47,63], #v[31,39,47,55,63], #v[45,49,54,58,63],
    #v[0,7,14,21,28], #v[14,17,21,24,28], #v[20,22,24,26,28],
    #v[0,4,8,12,16], #v[8,10,12,14,16], #v[11,12,13,15,16]]
  let hues := Vector.ofFn fun i : Fin 216 =>
    let ramp := ramps[i.val/24]
    let up := ramp[i.val%4]
    let down := ramp[4-i.val%4]
    let lo := ramp[0]
    let hi := ramp[4]
    match i.val/4%6 with
    | 0 => Color.mk up lo hi
    | 1 => ⟨hi,lo,down⟩
    | 2 => ⟨hi,up,lo⟩
    | 3 => ⟨down,hi,lo⟩
    | 4 => ⟨lo,hi,up⟩
    | _ => ⟨lo,down,hi⟩
  text ++ gray.map Color.gray ++ hues ++ Vector.replicate 8 Color.black

/-- The two horizontal phases of a four-plane display. -/
inductive Pan where
  | aligned | shifted
  deriving BEq

def Pan.alternating (tick : Nat) : Pan := if tick % 2 == 0 then .aligned else .shifted

def Pan.offset : Pan → Fin 3
  | .aligned => 0
  | .shifted => 2

inductive Phase where
  | drawing | ready | displayed

/-- A page keeps its address or pose through rasterization and scanout. -/
structure Page (phase : Phase) (key : α) where
  private mk ::
  private pixels : Pixels 320 200

namespace Page

def begin (key : α) (back : Pixels 320 200) : Page .drawing key := ⟨back⟩

def rasterize (p : Page .drawing key) (paint : Pixels 320 200 → Pixels 320 200) :
    Page .ready key := ⟨paint p.pixels⟩

def present (p : Page .ready key) : Page .displayed key := ⟨p.pixels⟩

def scan (p : Page .displayed key) : Pixels 320 200 := p.pixels

def frame (p : Page .displayed key) (colors : Palette) : Frame :=
  ⟨320, 200, p.scan, colors⟩

end Page

/-- Writing a back page and selecting a display address are independent.
    A finished page can only be committed to the slot it came from. -/
structure Bank (size : Nat) where
  private mk ::
  private pages : Vector (Pixels 320 200) size

namespace Bank

def clear : Bank n := ⟨.replicate _ (.replicate _ 0)⟩

def begin (bank : Bank n) (slot : Fin n) : Page .drawing slot :=
  Page.begin slot bank.pages[slot]

def commit (bank : Bank n) {slot : Fin n} (p : Page .ready slot) : Bank n :=
  ⟨bank.pages.set slot.val p.pixels⟩

def latch (bank : Bank n) (slot : Fin n) : Page .displayed slot :=
  ⟨bank.pages[slot]⟩

end Bank
end Second.Display
