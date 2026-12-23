import Second.Video

namespace Second.Display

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
