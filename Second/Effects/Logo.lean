import Second.Scene
import Second.Display

namespace Second.Logo

structure Picture where
  pixels : Pixels 320 400
  palette : Palette

/-- The high bit is available to select a second DAC bank on the same scan. -/
structure BankedPicture extends Picture where
  low : pixels.toArray.all (· < 128) = true

/-- Nearest-neighbor sampling along a single destination axis. -/
@[inline] def rescale (size : Nat) (i : Fin length) (pos : 0 < size := by decide) : Fin size :=
  ⟨size * i.val / length, by
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt i.isLt)).2
    exact Nat.mul_lt_mul_of_pos_left i.isLt pos⟩

def reveal (picture : Picture) (lead : Nat) : Scene ticks :=
  let frame : Frame := ⟨320, 400, picture.pixels, picture.palette⟩
  Scene.draw fun t => frame.tint (Color.blend .white (128 - (t.val - lead)))

/-- The explosion hands the title a bright page. Glenz takes over once
    the title reaches its own palette. -/
def title (picture : Picture) : Scene 175 :=
  let revealTitle : Scene 175 := reveal picture 42
  let switching : Pixels 320 200 := Display.splitScan 112 (fun _ => 15) (fun _ => 0)
  let bright := (Vector.replicate 256 (Color.gray 62)).set 15 Color.white
  revealTitle.map fun t frame =>
    if t.val < 33 then ⟨320,200,.replicate _ 0,bright⟩
    else if t.val == 33 then ⟨320,200,switching,bright⟩
    else frame

end Second.Logo
