import Second.Scene

namespace Second.Logo

structure Picture where
  pixels : Pixels 320 400
  palette : Palette

def reveal (picture : Picture) (lead : Nat) : Scene ticks Unit :=
  let frame : Frame := ⟨320, 400, picture.pixels, picture.palette⟩
  Scene.draw fun t => frame.tint (Color.blend .white (128 - (t.val - lead)))

end Second.Logo
