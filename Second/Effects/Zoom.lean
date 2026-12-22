import Second.Bytes
import Second.Scene

namespace Second.Zoom

private abbrev Texture := Pixels 256 256

-- The quarter turn can negate the most negative path word.
private abbrev Position := BoundedFixed .texture 16 (-(2^31)) (2^31)
private abbrev Delta := BoundedFixed .texture 16 (-(2^21)) (2^21)

private structure Pose where
  x : Position
  y : Position
  dx : Delta
  dy : Delta

private def quarterTurn (src : Texture) : Texture :=
  Vector.ofFn fun i =>
    let x := i.val % 256
    let y := i.val / 256
    Pixels.atXY src ⟨y, by omega⟩ ⟨255 - x, by omega⟩

private def pose (path : Bytes (2000 * 8)) (t : Fin 2000) : Pose :=
  let word (i : Fin 4) := (path.word (t.val*8 + i.val*2)).toUInt16.toInt16
  let pos i : Position := ((BoundedFixed.ofInt16 (f := 0) (word i)).up 16).widen (-(2^31)) (2^31)
  let delta i : Delta := ((BoundedFixed.ofInt16 (f := 10) (word i)).up 16).widen (-(2^21)) (2^21)
  ⟨pos 0, pos 1, delta 2, delta 3⟩

/-- Pack two Q16.16 coordinates. The two bytes wrap individually here.
    Adding the packed offset below deliberately carries into the next row. -/
private def wrap (v : BoundedFixed .texture 16 lo hi) : UInt16 :=
  ((v.down 0).whole % 256).toNat.toUInt16

private def address (x : BoundedFixed .texture 16 a b) (y : BoundedFixed .texture 16 c d) : UInt16 :=
  wrap x ||| (wrap y <<< 8)

private def rotate (normal turned : Texture) (p : Pose) : Pixels 160 100 :=
  let (tex, q) := if p.dx.abs > p.dy.abs then
    (turned, { x := p.y.neg, y := p.x, dx := p.dy.neg, dy := p.dx : Pose })
    else (normal, p)
  let cols := Vector.ofFn fun (i : Fin 160) =>
    let k : BoundedFixed .scalar 0 1 160 := .ofScaled (i.val + 1)
    address (q.dy.scale k) (q.dx.neg.scale k)
  let aspect := BoundedFixed.constant (u := .scalar) (f := 8) 307
  let rows := Vector.ofFn fun (i : Fin 100) =>
    let k : BoundedFixed .scalar 0 1 100 := .ofScaled (i.val + 1)
    let advance (v : Position) (d : Delta) := v.add (((d.scale aspect).down 16).scale k)
    address (advance q.x q.dx) (advance q.y q.dy)
  Vector.ofFn fun i =>
    let base := rows.get ⟨i.val / 160, by omega⟩
    let delta := cols.get ⟨i.val % 160, by omega⟩
    tex.get (base + delta).toFin

-- The change of display mode blanks the DAC. The first palette upload
-- follows the first rotation frame, so the fade uses the zero-based tick.
private def flash (t : Fin 2000) (c : Color) : Color :=
  let frame := t.val
  if frame == 0 then .black else
  let fade := min 63 ((frame - 1872) / 2)
  c.map fun v =>
    let value := (v.val * (63 - fade) + fade * 63) / 63 + (15 - frame) * 5
    Fin.ofNat 64 (min 63 value)

structure Portrait where
  page : Pixels 320 200
  palette : Palette
  lensPath : Bytes (4 * 715)
  private motion : Vector Pose 2000

/-- The first 715 pairs move the lens. The remaining 2,000 records
    contain four signed words per rotation frame. -/
def Portrait.ofTrack (page : Pixels 320 200) (palette : Palette) (track : Bytes (4*715 + 8*2000))
    (_bank : page.toArray.all (· < 64) = true := by native_decide) : Portrait :=
  ⟨page, palette, track.slice 0 (4*715), Vector.ofFn (pose (track.slice (4*715) (8*2000)))⟩

/-- Crop the same page used for refraction to the square, wrapping texture. -/
private def texture (page : Pixels 320 200) : Texture :=
  Vector.ofFn fun i =>
    let x := i.val % 256 + 32
    let row := i.val / 256 * 10 / 11 - 18
    let y : Fin 200 := if h : row < 200 then ⟨row, h⟩ else 0
    page.get ⟨y.val*320 + x, by omega⟩

/-- The rotating finale of LNSZOOM. The presenter doubles both axes. -/
def scene (p : Portrait) : Scene 2000 Unit :=
  let normal := texture p.page
  let turned := quarterTurn normal
  Scene.draw fun t =>
    ⟨160, 100, rotate normal turned (p.motion.get t), p.palette.map (flash t)⟩

end Second.Zoom
