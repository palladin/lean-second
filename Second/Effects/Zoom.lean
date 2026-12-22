import Second.Asset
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

private def portrait (source : Bytes 64000) : Texture :=
  Vector.ofFn fun i =>
    let x := i.val % 256 + 32
    let row := i.val / 256 * 10 / 11 - 18
    let y : Fin 200 := if h : row < 200 then ⟨row, h⟩ else 0
    source.get ⟨y.val*320 + x, by omega⟩

private def quarterTurn (src : Texture) : Texture :=
  Vector.ofFn fun i =>
    let x := i.val % 256
    let y := i.val / 256
    Pixels.atXY src ⟨y, by omega⟩ ⟨255 - x, by omega⟩

private def pose (path : Bytes 16000) (t : Fin 2000) : Pose :=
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

private def flash (t : Fin 2000) (c : Color) : Color :=
  let frame := t.val + 1
  let fade := min 63 ((frame - 1872) / 2)
  c.map fun v =>
    let value := (v.val * (63 - fade) + fade * 63) / 63 + (15 - frame) * 5
    Fin.ofNat 64 (min 63 value)

structure Portrait where
  private texture : Texture
  private palette : Palette
  private motion : Vector Pose 2000

def decode (image : Bytes (16 + 768 + 320*200)) (track : Bytes (4 + 2*1430 + 8*2000)) :
    Decode Portrait := do
  unless image.word 0 == 0x6855 && image.word 4 == 320 && image.word 6 == 200 do
    throw "invalid portrait"
  unless track.word 2 == 1430 do throw "invalid lens track"
  let palette ← (image.slice 16 768).palette
  let texture := portrait (image.slice 784 64000)
  let path := track.slice (4 + 2*1430) (8*2000)
  return ⟨texture, palette, Vector.ofFn (pose path)⟩

/-- The rotating finale of LNSZOOM. The presenter doubles both axes. -/
def scene (p : Portrait) : Scene 2000 Unit :=
  let turned := quarterTurn p.texture
  Scene.draw fun t =>
    ⟨160, 100, rotate p.texture turned (p.motion.get t), p.palette.map (flash t)⟩

end Second.Zoom
