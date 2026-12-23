import Second.Assets
import Second.Scene

namespace Second.Zoom

private abbrev Texture := Pixels 256 256

private def quarterTurn (src : Texture) : Texture :=
  Vector.ofFn fun i =>
    let x := i.val % 256
    let y := i.val / 256
    Pixels.atXY src ⟨y, by omega⟩ ⟨255 - x, by omega⟩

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

/-- Crop the same page used for refraction to the square, wrapping texture. -/
private def texture (page : Pixels 320 200) : Texture :=
  Vector.ofFn fun i =>
    let x := i.val % 256 + 32
    let row := i.val / 256 * 10 / 11 - 18
    let y : Fin 200 := if h : row < 200 then ⟨row, h⟩ else 0
    page.get ⟨y.val*320 + x, by omega⟩

/-- The rotating finale of LNSZOOM. The presenter doubles both axes. -/
def scene (p : Portrait) : Scene 2000 :=
  let normal := texture p.page
  let turned := quarterTurn normal
  Scene.draw fun t =>
    let page := rotate normal turned (p.motion.get t)
    let colors := p.palette.map (flash t)
    -- Horizontal doubling starts four retraces before line doubling.
    if t.val < 4 then
      let out : Pixels 320 200 := Vector.ofFn fun i =>
        if h : i.val < 320*100 then page[i.val/2] else 0
      ⟨320,200,out,colors⟩
    else ⟨160,100,page,colors⟩

end Second.Zoom
