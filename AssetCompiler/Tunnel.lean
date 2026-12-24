import AssetCompiler.Data
import AssetCompiler.Source
import AssetCompiler.Emit

namespace AssetCompiler.Tunnel
open Second Second.Tunnel

/-- Each ring passes through 71 depths, from 74 down to 4. The path
    supplies its center and the depth selects a circle from the point data. -/
def geometry (path : Bytes (2*(4097+2049))) (points : Bytes (138*64*4)) : Geometry :=
  let sine := (path.slice 0 (2*4096)).words.map (Fixed.ofWhole (u := .pixel))
  let cosine := (path.slice (2*4097) (2*2048)).words.map (Fixed.ofWhole (u := .pixel))
  let wave (n : Nat) := sine.get (Fin.ofNat 4096 n)
  let center (t : Nat) :=
    let dy := subWord (wave (2*t)) (cosine.get (Fin.ofNat 2048 t))
    (negWord (wave (3*t)), addWord dy (wave 0))
  let circles := Vector.ofFn fun i : Fin 71 =>
    let depth := 74 - i.val
    let radius : Fin 138 := ⟨16384 / (7*depth + 95), by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      omega⟩
    Vector.ofFn fun j : Fin 64 =>
      let offset := 4 * (64 * radius.val + j.val)
      (Fixed.ofWhole (points.word offset).toUInt16, Fixed.ofWhole (points.word (offset+2)).toUInt16)
  ⟨Vector.ofFn (fun i => center i.val), circles⟩

private def points (v : Vector Point n) : String :=
  let x := Emit.u16 (v.toArray.map (·.1.whole))
  let y := Emit.u16 (v.toArray.map (·.2.whole))
  s!"(points {x} {y})"

def emit : String :=
  let g := geometry Source.path Source.tunnel
  s!"def tunnel : Tunnel.Geometry := ⟨{points g.centers}, circles {points g.circles.flatten}⟩\n"

end AssetCompiler.Tunnel
