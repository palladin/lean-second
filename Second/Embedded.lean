import Second.Bytes
import Second.Assets

namespace Second.Embedded

/-- The low byte of each scalar, offset by the ASCII space, stores one byte. -/
def unpack (s : String) : ByteArray :=
  s.foldl (fun b c => b.push (c.toNat - 32).toUInt8) (ByteArray.emptyWithCapacity s.length)

def bytes (n : Nat) (s : String) (size : (unpack s).size = n := by native_decide) : Bytes n :=
  ⟨unpack s, size⟩

def pixels (b : Bytes (w * h)) : Pixels w h :=
  ⟨b.data.data, b.size_eq⟩

/-- A generated column stores one unsigned field per Unicode scalar.
    The compiler reserves the supplementary planes for this purpose.
    Validate both the number of records and the range once in Lean. -/
private def values (s : String) : Array Nat :=
  s.foldl (fun a c => a.push (c.val - 0x10000).toNat) (Array.emptyWithCapacity s.length)

def column (n limit : Nat) (s : String)
    (ok : (values s).size = n ∧ (values s).all (· < limit) = true := by native_decide) :
    Vector (Fin limit) n :=
  let v := values s
  Vector.ofFn fun i =>
    have fits : i.val < v.size := ok.1.symm ▸ i.isLt
    ⟨v[i.val], of_decide_eq_true (Array.all_eq_true.mp ok.2 i.val fits)⟩

/-- A column of signed Q0 or fixed-point numerators fits in 20 bits.
    Each generated literal has a compile-time length and range check. -/
def integers (n : Nat) (v : Vector (Fin 1048576) n) : Vector Int n :=
  v.map fun x => (x.val : Int) - 524288

def unsigned16 (xs : Vector (Fin 65536) n) : Vector UInt16 n :=
  xs.map fun i => i.val.toUInt16

def signed16 (xs : Vector (Fin 65536) n) : Vector Int16 n :=
  xs.map fun i => i.val.toUInt16.toInt16

def colors (red green blue : Vector (Fin 64) 256) : Palette :=
  Vector.ofFn fun i => ⟨red[i], green[i], blue[i]⟩

def row (xs : Vector α n) (first stop : Nat)
    (_ : first ≤ stop ∧ stop ≤ n := by decide) : Array α :=
  xs.toArray.extract first stop

def strokes (starts stops : Vector (Fin 64001) n) (inks : Bytes n)
    (ordered : ∀ i, (starts.get i).val < (stops.get i).val := by native_decide) :
    Vector Pam.Stroke n :=
  Vector.ofFn fun i =>
    ⟨starts[i].val, stops[i].val - starts[i].val, inks.get i,
      by have := ordered i; omega⟩

def taps (l : Scroll.Layout) (ys : Vector (Fin l.height) n) (xs : Vector (Fin (l.window+1)) n)
    (screen : Vector (Fin 64000) n) : Vector (Scroll.Tap l) n :=
  Vector.ofFn fun i => ⟨ys[i],xs[i],screen[i]⟩

def refractions (src dst : Vector UInt16 n) (banks : Bytes n) : Vector Lens.Refraction n :=
  Vector.ofFn fun i => ⟨src[i],dst[i],banks.get i⟩

def poses (x y dx dy : Vector Int16 2000) : Vector Zoom.Pose 2000 :=
  Vector.ofFn fun i => Zoom.Pose.ofWords x[i] y[i] dx[i] dy[i]

def points (xs ys : Vector UInt16 n) : Vector Tunnel.Point n :=
  Vector.ofFn fun i => ⟨.ofWhole xs[i], .ofWhole ys[i]⟩

def circles (v : Vector Tunnel.Point (71*64)) : Vector Tunnel.Circle 71 :=
  Vector.ofFn fun i => Vector.ofFn fun j => v[64*i.val+j.val]

end Second.Embedded
