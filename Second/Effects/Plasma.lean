import Second.Effects.Cube
import Second.Scene

namespace Second.Plasma

abbrev Wave := Vector (Fin 2048) 8192

def wave (src : Bytes 16384)
    (valid : ∀ i : Fin 8192, src.word (2*i.val) < 2048 := by native_decide) : Wave :=
  Vector.ofFn fun i => ⟨src.word (2*i.val), valid i⟩

def levels (src : Bytes n) (limit : Nat)
    (valid : ∀ i : Fin n, (src.get i).toNat < limit := by native_decide) : Vector (Fin limit) n :=
  Vector.ofFn fun i => ⟨(src.get i).toNat, valid i⟩

structure Tables where
  narrow : Wave
  broad : Wave
  phase : Vector (Fin 128) 16384
  ramp : Vector (Fin 64) 129

/-- Each layer advances four independent oscillators on a 12-bit clock. -/
private abbrev Phase := Vector (Fin 4096) 4

private def layers (stage age : Nat) : Phase × Phase :=
  let seeds : Phase × Phase := match stage with
    | 1 => (#v[1000,2000,4000,4000], #v[1500,2300,3900,1670])
    | 2 => (#v[3500,1000,3000,1000], #v[3500,3300,2900,2670])
    | _ => (#v[1000,2000,3000,4000], #v[3500,2300,3900,3670])
  let t := Fin.ofNat 4096 age
  (seeds.1.zipWith (· + ·) #v[0-t, 0-2*t, 2*t, 3*t],
   seeds.2.zipWith (· + ·) #v[0-3*t, 0-2*t, t, 2*t])

@[inline] private def colorIndex (tables : Tables) (p : Phase) (y : Fin 280) (x : Fin 84) : UInt8 :=
  let u := tables.broad.get ⟨p[1].val + y.val + 320 - 4*x.val, by omega⟩
  let v := tables.narrow.get ⟨p[3].val + y.val + 16*x.val, by omega⟩
  let a := tables.phase.get ⟨p[0].val + 8*x.val + u.val, by omega⟩
  let b := tables.phase.get ⟨p[2].val + 2*y.val + 320 - 4*x.val + v.val, by omega⟩
  UInt8.ofNatLT (a.val+b.val) (by unfold UInt8.size; omega)

/-- The VGA planes repeat every four pixels. A two-pixel pan exposes
    the first pair from the next group at the right of each repeat. -/
private def field (tables : Tables) (top pan : Nat) (pair : Phase × Phase) : Pixels 320 400 := Id.run do
  let mut pixels := Vector.replicate (320*400) (0 : UInt8)
  for hy : y in [:min 280 (400-top)] do
    have : y < min 280 (400-top) := hy.upper
    let row : Fin 280 := ⟨y, by omega⟩
    let (a,b) := if y%2 == 0 then pair else pair.swap
    let mut previous : UInt8 × UInt8 := (0,0)
    for hx : x in [:80] do
      have : x < 80 := hx.upper
      let pairAt (col : Fin 84) := (colorIndex tables a row col, colorIndex tables b row col)
      let front := if pan == 0 then pairAt ⟨x,by omega⟩
                   else if x == 0 then pairAt 0 else previous
      let back := if pan == 0 then front else pairAt ⟨x+1,by omega⟩
      let i := 320*(top+y) + 4*x
      pixels := pixels.set i front.1 (by omega)
      pixels := pixels.set (i+1) front.2 (by omega)
      pixels := pixels.set (i+2) back.1 (by omega)
      pixels := pixels.set (i+3) back.2 (by omega)
      previous := back
  -- When the display split wraps around the backing store the beam
  -- reads the first few groups again through a 384-pixel stride.
  for hy : row in [384:min 400 top] do
    have : row < min 400 top := hy.upper
    for hx : col in [:320] do
      have : col < 320 := hx.upper
      let pos := (384*(282+row)+col+pan)%256000
      let x := pos%384/4
      let y := pos/384
      if h : x < 84 ∧ y < 280 then
        let p := if (pos+y)%2 == 0 then pair.1 else pair.2
        pixels := pixels.set (320*row+col) (colorIndex tables p ⟨y,h.2⟩ ⟨x,h.1⟩) (by omega)
  return pixels

private def colors (tables : Tables) (stage : Fin 3) : Palette := Vector.ofFn fun i =>
  let x := tables.ramp.get ⟨i.val%64, by omega⟩
  let y := tables.ramp.get ⟨63-i.val%64, by omega⟩
  match stage.val, i.val/64 with
  | 0, 0 | 1, 0 => ⟨x,0,0⟩
  | 0, 1 => ⟨y,0,0⟩
  | 0, 2 => ⟨0,0,x⟩
  | 0, _ => ⟨x,0,y⟩
  | 1, 1 => ⟨y,0,x⟩
  | 1, 2 => ⟨0,x,y⟩
  | 1, _ => ⟨x,tables.ramp[63],x⟩
  | _, 1 => .gray ⟨x.val/2, by omega⟩
  | _, 2 => .gray ⟨y.val/2, by omega⟩
  | _, _ => .black

/-- At each palette switch only the high byte is cleared. The retained
    low byte carries the rounding phase from the preceding fade. -/
private def fades (tables : Tables) : Vector Palette 192 :=
  let a := colors tables 0
  let b := colors tables 1
  let c := colors tables 2
  Vector.ofFn fun frame => Vector.ofFn fun i =>
    let mix (get : Color → Fin 64) : Fin 64 :=
      let x : Int := 2*((get a[i]).val - (63:Int))
      let y : Int := 8*(get b[i]).val
      let z : Int := 8*(get c[i]).val
      let start := (127*x)%256
      let next := (start+31*y)%256
      let f := frame.val
      let v := if f < 128 then x*f
               else if f < 160 then start+y*(f-128 : Nat)
               else next+z*(f-160 : Nat)
      ⟨(v/256%64).toNat, by omega⟩
    ⟨mix Color.r,mix Color.g,mix Color.b⟩

/-- The split falls for 64 refreshes. The old oscillators continue to
    run during the fall. New seeds take effect once the split is hidden. -/
private def drop (t : Nat) : Nat × Nat :=
  if t < 1049 then (0,t-74)
  else if t < 2084 then (1,t-1049)
  else if t < 2600 then (2,t-2084)
  else (3,t-2600)

private def oscillators (t : Nat) : Phase × Phase :=
  if t < 1114 then layers 0 (t-11)
  else if t < 2149 then layers 1 (t-1114)
  else layers 2 (t-2149)

private def fields (tables : Tables) : Scene 2714 Unit :=
  let ramps := fades tables
  let white : Frame := ⟨320,200,.replicate _ 0,.replicate _ .white⟩
  Scene.draw fun tick =>
    let t := tick.val
    if t < 76 then white
    else if t ≥ 2665 then .black 320 400
    else
      let (stage, age) := drop t
      let normal := 61+t%2
      let top := if stage == 0 then (if age < 127 then 61 else normal)
        else if age == 0 || age ≥ 96 then normal
        else if age < 64 then 61 + (age+1)^2/4*43/128
        else if age == 64 then 401 else 61
      let k := if stage == 0 then min 127 age
               else 127+32*(stage-1)+min 32 (age-64)
      let pixels := field tables top (2*(t%2)) (oscillators t)
      ⟨320,400,pixels,ramps[min 191 k]'(by omega)⟩

def scene (tables : Tables) (coefficients : Bytes 2048) : Scene 4718 (Unit × Cube.State) :=
  (fields tables).seq (Cube.scene coefficients)

end Second.Plasma
