import Second.Effects.Cube
import Second.Plasma.Schedule

namespace Second.Plasma

/-- Each layer advances four independent oscillators on a 12-bit clock. -/
private abbrev Phase := Vector (Fin 4096) 4

private inductive Stage where
  | fire | spectrum | silver

private def layers (stage : Stage) (age : Nat) : Phase × Phase :=
  let seeds : Phase × Phase := match stage with
    | .spectrum => (#v[1000,2000,4000,4000], #v[1500,2300,3900,1670])
    | .silver => (#v[3500,1000,3000,1000], #v[3500,3300,2900,2670])
    | .fire => (#v[1000,2000,3000,4000], #v[3500,2300,3900,3670])
  let t := Fin.ofNat 4096 age
  (seeds.1.zipWith (· + ·) #v[0-t, 0-2*t, 2*t, 3*t],
   seeds.2.zipWith (· + ·) #v[0-3*t, 0-2*t, t, 2*t])

@[inline] private def colorIndex (tables : Tables) (p : Phase) (y : Fin 280) (x : Fin 81) : UInt8 :=
  let u := tables.broad.get ⟨p[1].val + y.val + 320 - 4*x.val, by omega⟩
  let v := tables.narrow.get ⟨p[3].val + y.val + 16*x.val, by omega⟩
  let a := tables.phase.get ⟨p[0].val + 8*x.val + u.val, by omega⟩
  let b := tables.phase.get ⟨p[2].val + 2*y.val + 320 - 4*x.val + v.val, by omega⟩
  UInt8.ofNatLT (a.val+b.val) (by unfold UInt8.size; omega)

private def oscillators (t : Nat) : Phase × Phase :=
  if t < 1114 then layers .fire (t-11)
  else if t < 2149 then layers .spectrum (t-1114)
  else layers .silver (t-2149)

private def layer (pair : Phase × Phase) : Pass → Phase
  | .kEven | .kOdd => pair.2
  | .lEven | .lOdd => pair.1

/-- A store writes four groups on a single row of a pass. Scanout can
    cross the write position in the middle of a visible line. -/
private structure Line where
  ready : Fin (storesPerRow+1)
  old : Phase
  new : Phase

@[inline] private def Line.phase (l : Line) (x : Fin 81) : Phase :=
  if x.val / 4 < l.ready.val then l.new else l.old

private def field (tables : Tables) (scan : Scan) (tick : Nat) (top : Fin 401)
    (pan : Display.Pan) : Pixels 320 400 := Id.run do
  let previous := oscillators (tick-1)
  let current := oscillators tick
  let updated := oscillators (tick+1)
  let mut pixels : Pixels 320 400 := .fill 0
  for hy : y in [:min 280 (400-top.val)] do
    have : y < min 280 (400-top.val) := hy.upper
    let row : Fin 280 := ⟨y, by omega⟩
    let line (pass : Pass) : Line :=
      let e := scan[pass.index]
      let a := layer previous pass
      let b := layer current pass
      let c := layer updated pass
      let ready := e.rowStores row
      match e.latch with
      | .normal => ⟨ready,b,c⟩
      | .stale => ⟨ready,a,c⟩
      | .interrupted => ⟨ready,b,b.set 0 c[0]⟩
      | .resumed => ⟨ready,a.set 0 b[0],c⟩
    let (a,b) := if y%2 == 0 then (line .lEven, line .kEven) else (line .kOdd, line .lOdd)
    let pairAt (x : Fin 81) :=
      (colorIndex tables (a.phase x) row x, colorIndex tables (b.phase x) row x)
    -- In the shifted field the second pair already belongs to the next group.
    let mut front := pairAt 0
    for hx : x in [:80] do
      have : x < 80 := hx.upper
      let following := pairAt ⟨x+1,by omega⟩
      let back := if pan == .aligned then front else following
      let i := 320*(top.val+y) + 4*x
      pixels := pixels.set i front.1 (by omega)
      pixels := pixels.set (i+1) front.2 (by omega)
      pixels := pixels.set (i+2) back.1 (by omega)
      pixels := pixels.set (i+3) back.2 (by omega)
      front := following
  return pixels

private def colors (tables : Tables) (stage : Stage) : Palette := Vector.ofFn fun i =>
  let x := tables.ramp.get ⟨i.val%64, by omega⟩
  let y := tables.ramp.get ⟨63-i.val%64, by omega⟩
  match stage, i.val/64 with
  | .fire, 0 | .spectrum, 0 => ⟨x,0,0⟩
  | .fire, 1 => ⟨y,0,0⟩
  | .fire, 2 => ⟨0,0,x⟩
  | .fire, _ => ⟨x,0,y⟩
  | .spectrum, 1 => ⟨y,0,x⟩
  | .spectrum, 2 => ⟨0,x,y⟩
  | .spectrum, _ => ⟨x,tables.ramp[63],x⟩
  | .silver, 1 => .gray ⟨x.val/2, by omega⟩
  | .silver, 2 => .gray ⟨y.val/2, by omega⟩
  | .silver, _ => .black

/-- At each palette switch only the high byte is cleared. The retained
    low byte carries the rounding phase from the preceding fade. -/
private def fades (tables : Tables) : Vector Palette 192 :=
  let a := colors tables .fire
  let b := colors tables .spectrum
  let c := colors tables .silver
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

/-- Local clocks for the entry, two palette changes and final drop. -/
private inductive Passage where
  | opening (age : Fin 973)
  | second (age : Fin 1033)
  | third (age : Fin 516)
  | exit (age : Fin 66)

private def passage (i : Fin 2588) : Passage :=
  if h : i.val < 973 then .opening ⟨i.val,h⟩
  else if h : i.val < 2006 then .second ⟨i.val-973,by omega⟩
  else if h : i.val < 2522 then .third ⟨i.val-2006,by omega⟩
  else .exit ⟨i.val-2522,by omega⟩

private def Passage.fade : Passage → Fin 192
  | .opening i => ⟨min 127 i.val,by omega⟩
  | .second i => ⟨127+min 32 (i.val-64),by omega⟩
  | .third i => ⟨159+min 32 (i.val-64),by omega⟩
  | .exit _ => 191

/-- The interrupts that pan the display continue while the falling
    split hides a reset of the wave parameters. -/
private def Passage.clock : Passage → Nat
  | .opening i => 68+i.val
  | .second i => if i.val ≤ 64 then 1041+i.val else 1114+(i.val-65)
  | .third i => if i.val ≤ 64 then 2082+i.val else 2149+(i.val-65)
  | .exit i => 2600+i.val

private def Passage.top (p : Passage) (pan : Display.Pan) : Fin 401 :=
  let normal : Fin 401 := if pan == .aligned then 61 else 62
  let drop (age : Nat) : Fin 401 :=
    ⟨min 400 (61 + (age+1)^2/4*43/128),by omega⟩
  let split (age : Nat) : Fin 401 :=
    if age == 0 || age ≥ 96 then normal
    else if age ≤ 64 then drop age else 61
  match p with
  | .opening i => if i.val < 127 then 61 else normal
  | .second i => split i.val
  | .third i => split i.val
  | .exit i => drop i.val

def fields (tables : Tables) (timing : Timing 2588) : Scene 2588 :=
  let ramps := fades tables
  Scene.draw fun i =>
    let pan := Display.Pan.alternating i.val
    let p := passage i
    let palette := if i.val < 3 then .replicate _ .white else ramps[p.fade]
    ⟨320,400,field tables (timing.scan i) p.clock (p.top pan) pan,palette⟩

/-- All four passes derive their phases from the tick. There is no
    previous field carried between refreshes. -/
theorem fields_stateAt (tables : Tables) (a b : Timing 2588) (t : Fin 2589) :
    (fields tables a).stateAt t = (fields tables b).stateAt t := rfl

def scene (tables : Tables) (timing : Timing 2588) : Scene 4718 :=
  let white : Scene 77 := .draw fun _ => ⟨320,200,.fill 0,.replicate _ .white⟩
  let black : Scene 49 := .draw fun _ => .black 320 400
  ((white.seq (fields tables timing)).seq black).seq Cube.scene

end Second.Plasma
