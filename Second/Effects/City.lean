import Second.Display
import ShowAssets
import Second.Flight.Render
import Second.Flight.Schedule
import Second.Effects.Ice
import Second.Effects.Credits

namespace Second.City
open Flight

def flight : Animation .city := Embedded.city

private def colors : Palette :=
  let raw := Embedded.cityPalette
  (((raw.set 252 .black).set 253 .white).set 254 .white).set 255 .black

private def bands (pic : Logo.Picture) (page : Fin 2) : Page := Vector.ofFn fun i =>
  let x := i.val%320
  let y := i.val/320
  let middle := 68 ≤ x && x ≤ 252
  if h : y < 25 ∧ x ≥ 256 then pic.pixels[65536*page.val+i.val]'(by omega)
  else if y ≥ 25 && y < 175 then (if middle then 253 else 254)
  else if middle then 252 else 0

private def dissolve (pic : Logo.Picture) (t : Nat) : Palette :=
  if t ≥ 100 then colors else
  Vector.ofFn fun i =>
    pic.palette[i].map fun c =>
      let v := if 1 ≤ i.val && i.val < 254 then min 63 (c.val+2*min 33 t) else c.val
      let d := 2*(t-67)
      Color.dac (if i.val ≥ 1 && i.val < 253 then v-d
                 else if 253 ≤ i.val && i.val < 255 then v+d else v)

/-- The DAC write starts at index 255 and wraps to zero. The first
    of the sixteen increments is already visible at the first flash tick. -/
private def flash (t : Fin 3617) : Palette :=
  if t.val ≤ 3600 then colors else
    Vector.ofFn fun i => colors[i+1].map (fun c => Color.dac (c.val+4*(t.val-3600)))

/-- At the taller video mode the display reads through the 1,536 bytes
    between page starts, retaining the data left by the ice scene. -/
private def wide (ice : Pixels 320 400) (first second : Page) : Pixels 320 400 :=
  first ++ ice.extract 64000 65536 ++ second.extract 0 62464

private def opening (logo : Logo.Picture) : Scene 295 :=
  let ice := Ice.hold logo
  let mask := bands ice 0
  let halfway : Pixels 320 400 := mask ++ ice.pixels.extract 64000 128000
  let both := wide ice.pixels mask (bands ice 1)
  Scene.draw fun t =>
    let age := t.val - 23
    let pal := dissolve ice age
    if age < 49 then ⟨320,400,ice.pixels,pal⟩
    else if age ≤ 50 then ⟨320,400,halfway,pal⟩
    else if age ≤ 52 then ⟨320,400,both,pal⟩
    else ⟨320,200,mask,pal⟩

private def view (i : Fin 1801) : Display.Page .displayed i :=
  let back := Display.Page.begin i (.replicate _ 255)
  (back.rasterize fun pixels => render flight pixels i).present

private def swaps := Schedule.city Embedded.cityCosts

/-- The first pose is already present before the first swap. Cache it at
    each scene boundary, independently of palette changes during the flash. -/
private def scan := Schedule.scanout 3617 2 (.pose (r := .city) ⟨0,by decide⟩)
  swaps

def pose (t : Fin 3618) : Fin 1801 :=
  match scan.get ⟨t.val-1, by omega⟩ with
  | .pose i => i

private def fly : Scene 3617 :=
  Scene.indexed (fun t => Display.Page .displayed (pose t)) (view (pose 0)) fun t prior =>
    let page : Display.Page .displayed (pose t.succ) :=
      if same : pose t.castSucc = pose t.succ then same ▸ prior
      else view (pose t.succ)
    (page.frame (flash t), page)

def scene (logo : Logo.Picture) : Scene 3912 := (opening logo).seq fly

/-- Retain the last submission to each physical slot. The mode switch
    exposes pages zero and one together under the white palette. -/
private def handoff : Pixels 320 400 :=
  let slots := swaps.foldl (fun bank swap =>
    match swap.image with
    | .pose i => bank.set swap.slot.val i) (Vector.replicate 4 (pose 0))
  wide (Ice.hold Embedded.ice).pixels (view slots[0]).scan (view slots[1]).scan

private def finalPage := view (pose 3617)

def closing (logo : Logo.Picture) : Scene 630 :=
  Scene.draw fun t =>
    if h : 627 ≤ t.val then Credits.entry ⟨t.val-627,by omega⟩ else
    let pal := Vector.ofFn fun i : Fin 256 =>
      if i.val ≥ 170 then Color.white
      else if t.val ≥ 542 then Color.blend .black (2*(t.val-541)) logo.palette[i]
      else Color.blend .white (128-(t.val-47)) logo.palette[i]
    if t.val < 9 then finalPage.frame pal
    else ⟨320,400,if t.val < 38 then handoff else logo.pixels,pal⟩

end Second.City
