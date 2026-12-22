import Media
import Second.Flight.Render
import Second.Effects.Ice

namespace Second.City
open Flight

def flight : Animation .city :=
  Decode.prepare .city (Decode.models Media.models) Media.city Media.directory Media.motion

private def colors : Palette :=
  let raw := (Media.city.slice 16 768).colors
  (((raw.set 252 .black).set 253 .white).set 254 .white).set 255 .black

private def bands (pic : Logo.Picture) : Page := Vector.ofFn fun i =>
  let x := i.val%320
  let y := i.val/320
  let middle := 68 ≤ x && x ≤ 252
  if y < 25 && x ≥ 256 then pic.pixels[i.val]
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

private def flash (t : Nat) : Palette :=
  if t ≤ 3896 then colors else
    Vector.ofFn fun i => colors[i+1].map (fun c => Color.dac (c.val+4*(t-3896)))

private def view (i : Fin 1801) : Page := render flight (.replicate _ 255) i

abbrev State := Option (Fin 1801 × Page)

/-- The city begins on the previous logo, changes mode, then draws a
    fresh pose every other refresh. Cache only the current page. -/
def scene (logo : Logo.Picture) : Scene 3912 State :=
  let ice := Ice.hold logo
  let mask := bands ice
  let halfway : Pixels 320 400 := mask ++ ice.pixels.extract 64000 128000
  { start := none
    step := fun t state =>
      if t.val < 296 then
        let age := t.val - 23
        let pal := dissolve ice age
        let frame : Frame := if age < 49 then ⟨320,400,ice.pixels,pal⟩
          else if age ≤ 50 then ⟨320,400,halfway,pal⟩
          else ⟨320,200,mask,pal⟩
        (frame,state)
      else
        let i : Fin 1801 := ⟨min 1800 ((t.val-296)/2), by omega⟩
        let page := match state with
          | some (j,p) => if i == j then p else view i
          | none => view i
        (⟨320,200,page,flash t.val⟩,some (i,page)) }

/-- The last two poses occupy four video pages. The new stride reads
    alternating scanlines from them until the logo replaces the image. -/
private def handoff : Pixels 320 400 :=
  let previous := view 1799
  let last := view 1800
  Vector.ofFn fun i =>
    let y := i.val/320
    let src := if y < 100 || y ≥ 300 then previous else last
    src[640*(y%100)+i.val%320]

def closing (logo : Logo.Picture) : Scene 630 Unit :=
  Scene.draw fun t =>
    let pal := Vector.ofFn fun i : Fin 256 =>
      if i.val ≥ 170 then Color.white
      else if t.val ≥ 542 then Color.blend .black (2*(t.val-541)) logo.palette[i]
      else Color.blend .white (128-(t.val-47)) logo.palette[i]
    ⟨320,400,if t.val < 36 then handoff else logo.pixels,pal⟩

end Second.City
