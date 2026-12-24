import ShowAssets
import Second.Scanout
import Second.Scene

namespace Second.Scroll

private def shade (water : Bool) (t : Nat) (colors : Palette) : Palette :=
  Vector.ofFn fun i =>
    let c := colors[i]
    if water then
      let f (red : Bool) (v : Fin 64) :=
        let step (k : Nat) := if red && i.val > 0 then 2*k+1 else k
        Color.dac (if t < 30 then 0 else if t ≥ 2006 then v.val-step (t-2006)
                   else min v.val (step (min 62 ((t-30)/2))))
      ⟨f true c.r, f false c.g, f false c.b⟩
    else
      let rise := if i.val%128 < 32 then min 62 ((t-137)/2) else t-1
      -- The decrement loop stops at one. Only the mode switch clears
      -- the remaining glow, fourteen refreshes before the portrait.
      c.map fun v => Color.dac (
        if t ≥ 2010 then 0
        else if t ≥ 1934 then max (min 1 v.val) (v.val-(t-1934))
        else min v.val rise)

open Scanout

/-- Each refresh updates just one of the three disjoint projection maps.
    Zero ink restores the background at that address. -/
def paint (art : Art l) (t : Fin l.draws) : Paint l.stores Unit :=
  let phase : Fin 3 := ⟨t.val%3,by omega⟩
  let shift := t.val/3
  have limit : shift ≤ l.travel := by unfold Layout.travel; omega
  let taps := art.passes[phase]
  Paint.each taps.size fun k =>
    let tap := taps[k]
    let ink := art.strip.atXY ⟨tap.column.val+shift,by omega⟩ tap.row
    let base := art.back.get tap.screen
    -- Forest adds the high-bank text index modulo 256. Water replaces it.
    let pixel := if l.water then (if ink == 0 then base else ink) else base + ink
    Paint.put (k.castLE (art.fits phase)) tap.screen pixel

/-- The water fade programs the DAC while the beam is moving. Keep
    the current palette at its original indices and use free entries
    for the older shades still visible near the top. Only the displayed
    copy is reindexed, never the page used by the next projection. -/
private def waterFade (pixels : Page) (prior colors : Palette) (clock : Sweep 256) : Frame := Id.run do
  let limits := clock.lines
  let mut used := Vector.replicate 256 false
  let mut needed := Vector.replicate 256 false
  for h : i in [:320*200] do
    have : i < 320*200 := h.upper
    let k := pixels[i].toFin
    used := used.set k.val true
    if k.val ≥ limits[i/320].val && prior[k] != colors[k] then
      needed := needed.set k.val true
  let entries := List.finRange 256
  let free := entries.filter fun i => !used[i]
  let older := entries.filter fun i => needed[i]
  let mut palette := colors
  let mut aliases := Vector.finRange 256
  for k in older, slot in free do
    aliases := aliases.set k.val slot
    palette := palette.set slot.val prior[k]
  let image : Page := Pixels.ofFn fun i : Address =>
    let k := pixels[i].toFin
    if k.val < limits[row i].val then pixels[i] else aliases[k].val.toUInt8
  return ⟨320,200,image,palette⟩

def project (l : Layout) (art : Art l)
    (timing : Timing l.stores l.draws) (dac : l.water → Timing 256 65) : Scene l.ticks :=
  Scene.stateful (⟨art.back⟩ : Memory) fun t page =>
    let pages : Pages := if h : l.start ≤ t.val ∧ t.val-l.start < l.draws then
        let draw : Fin l.draws := ⟨t.val-l.start,h.2⟩
        (timing[draw].run page (paint art draw)).2
      else page.latched
    let image := if !l.water && t.val == 2009 then
        -- The new mode clears video memory after scanline 67.
        ⟨pages.visible.pixels.data.extract 0 (68*320) ++ Vector.replicate (132*320) (0 : UInt8)⟩
      else pages.visible.pixels
    let colors := shade l.water t.val art.colors
    let frame := if h : l.water ∧ 2006 ≤ t.val ∧ t.val < 2071 then
        let tick : Fin 65 := ⟨t.val-2006,by omega⟩
        waterFade image (shade true (t.val-1) art.colors) colors (dac h.1)[tick]
      else ⟨320,200,image,colors⟩
    (frame,pages.memory)

/-- Neither the projection stores nor the palette fade can feed the
    displayed image back into the next projection. -/
theorem project_stateAt (art : Art l) (a b : Timing l.stores l.draws) (c d : l.water → Timing 256 65)
    (t : Fin (l.ticks+1)) :
    (project l art a c).stateAt t = (project l art b d).stateAt t := by
  apply Scene.stateful_stateAt_congr
  intro i page
  dsimp only
  split
  · apply Sweep.memory_eq
  · rfl

def forest : Scene 2024 := project hills Embedded.forest Embedded.forestScan nofun

def water : Scene 2074 := project lake Embedded.water Embedded.waterScan (fun _ => Embedded.waterDac)

end Second.Scroll
