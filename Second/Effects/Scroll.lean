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
        Color.dac (if t < 30 then 0 else if t ≥ 2009 then v.val-step (t-2009)
                   else min v.val (step (min 62 ((t-30)/2))))
      ⟨f true c.r, f false c.g, f false c.b⟩
    else
      let rise := if i.val%128 < 32 then min 62 ((t-137)/2) else t-1
      -- The decrement loop stops at one. Only the mode switch clears
      -- the remaining glow, twelve refreshes before the portrait.
      c.map fun v => Color.dac (
        if t ≥ 2012 then 0
        else if t ≥ 1936 then max (min 1 v.val) (v.val-(t-1936))
        else min v.val rise)

open Scanout

/-- Each refresh updates just one of the three disjoint projection maps.
    Zero ink restores the background at that address. -/
def paint (art : Art l) (t : Fin l.draws) (writer : Writer l.stores σ) :
    StateM σ Unit := do
  let phase : Fin 3 := ⟨t.val%3,by omega⟩
  let shift := t.val/3
  have limit : shift ≤ l.travel := by unfold Layout.travel; omega
  let taps := art.passes[phase]
  for h : k in [:taps.size] do
    have hk : k < taps.size := h.upper
    let tap := taps[k]
    let ink := art.strip.atXY ⟨tap.column.val+shift,by omega⟩ tap.row
    let base := art.back.get tap.screen
    -- Forest adds the high-bank text index modulo 256. Water replaces it.
    let pixel := if l.water then (if ink == 0 then base else ink) else base + ink
    let slot : Fin l.stores := ⟨k,Nat.lt_of_lt_of_le hk (art.fits phase)⟩
    modify (writer.put slot tap.screen pixel)

private def project (l : Layout) (art : Art l)
    (timing : Vector (Bands l.stores 2) l.draws) : Scene l.ticks :=
  Scene.stateful art.back fun t page =>
    let pages : Pages := if h : l.start ≤ t.val ∧ t.val-l.start < l.draws then
        let draw : Fin l.draws := ⟨t.val-l.start,h.2⟩
        ((paint art draw (bandScan timing[draw])).run ⟨page,page⟩).2
      else ⟨page,page⟩
    let image := if !l.water && t.val == 2011 then
        -- The new mode clears video memory after the first band.
        pages.visible.extract 0 16000 ++ Vector.replicate 48000 (0 : UInt8)
      else pages.visible
    (⟨320,200,image,shade l.water t.val art.colors⟩,pages.memory)

def forest : Scene 2024 := project hills Embedded.forest Embedded.forestScan

def water : Scene 2074 := project lake Embedded.water Embedded.waterScan

end Second.Scroll
