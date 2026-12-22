import ShowAssets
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

private def project (l : Layout) (art : Art l) : Scene l.ticks :=
  let ⟨back, colors, strip, passes⟩ := art
  Scene.draw fun t => Id.run do
    let mut image := back
    for phase in List.finRange 3 do
      if l.start + phase.val ≤ t.val then
        let shift := (t.val - l.start - phase.val)/3
        have limit : shift ≤ l.travel := by unfold Layout.travel; omega
        for tap in passes[phase] do
          let ink := strip.atXY ⟨tap.column.val+shift,by omega⟩ tap.row
          if ink != 0 then
            let pixel := if l.water then ink else back.get tap.screen + ink
            image := image.set tap.screen.val pixel tap.screen.isLt
    return ⟨320,200,image,shade l.water t.val colors⟩

def forest : Scene 2024 := project hills Embedded.forest

def water : Scene 2074 := project lake Embedded.water

end Second.Scroll
