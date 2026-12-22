import Second.Fixed
import Second.Time
import Second.Audio.Song

namespace Second.Audio

abbrev Fade := BoundedFixed .scalar 7 0 128

/-- A mixer chooses the representation of one voice, its gain curve and
    the way it combines eight simultaneous contributions into stereo. -/
structure Mixer (Signal : Type) where
  silent : Signal
  weight : Fin 65 → UInt8 → Signal
  combine : {n : Nat} → Vector (Vector Signal n) 8 → Fin n → Stereo

namespace DMA

/-- The captured device consumes 20 kHz pairs through a 44.1 kHz Q14
    mixer. Express that same rate directly on our 48 kHz output clock.
    The reduced ratio is 109221/262144, so Q18 represents it exactly. -/
abbrev unit := 262144
abbrev Phase := Fin unit
def step := (20000 * 16384 / 44100) * 44100 * 16 / sampleRate

def outputAt (pairs : Nat) := pairs * unit / step

def position (samples : Nat) : Nat × Phase :=
  (samples*step/unit, Fin.ofNat unit (samples*step))

end DMA

namespace Mixer

private abbrev Level (bits : Nat) (lo hi : Int) := BoundedFixed .amplitude bits lo hi

private def lane (tracks : Vector (Vector (Level bits lo hi) n) 8) (i : Fin n) (side : Fin 2) :=
  let voice (j : Fin 4) := (tracks.get ⟨2*j.val + side.val, by omega⟩).get i
  ((voice 0).add (voice 1)).add ((voice 2).add (voice 3))

/-- The five-part cut mixes at the output rate with 3:1 stereo panning. -/
def continuous (fade : Fade) : Mixer (Level 8 (-32768 * 64) (32512 * 64)) where
  silent := .ofScaled 0
  weight vol :=
    let gain := BoundedFixed.ofFin (u := .scalar) (f := 8) vol
    fun byte =>
      have := byte.toNat_lt
      let signal : Level 0 (-32768) 32512 := .ofScaled (((byte.toNat : Int) - 128) * 256)
      signal.scale gain
  combine tracks i :=
    let pan (near far : Fin 2) :=
      let weighted (side : Fin 2) (n : Int) :=
        (lane tracks i side).scale (BoundedFixed.constant (f := 2) n)
      let sum := (weighted near 3).add (weighted far 1)
      (sum.scale fade).trunc.toInt16.whole
    ⟨pan 0 1, pan 1 0⟩

/-- STMIK scales the unsigned byte and its silence level independently.
    Their difference is in half units of the final eight-bit output. -/
private def contribution (gain : Fin 256) (byte : UInt8) : Level 1 (-127) 127 :=
  have : byte.toNat * gain.val ≤ 255 * gain.val :=
    Nat.mul_le_mul_right _ (by have := byte.toNat_lt; omega)
  .ofScaled (((byte.toNat * gain.val / 256 : Nat) : Int) - (gain.val / 2 : Nat))

/-- Four voices per side. The Sound Blaster receives the odd channels
    first. Saturation happens once, after all four additions. -/
def dma (fade : Fade) : Mixer (Level 1 (-127) 127) where
  silent := .ofScaled 0
  weight vol :=
    let master := (BoundedFixed.ofFin (u := .scalar) (f := 0) vol).scale fade
    let v := min 63 (master.down 0).whole.toNat
    contribution ⟨v * 255 / 63, by omega⟩
  combine tracks i :=
    let channel (side : Fin 2) :=
      let sample := ((lane tracks i side).down 0).clip (-128) 127
      (sample.scale (BoundedFixed.constant (f := 0) 256)).toInt16.whole
    ⟨channel 1, channel 0⟩

/-- Convex interpolation preserves the signed PCM bounds. -/
private def interpolate (a b : Int16) (phase : DMA.Phase) : Int16 :=
  let w : Int := phase.val
  have bounds (x : Int16) (k : Int) (hk : 0 ≤ k) :=
    And.intro (Int.mul_le_mul_of_nonneg_right x.le_toInt hk)
      (Int.mul_le_mul_of_nonneg_right (show x.toInt ≤ 32767 by have := x.toInt_lt; omega) hk)
  have := bounds a (DMA.unit-w) (by omega)
  have := bounds b w (by omega)
  let result : Level 0 (-32768) 32767 :=
    .ofScaled ((a.toInt*(DMA.unit-w) + b.toInt*w)/DMA.unit)
      (by unfold DMA.unit at *; omega) (by unfold DMA.unit at *; omega)
  result.toInt16.whole

def resample (count : Nat) (phase : DMA.Phase)
    (source : Vector Stereo ((phase.val + DMA.step*count)/DMA.unit + 2)) : Vector Stereo count :=
  Vector.ofFn fun i =>
    let pos := phase.val + DMA.step*i.val
    let f := Fin.ofNat DMA.unit pos
    have limit : pos / DMA.unit ≤ (phase.val + DMA.step*count) / DMA.unit :=
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt i.isLt)) _)
    let a := source[pos/DMA.unit]
    let b := source[pos/DMA.unit+1]
    ⟨interpolate a.left b.left f,interpolate a.right b.right f⟩

end Mixer
end Second.Audio
