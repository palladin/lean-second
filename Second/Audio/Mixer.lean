import Second.Fixed
import Second.Time
import Second.Audio.DMA

namespace Second.Audio

abbrev Fade := BoundedFixed .scalar 7 0 128

/-- A mixer chooses the representation of one voice, its gain curve and
    the way it combines eight simultaneous contributions into stereo. -/
structure Mixer (Signal : Type) where
  silent : Signal
  weight : Fin 65 → UInt8 → Signal
  combine : {n : Nat} → Vector (Vector Signal n) 8 → Fin n → Stereo
  /-- Combining a column can only observe those eight simultaneous values. -/
  pointwise : ∀ {n k} (a : Vector (Vector Signal n) 8) (b : Vector (Vector Signal k) 8)
    (i : Fin n) (j : Fin k), (∀ v, (a.get v).get i = (b.get v).get j) →
      combine a i = combine b j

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
  pointwise _ _ _ _ same := by simp only [lane, same]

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
  pointwise _ _ _ _ same := by simp only [lane, same]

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

@[inline] def interpolatePair (a b : Stereo) (phase : DMA.Phase) : Stereo :=
  ⟨interpolate a.left b.left phase, interpolate a.right b.right phase⟩

private theorem advance_le (phase : DMA.Phase) (count : Duration .output) (i : Fin count.val) :
    (DMA.advance phase ⟨i.val⟩).1.val ≤ (DMA.advance phase count).1.val :=
  Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt i.isLt)) _)

def resample (count : Duration .output) (phase : DMA.Phase)
    (source : Vector Stereo ((DMA.advance phase count).1.val + 2)) : Vector Stereo count.val :=
  Vector.ofFn fun i =>
    let pos := phase.val + DMA.step*i.val
    let f := Fin.ofNat DMA.unit pos
    have limit : pos / DMA.unit ≤ (phase.val + DMA.step*count.val) / DMA.unit :=
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt i.isLt)) _)
    let a := source[pos/DMA.unit]' (by simp only [DMA.advance]; omega)
    let b := source[pos/DMA.unit+1]' (by simp only [DMA.advance]; omega)
    interpolatePair a b f

/-- A DMA sample depends only on the two adjacent source pairs and
    the fractional phase at this output position. -/
theorem resample_get (count : Duration .output) (phase : DMA.Phase)
    (source : Vector Stereo ((DMA.advance phase count).1.val + 2)) (i : Fin count.val) :
    let pos := DMA.advance phase ⟨i.val⟩
    have := advance_le phase count i
    (resample count phase source)[i.val] =
      interpolatePair source[pos.1.val] source[pos.1.val+1] pos.2 := by
  simp only [resample, Vector.getElem_ofFn]
  rfl

end Mixer
end Second.Audio
