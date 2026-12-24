import Second.Fixed
import Second.Time
import Second.Audio.DMA
import Second.Audio.MixSpec

/-- Signed values of the left and right PCM channels. -/
def Second.Stereo.channels (s : Second.Stereo) : Int × Int := (s.left.toInt, s.right.toInt)

namespace Second.Audio

abbrev Fade := BoundedFixed .scalar 7 0 128

/-- Every legal fade corresponds to one of the 129 integer levels. -/
theorem Fade.exists_level (gain : Fade) : ∃ level : Fin 129, gain = .ofFin level := by
  cases gain
  rename_i n lo hi
  refine ⟨⟨n.toNat,by omega⟩, ?_⟩
  simp only [BoundedFixed.ofFin, Int.toNat_of_nonneg lo]

/-- A mixer chooses the representation of one voice, its gain curve and
    the way it combines eight simultaneous contributions into stereo. -/
structure Mixer (Signal : Type) where
  weight : Fin 65 → UInt8 → Signal
  /-- A mixer can only observe the eight simultaneous signals. -/
  stereo : (Fin 8 → Signal) → Stereo

namespace Mixer

@[inline] def silent (m : Mixer α) : α := m.weight 0 128

@[inline] def combine (m : Mixer α) (tracks : Vector (Vector α n) 8) (i : Fin n) : Stereo :=
  m.stereo fun v => (tracks.get v).get i

/-- Changing any other column cannot affect this stereo pair. -/
theorem pointwise (m : Mixer α) (a : Vector (Vector α n) 8) (b : Vector (Vector α k) 8)
    (i : Fin n) (j : Fin k) (same : ∀ v, (a.get v).get i = (b.get v).get j) :
    m.combine a i = m.combine b j :=
  congrArg m.stereo (funext same)

private abbrev Level (bits : Nat) (lo hi : Int) := BoundedFixed .amplitude bits lo hi

private def lane (tracks : Fin 8 → Level bits lo hi) (side : Fin 2) :=
  let voice (j : Fin 4) := tracks ⟨2*j.val + side.val, by omega⟩
  ((voice 0).add (voice 1)).add ((voice 2).add (voice 3))

/-- The five-part cut mixes at the output rate with 3:1 stereo panning. -/
def continuous (fade : Fade) : Mixer (Level 8 (-32768 * 64) (32512 * 64)) where
  weight vol :=
    let gain := BoundedFixed.ofFin (u := .scalar) (f := 8) vol
    fun byte =>
      have := byte.toNat_lt
      let signal : Level 0 (-32768) 32512 := .ofScaled (((byte.toNat : Int) - 128) * 256)
      signal.scale gain
  stereo tracks :=
    let pan (near far : Fin 2) :=
      let weighted (side : Fin 2) (n : Int) :=
        (lane tracks side).scale (BoundedFixed.constant (f := 2) n)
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
  weight vol :=
    let master := (BoundedFixed.ofFin (u := .scalar) (f := 0) vol).scale fade
    let v := min 63 (master.down 0).whole.toNat
    contribution ⟨v * 255 / 63, by omega⟩
  stereo tracks :=
    let channel (side : Fin 2) :=
      let sample := ((lane tracks side).down 0).clip (-128) 127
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

/-- Mix a single column of unweighted voice inputs. -/
def column (m : Mixer α) (xs : MixSpec.Inputs) : Stereo :=
  m.stereo fun j => m.weight (xs j).volume (xs j).byte

private theorem pcm_exact (x : BoundedFixed u 0 lo hi) (l : -(2^15 : Int) ≤ lo)
    (h : hi < (2^15 : Int)) : (x.toInt16 l h).whole.toInt = x.whole := by
  cases x
  rename_i a ha hb
  exact Int16.toInt_ofInt_of_le (Int.le_trans l ha) (Int.lt_of_le_of_lt hb h)

private theorem pan (a b f : Int) :
    ((256*a*3 + 256*b*1)*f).tdiv (2^(8+2+7)) = ((3*a+b)*f).tdiv 512 := by
  rw [Int.mul_assoc, Int.mul_comm a 3, Int.mul_one, ← Int.mul_add, Int.mul_assoc]
  exact Int.mul_tdiv_mul_of_pos _ 512 (show (0:Int) < 256 by decide)

theorem continuous_column (xs : MixSpec.Inputs) (f : Fin 129) :
    ((continuous (.ofFin f)).column xs).channels = MixSpec.continuous xs f := by
  simp only [Stereo.channels, column, continuous, lane, pcm_exact, MixSpec.continuous]
  simp only [BoundedFixed.whole, BoundedFixed.trunc, BoundedFixed.scale,
    BoundedFixed.constant, BoundedFixed.ofScaled, BoundedFixed.add, BoundedFixed.ofFin]
  have scale (x v : Int) : x*256*v = 256*(x*v) := by rw [Int.mul_comm x, Int.mul_assoc]
  simp only [scale, ← Int.mul_add, pan, Int.add_assoc] <;> rfl

theorem dma_column (xs : MixSpec.Inputs) (f : Fin 129) :
    ((dma (.ofFin f)).column xs).channels = MixSpec.dma xs f := by
  simp only [Stereo.channels, column, dma, lane, pcm_exact, MixSpec.dma]
  simp only [BoundedFixed.whole, BoundedFixed.down, BoundedFixed.scale, BoundedFixed.clip,
    BoundedFixed.constant, BoundedFixed.ofScaled, BoundedFixed.add, BoundedFixed.ofFin, contribution]
  simp only [Int.mul_comm 256, Int.add_assoc] <;> rfl

theorem interpolatePair_channels (a b : Stereo) (phase : DMA.Phase) :
    (interpolatePair a b phase).channels =
      MixSpec.interpolate a.channels b.channels phase := by
  simp only [Stereo.channels, interpolatePair, interpolate, pcm_exact]
  rfl

end Mixer
end Second.Audio
