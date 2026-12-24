import Second.Audio.Song

namespace Second.Audio.MixSpec

/-- Input to one source pair, before volume, panning or saturation.
    An inactive voice has volume zero and the unsigned silence byte. -/
structure Input where
  volume : Fin 65
  byte : UInt8

def silent : Input := ⟨0,128⟩
abbrev Inputs := Fin 8 → Input

/-- The continuous cut uses 3:1 panning. Divide by four for the pan and
    128 for the fade, rounding the final signed result toward zero. -/
def continuous (xs : Inputs) (fade : Fin 129) : Int × Int :=
  let v (i : Fin 8) := ((xs i).byte.toNat - (128 : Int)) * (xs i).volume.val
  let even := v 0 + v 2 + v 4 + v 6
  let odd := v 1 + v 3 + v 5 + v 7
  let pan (a b : Int) := ((3*a + b) * fade.val).tdiv 512
  (pan even odd, pan odd even)

/-- Quantize each DMA voice and its zero point separately. Sum each side
    before halving, saturating to signed eight bits and expanding to PCM. -/
def dma (xs : Inputs) (fade : Fin 129) : Int × Int :=
  let v (i : Fin 8) :=
    let level := min 63 ((xs i).volume.val * fade.val / 128)
    let gain := level * 255 / 63
    (((xs i).byte.toNat * gain / 256 : Nat) : Int) - (gain / 2 : Nat)
  let pcm (s : Int) := 256 * max (-128) (min 127 (s / 2))
  (pcm (v 1 + v 3 + v 5 + v 7), pcm (v 0 + v 2 + v 4 + v 6))

def interpolate (a b : Int × Int) (phase : Fin 262144) : Int × Int :=
  let w : Int := phase.val
  let blend (x y : Int) := (x*(262144-w) + y*w) / 262144
  (blend a.1 b.1, blend a.2 b.2)

/-- The DMA source advances 109221/262144 of a pair per output sample.
    Compute the two indices and the interpolation fraction from absolute time. -/
def output (timing : Timing) (inputs : Instant .source → Inputs) (t : Instant .output)
    (fade : Fin 129) : Int × Int :=
  match timing with
  | .continuous => continuous (inputs ⟨t.val⟩) fade
  | .dma _ =>
    let pos := t.val * 109221
    let i := pos / 262144
    let pair (j : Nat) := dma (inputs ⟨j⟩) fade
    interpolate (pair i) (pair (i+1)) ⟨pos % 262144, by omega⟩

theorem continuous_silent (f : Fin 129) : continuous (fun _ => silent) f = (0,0) := by
  simp [continuous, silent]

theorem dma_silent (f : Fin 129) : dma (fun _ => silent) f = (0,0) := by
  simp [dma, silent]
  decide

end Second.Audio.MixSpec
