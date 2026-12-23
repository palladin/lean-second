import Second.Audio.Song

namespace Second.Audio

/-- At each tracker tick the driver requests a whole number of bytes. -/
def Song.dmaBytes (song : Song n) (ticks : Duration .tracker) : Duration .dma :=
  ⟨ticks.val * (100000 / song.tempo.val)⟩

def DMA.byteAt (start : DMA) (song : Song n) (tick : Instant .tracker) : Instant .dma :=
  start.bytes + song.dmaBytes (tick.since 0)

/-- Change tempo without resetting the partially filled DMA cell. -/
def DMA.after (start : DMA) (song : Song n) (ticks : Fin (song.ticks + 1)) : DMA :=
  ⟨start.byteAt song ⟨ticks.val⟩⟩

namespace DMA

/-- A repeating beat must cover a positive, whole number of stereo pairs.
    An odd byte count would shift the channel boundary on each repeat. -/
def pairPeriod (bytes : Duration .dma) (positive : 0 < bytes.val := by decide +kernel)
    (aligned : bytes.val % 2 = 0 := by decide +kernel) : Period .source :=
  ⟨⟨bytes.val / 2⟩, by change 0 < bytes.val / 2; omega⟩

/-- The captured device consumes 20 kHz pairs through a 44.1 kHz Q14
    mixer. Express that same rate directly on our 48 kHz output clock.
    The reduced ratio is 109221/262144, so Q18 represents it exactly. -/
abbrev unit := 262144
abbrev Phase := Fin unit
private def sourceStep := 20000 * 16384 / 44100
def step := sourceStep * 44100 * 16 / sampleRate

/-- In the retail run the first video scan is 2,212 source pairs past
    the DMA origin. The player and the buffer schedule share this point. -/
def firstScan : Instant .source := 2212

-- Measured capture cadence in tenths of a nanosecond. The mixer advances
-- once per guest millisecond, with both rate conversions in Q14.
private def scanPeriod := 142680645
private def pairsPerMs := (44100 * 16384 / 1000) * sourceStep
private def cell := 32

/-- Estimate the first cell of a buffer refill. The phase of the guest
    timer (80 µs) and queued sound (7.46 ms) come from the recording.
    Quantize the timer before rounding up to a whole DMA cell. -/
private def refill (frame : Nat) : Instant .source :=
  let ms := (frame * scanPeriod + 800000) / 10000000
  let scale := 1000 * 16384^2
  let pairs := firstScan.val * scale + (ms * 1000 + 7460) * pairsPerMs
  ⟨cell * ((pairs + cell*scale - 1) / (cell*scale))⟩

def refillAtOrAfter (t : Instant .source) : Instant .source :=
  let frame := (t.since firstScan).val * 10000000 * 16384^2 / (scanPeriod * pairsPerMs)
  let here := refill frame
  if t.val ≤ here.val then here else refill (frame+1)

/-- The two-byte guard usually pushes events on the edge into the next
    64-byte cell. At a refill the first cell already sees the new event. -/
def sourceAt (bytes : Instant .dma) : Instant .source :=
  let boundary : Instant .source := ⟨cell * ((bytes.val + 1) / 64)⟩
  if (bytes.val + 1) % 64 < 2 && refillAtOrAfter boundary == boundary then boundary
  else boundary + (⟨cell⟩ : Duration .source)

def outputAt (pairs : Instant .source) : Instant .output :=
  ⟨pairs.val * unit / step⟩

/-- Seeking and streaming use the same fractional clock. -/
def advance (phase : Phase) (count : Duration .output) : Duration .source × Phase :=
  let pos := phase.val + step * count.val
  (⟨pos / unit⟩, Fin.ofNat unit pos)

def position (samples : Instant .output) : Instant .source × Phase :=
  let (elapsed, phase) := advance 0 (samples.since 0)
  (⟨elapsed.val⟩, phase)

/-- Skipping any output interval lands on the same pair and fractional
    phase as streaming through it, including across block boundaries. -/
theorem position_add (t : Instant .output) (span : Duration .output) :
    position (t + span) =
      let (pairs, phase) := position t
      let (extra, next) := advance phase span
      (pairs + extra, next) := by
  have phase : (0 : Phase).val = 0 := rfl
  have rate : step = 109221 := by decide
  refine Prod.ext (congrArg (Instant.mk (clock := .source)) ?_) (Fin.ext ?_) <;>
    simp only [position, advance, Instant.since, Instant.val_add, phase, Instant.val_zero,
      Fin.val_ofNat, Nat.zero_add, Nat.sub_zero, unit, rate] <;> omega

/-- Use the same rate for beat-synchronous effects. Keep the ratio
    intact until the final division, even between output samples. -/
private def numerator := step * sampleRate * 1000
private def denominator := unit * milliHz

/-- Whole source pairs consumed in a given number of refreshes. -/
def elapsed (span : Duration .video) : Duration .source :=
  ⟨span.val * numerator / denominator⟩

/-- First refresh by which the requested pairs have played. -/
def refreshes (pairs : Duration .source) : Duration .video :=
  ⟨(pairs.val * denominator + numerator - 1) / numerator⟩

theorem refreshes_le (pairs : Duration .source) (span : Duration .video) :
    (refreshes pairs).val ≤ span.val ↔ pairs.val ≤ (elapsed span).val := by
  have h : 0 < numerator := by decide
  simp only [refreshes, elapsed, Nat.div_le_iff_le_mul h,
    Nat.le_div_iff_mul_le (show 0 < denominator by decide), Nat.add_sub_assoc h,
    Nat.add_le_add_iff_right]

end DMA
end Second.Audio
