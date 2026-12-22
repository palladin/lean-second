import Second.Bytes

namespace Second

def sampleRate := 48000
def milliHz := 70086

/-- Count stereo sample pairs from the start, rounding only the boundary. -/
def sampleAt (tick : Nat) := sampleRate * 1000 * tick / milliHz
def samplesBetween (first stop : Nat) := sampleAt stop - sampleAt first
def samplesIn (tick : Nat) := samplesBetween tick (tick+1)

theorem sampleAt_mono {a b : Nat} (h : a ≤ b) : sampleAt a ≤ sampleAt b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem samplesBetween_add {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    samplesBetween a b + samplesBetween b c = samplesBetween a c := by
  have := sampleAt_mono ab
  have := sampleAt_mono bc
  unfold samplesBetween
  omega

theorem sampleAt_next (t : Nat) : sampleAt t + samplesIn t = sampleAt (t+1) :=
  Nat.add_sub_of_le (sampleAt_mono (Nat.le_succ t))

structure Stereo where
  left : Int16
  right : Int16
  deriving BEq

/-- The tick index distinguishes blocks even when their lengths happen to match. -/
structure Block (tick : Nat) where
  values : Vector Stereo (samplesIn tick)

def Block.size (_ : Block tick) := samplesIn tick
def Block.toArray (b : Block tick) := b.values.toArray

private def stereoBytes (s : Stereo) : Vector UInt8 4 :=
  let l := s.left.toUInt16
  let r := s.right.toUInt16
  #v[l.toUInt8, (l >>> 8).toUInt8, r.toUInt8, (r >>> 8).toUInt8]

def Block.pcm (b : Block tick) : Bytes (samplesIn tick * 4) :=
  let bytes := (b.values.map stereoBytes).flatten
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

def pcmBytes (block : Block tick) := block.pcm.data

/-- The counts include only frames accepted by the interpreter. -/
structure Progress (first now : Nat) where
  frames : Nat
  samples : Nat
  frameEnd : first + frames = now
  sampleEnd : sampleAt first + samples = sampleAt now

def Progress.start (t : Nat) : Progress t t := ⟨0, 0, rfl, rfl⟩

def Progress.advance (p : Progress first t) (b : Block t) : Progress first (t+1) :=
  ⟨p.frames + 1, p.samples + b.size, by rw [← Nat.add_assoc, p.frameEnd],
    by rw [← Nat.add_assoc, p.sampleEnd]; exact sampleAt_next t⟩

/-- Both interpreters return this evidence on completion, even for an
    excerpt starting between two tracker events. -/
theorem Progress.counts (p : Progress first stop) :
    p.frames = stop - first ∧ p.samples = samplesBetween first stop := by
  have := p.frameEnd
  have := p.sampleEnd
  unfold samplesBetween
  omega

end Second
