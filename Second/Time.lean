import Second.Clock
import Second.Bytes

namespace Second

structure Stereo where
  left : Int16
  right : Int16
  deriving BEq

/-- The tick index distinguishes blocks even when their lengths happen to match. -/
structure Block (tick : Nat) where
  values : Vector Stereo (samplesIn ⟨tick⟩).val

def Block.size (_ : Block tick) := (samplesIn ⟨tick⟩).val
def Block.toArray (b : Block tick) := b.values.toArray

private def stereoBytes (s : Stereo) : Vector UInt8 4 :=
  let l := s.left.toUInt16
  let r := s.right.toUInt16
  #v[l.toUInt8, (l >>> 8).toUInt8, r.toUInt8, (r >>> 8).toUInt8]

def Block.pcm (b : Block tick) : Bytes ((samplesIn ⟨tick⟩).val * 4) :=
  let bytes := (b.values.map stereoBytes).flatten
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

def pcmBytes (block : Block tick) := block.pcm.data

/-- The counts include only frames accepted by the interpreter. -/
structure Progress (first now : Nat) where
  frames : Duration .video
  samples : Duration .output
  frameEnd : first + frames.val = now
  sampleEnd : (sampleAt ⟨first⟩).val + samples.val = (sampleAt ⟨now⟩).val

def Progress.start (t : Nat) : Progress t t := ⟨0, 0, rfl, rfl⟩

def Progress.advance (p : Progress first t) (_ : Block t) : Progress first (t+1) :=
  ⟨p.frames + 1, p.samples + samplesIn ⟨t⟩,
    by change first + (p.frames.val + 1) = _; rw [← Nat.add_assoc, p.frameEnd],
    by
      change (sampleAt ⟨first⟩).val + (p.samples.val + (samplesIn ⟨t⟩).val) = _
      rw [← Nat.add_assoc, p.sampleEnd]
      exact congrArg Instant.val (sampleAt_next ⟨t⟩)⟩

/-- Both interpreters return this evidence on completion, even for an
    excerpt starting between two tracker events. -/
theorem Progress.counts (p : Progress first stop) :
    p.frames.val = stop - first ∧ p.samples = samplesBetween ⟨first⟩ ⟨stop⟩ := by
  have := p.frameEnd
  have := p.sampleEnd
  refine ⟨by omega, Duration.ext ?_⟩
  simp only [samplesBetween, Instant.since]
  omega

end Second
