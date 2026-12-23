import Second.Program

namespace Second.Headless

/-- Enabling capture guarantees a complete PCM buffer. Passing false stores no samples. -/
def Recording (capture : Bool) (samples : Nat) : Type :=
  match capture with
  | true => Bytes (samples * 4)
  | false => Unit

def Last : Nat → Type
  | 0 => Unit
  | _+1 => Frame

structure Report (capture : Bool) (first now : Nat) extends Progress first now where
  picture : Last frames.val
  audio : Recording capture samples.val
  peak : Nat

/-- Excerpts known to be nonempty always have a final picture. -/
def Report.last (r : Report capture first stop) (nonempty : first < stop := by first | decide +kernel | omega) : Frame :=
  let n := r.frames.val
  have pos : 0 < n := by have := r.frameEnd; unfold n; omega
  have next : r.frames.val = n-1+1 := by unfold n at *; omega
  show Last (n-1+1) from next ▸ r.picture

def Report.last? (r : Report capture first stop) : Option Frame :=
  if h : first < stop then some (r.last h) else none

def Report.pcm (r : Report capture first stop) (enabled : capture = true := by rfl) :
    Bytes (r.samples.val * 4) := by
  subst capture
  exact r.audio

private def empty (capture : Bool) : Recording capture 0 :=
  match capture with
  | true => (⟨.empty, rfl⟩ : Bytes 0)
  | false => ()

private def append (prior : Bytes (n * 4)) (block : Block tick) : Bytes ((n + block.size) * 4) :=
  let pcm := block.pcm
  ⟨prior.data ++ pcm.data, by rw [ByteArray.size_append, prior.size_eq, pcm.size_eq, Nat.add_mul]; rfl⟩

private def record (capture : Bool) (prior : Recording capture n) (block : Block tick) :
    Recording capture (n + block.size) := by
  cases capture
  · exact ()
  · exact append (n := n) prior block

/-- The capture length tracks the same progress as the video, including
    for excerpts whose first sample is in the middle of a tracker row. -/
def collect (capture : Bool) : Interpreter Id (Report capture first) where
  present report frame audio := do
    let mut peak := report.peak
    for s in audio.toArray do
      peak := max peak (max s.left.toInt.natAbs s.right.toInt.natAbs)
    return ⟨report.toProgress.advance audio, frame.image, record capture report.audio audio, peak⟩

def start (capture : Bool) (first : Nat) : Report capture first first :=
  ⟨Progress.start first, (), empty capture, 0⟩

def run (capture : Bool) (program : Program Unit first stop) : Report capture first stop :=
  (program.run (collect capture) (start capture first)).2

def ppm (f : Frame) : ByteArray :=
  s!"P6\n{f.width} {f.height}\n255\n".toUTF8 ++ f.rgb.data

def wav (recording : Bytes (samples * 4)) : ByteArray :=
  let pcm := recording.data
  let word (n : Nat) := ByteArray.mk #[n.toUInt8, (n / 256).toUInt8]
  let dword (n : Nat) := word n ++ word (n / 65536)
  "RIFF".toUTF8 ++ dword (pcm.size + 36) ++ "WAVEfmt ".toUTF8 ++ dword 16 ++
    word 1 ++ word 2 ++ dword sampleRate ++ dword (4*sampleRate) ++ word 4 ++ word 16 ++
    "data".toUTF8 ++ dword pcm.size ++ pcm

end Second.Headless
