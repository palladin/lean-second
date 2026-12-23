namespace Second

/-- Each clock counts a different event. DMA counts bytes. Source and
    output count stereo pairs on either side of the resampler. -/
inductive Clock where
  | video | tracker | dma | source | output

structure Instant (clock : Clock) where
  val : Nat
  deriving BEq, DecidableEq

@[ext] structure Duration (clock : Clock) where
  val : Nat
  deriving BEq, DecidableEq

instance : OfNat (Instant c) n := ⟨⟨n⟩⟩
instance : OfNat (Duration c) n := ⟨⟨n⟩⟩
instance : ToString (Instant c) := ⟨fun t => toString t.val⟩
instance : ToString (Duration c) := ⟨fun d => toString d.val⟩

instance : Add (Duration c) := ⟨fun x y => ⟨x.val + y.val⟩⟩
@[simp] theorem Duration.val_add (a b : Duration c) : (a + b).val = a.val + b.val := rfl

instance : HAdd (Instant c) (Duration c) (Instant c) :=
  ⟨fun t d => ⟨t.val + d.val⟩⟩

@[simp] theorem Instant.val_add (t : Instant c) (d : Duration c) :
    (t + d).val = t.val + d.val := rfl
@[simp] theorem Instant.val_zero : (0 : Instant c).val = 0 := rfl

theorem Instant.add_assoc (t : Instant c) (a b : Duration c) : t + a + b = t + (a + b) :=
  congrArg (Instant.mk (clock := c)) (Nat.add_assoc t.val a.val b.val)

def Instant.next (t : Instant c) : Instant c := ⟨t.val+1⟩

/-- Elapsed time is zero until the origin has been reached. -/
def Instant.since (t origin : Instant c) : Duration c := ⟨t.val - origin.val⟩

/-- A repeating interval is always long enough to serve as a divisor. -/
structure Period (clock : Clock) extends Duration clock where
  positive : 0 < val

def Period.times (period : Period c) (n : Nat) : Duration c := ⟨period.val * n⟩

def Period.cycles (period : Period c) (span : Duration c) : Nat := span.val / period.val

def sampleRate := 48000
def milliHz := 70086

/-- Convert absolute endpoints before subtracting. A video refresh is a
    fractional number of output pairs, so rounding durations loses phase. -/
def sampleAt (tick : Instant .video) : Instant .output :=
  ⟨sampleRate * 1000 * tick.val / milliHz⟩

def samplesBetween (first stop : Instant .video) : Duration .output :=
  (sampleAt stop).since (sampleAt first)

def samplesIn (tick : Instant .video) : Duration .output :=
  samplesBetween tick tick.next

theorem sampleAt_mono {a b : Instant .video} (h : a.val ≤ b.val) :
    (sampleAt a).val ≤ (sampleAt b).val :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem samplesBetween_add {a b c : Instant .video} (ab : a.val ≤ b.val) (bc : b.val ≤ c.val) :
    samplesBetween a b + samplesBetween b c = samplesBetween a c := by
  have := sampleAt_mono ab
  have := sampleAt_mono bc
  apply Duration.ext
  simp only [samplesBetween, Instant.since, Duration.val_add]
  omega

theorem sampleAt_next (t : Instant .video) : sampleAt t + samplesIn t = sampleAt t.next :=
  congrArg (Instant.mk (clock := .output))
    (Nat.add_sub_of_le (sampleAt_mono (a := t) (b := t.next) (Nat.le_succ t.val)))

end Second
