namespace Second

inductive Kind where
  | pixel | shade | sample | amplitude | scalar | texture | world | angle | velocity

/-- A stored value in units `u` with `frac` fractional bits. -/
structure Fixed (u : Kind) (frac : Nat) (α : Type := Int) where
  private mk ::
  private raw : α
  deriving BEq

abbrev MachineFixed (u : Kind) (bits frac : Nat) := Fixed u frac (BitVec bits)

abbrev Pixel       := Fixed .pixel 16 Int64
abbrev Shade       := Fixed .shade 8 Int64
abbrev Coefficient := Fixed .scalar 14 Int64
abbrev Playhead    := Fixed .sample 16 Nat
abbrev Angle       := Fixed .angle 10 Int  -- one turn is 1024 steps

/-- Arithmetic shifts for signed carriers and logical shifts for unsigned ones. -/
class Binary (α : Type) where
  private mk ::
  width : Option Nat
  right : α → Nat → α
  decode : α → Int
  private encode : Int → α

instance : Binary Int := ⟨none, Int.shiftRight, id, id⟩
instance : Binary Nat := ⟨none, Nat.shiftRight, Int.ofNat, Int.toNat⟩
instance : Binary Int8 := ⟨some 8, fun x n => x >>> n.toInt8, Int8.toInt, Int.toInt8⟩
instance : Binary Int16 := ⟨some 16, fun x n => x >>> n.toInt16, Int16.toInt, Int.toInt16⟩
instance : Binary Int32 := ⟨some 32, fun x n => x >>> n.toInt32, Int32.toInt, Int.toInt32⟩
instance : Binary Int64 := ⟨some 64, fun x n => x >>> n.toInt64, Int64.toInt, Int.toInt64⟩
instance : Binary UInt8 := ⟨some 8, fun x n => x >>> n.toUInt8, (·.toNat), (·.toNat.toUInt8)⟩
instance : Binary UInt16 := ⟨some 16, fun x n => x >>> n.toUInt16, (·.toNat), (·.toNat.toUInt16)⟩
instance : Binary UInt32 := ⟨some 32, fun x n => x >>> n.toUInt32, (·.toNat), (·.toNat.toUInt32)⟩
instance : Binary UInt64 := ⟨some 64, fun x n => x >>> n.toUInt64, (·.toNat), (·.toNat.toUInt64)⟩
instance : Binary (BitVec bits) :=
  ⟨some bits, BitVec.sshiftRight, BitVec.toInt, BitVec.ofInt bits⟩

abbrev ShiftFits (α : Type) [Binary α] (n : Nat) : Prop :=
  n < (Binary.width (α := α)).getD (n + 1)

abbrev Fits (α : Type) [Binary α] (n : Int) : Prop :=
  Binary.decode (Binary.encode n : α) = n

namespace Fixed

/-- A literal specifies the numerator. The default check rejects out-of-range values. -/
@[inline] def literal [Binary α] (n : Int) (_fits : Fits α n := by first | rfl | decide) :
    Fixed u f α := ⟨Binary.encode n⟩

/-- Only integral quantities can leave the fixed-point API directly. -/
@[inline] def whole (x : Fixed u 0 α) : α := x.raw

@[inline] def ofWhole (n : α) : Fixed u 0 α := ⟨n⟩

/-- VISU stores a signed word or dword after selected operations.
    Preserve the binary point when the register discards high bits. -/
@[inline] def wrapWord (v : Fixed u f) : Fixed u f := ⟨v.raw.toInt16.toInt⟩
@[inline] def wrapDword (v : Fixed u f) : Fixed u f := ⟨v.raw.toInt32.toInt⟩

/-- Euclidean decomposition with a nonnegative fractional remainder. -/
def split [Binary α] (x : Fixed u f α) : Int × Fin (2^f) :=
  let n := Binary.decode x.raw
  let d : Int := 2^f
  have pos : 0 < d := Int.pow_pos (by decide)
  have lt := Int.emod_lt_of_pos n pos
  have same : d = ((2^f : Nat) : Int) := by simp [d]
  (n / d, ⟨(n % d).toNat, by omega⟩)

def ofSteps (steps : Int) : Angle := ⟨steps⟩

def phase (a : Angle) : Fin 1024 := Fin.ofNat 1024 (a.raw % 1024).toNat

-- Ordinary arithmetic keeps the semantics of Int and Nat. Machine
-- carriers require a proof that the mathematical result fits.
instance : Add (Fixed u f Int) := ⟨fun x y => ⟨x.raw + y.raw⟩⟩
instance : Add (Fixed u f Nat) := ⟨fun x y => ⟨x.raw + y.raw⟩⟩
instance : Sub (Fixed u f Int) := ⟨fun x y => ⟨x.raw - y.raw⟩⟩
instance : Sub (Fixed u f Nat) := ⟨fun x y => ⟨x.raw - y.raw⟩⟩
instance : Neg (Fixed u f Int) := ⟨fun x => ⟨-x.raw⟩⟩
instance [Mod α] : Mod (Fixed u f α) := ⟨fun x y => ⟨x.raw % y.raw⟩⟩
instance [LT α] : LT (Fixed u f α) := ⟨fun x y => x.raw < y.raw⟩
instance [LT α] [DecidableLT α] : DecidableLT (Fixed u f α) :=
  fun x y => inferInstanceAs (Decidable (x.raw < y.raw))

/-- Use an exact sum when both inputs and the result share a storage type. -/
abbrev SumFits [Binary α] (x y : Fixed u f α) : Prop :=
  Fits α (Binary.decode x.raw + Binary.decode y.raw)

@[inline] def addExact [Binary α] (x y : Fixed u f α)
    (h : x.SumFits y := by first | rfl | decide +kernel) : Fixed u f α :=
  .literal _ h

/-- Subtract in Int so only the final difference must fit. In particular,
    a signed minimum can be subtracted from itself. -/
abbrev DiffFits [Binary α] (x y : Fixed u f α) : Prop :=
  Fits α (Binary.decode x.raw - Binary.decode y.raw)

@[inline] def subExact [Binary α] (x y : Fixed u f α)
    (h : x.DiffFits y := by first | rfl | decide +kernel) : Fixed u f α :=
  .literal _ h

abbrev NegFits [Binary α] (x : Fixed u f α) : Prop :=
  Fits α (-Binary.decode x.raw)

@[inline] def negExact [Binary α] (x : Fixed u f α)
    (h : x.NegFits := by first | rfl | decide +kernel) : Fixed u f α :=
  .literal _ h

private theorem decode_negExact [Binary α] (y : Fixed u f α) (h : y.NegFits) :
    Binary.decode (y.negExact h).raw = -Binary.decode y.raw := h

/-- Subtracting a representable negation has exactly the range check of addition. -/
theorem diffFits_negExact [Binary α] (x y : Fixed u f α) (h : y.NegFits) :
    x.DiffFits (y.negExact h) ↔ x.SumFits y := by
  unfold DiffFits SumFits
  rw [decode_negExact, Int.sub_neg]

theorem subExact_negExact [Binary α] (x y : Fixed u f α) (h : y.NegFits) (sum : x.SumFits y) :
    x.subExact (y.negExact h) ((diffFits_negExact x y h).mpr sum) = x.addExact y sum := by
  simp only [subExact, addExact, decode_negExact, Int.sub_neg]

/-- The product is computed in Int. For runtime operands, BoundedFixed.scale
    supplies an interval for the entire computation before choosing storage. -/
@[inline] def scale [Binary α] (x : Fixed u f α) (k : Fixed .scalar g α)
    (_fits : Fits α (Binary.decode x.raw * Binary.decode k.raw) := by first | rfl | decide) :
    Fixed u (f+g) α := literal _ _fits

@[inline] def down [Binary α] (x : Fixed u f α) (target : Nat)
    (_h : target ≤ f := by omega) (_w : ShiftFits α (f-target) := by decide) :
    Fixed u target α := ⟨Binary.right x.raw (f-target)⟩

/-- Signed division truncates toward zero. `down` rounds toward negative infinity. -/
@[inline] def trunc (x : Fixed u f Int64) (_h : f < 63 := by decide) : Fixed u 0 Int64 :=
  ⟨x.raw / (1 <<< f.toInt64)⟩

/-- Wrap the full Q16 position, preserving the fraction across any number
    of turns. A loop start in `Fin length` makes its period positive. -/
@[inline] def wrapLoop (x : Playhead) (start : Fin length) :
    { p : Playhead // start.val ≤ (p.down 0).whole ∧ (p.down 0).whole < length } :=
  let first := start.val * 65536
  let period := (length - start.val) * 65536
  let phase := (x.raw - first) % period
  ⟨⟨first + phase⟩, by
    change start.val ≤ (first + phase) >>> 16 ∧ (first + phase) >>> 16 < length
    rw [Nat.shiftRight_eq_div_pow]
    have : phase < period := Nat.mod_lt _ (by omega)
    omega⟩

private def loopPosition (x : Playhead) (start : Fin length) :
    {p : Playhead // (p.down 0).whole < length} :=
  if h : (x.down 0).whole < length then ⟨x,h⟩
  else
    let wrapped := x.wrapLoop start
    ⟨wrapped.val,wrapped.property.2⟩

abbrev Positions (length limit : Nat) :=
  Σ count : Fin (limit+1), Fin count.val → {p : Playhead // (p.down 0).whole < length}

/-- Positions visited before a release or the end of a one-shot. A loop
    is folded only when reading a sample. The next cursor may be one
    stride beyond the last read, even when the instrument changes. -/
def positions (x step : Playhead) (loopAt : Option (Fin length)) (limit : Nat) :
    Positions length limit :=
  if moving : 0 < step.raw then
    match loopAt with
    | some start =>
      ⟨Fin.last limit, fun i => loopPosition ⟨x.raw + i.val * step.raw⟩ start⟩
    | none =>
      let available := (length * 65536 + (step.raw-1) - x.raw) / step.raw
      ⟨⟨min limit available, Nat.lt_succ_of_le (Nat.min_le_left ..)⟩, fun i =>
        ⟨⟨x.raw + i.val * step.raw⟩, by
          have bound : i.val < available := (Nat.lt_min.mp i.isLt).2
          have := (Nat.lt_div_iff_mul_lt moving).mp bound
          change (x.raw + i.val * step.raw) >>> 16 < length
          rw [Nat.shiftRight_eq_div_pow]
          apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^16)).2
          omega⟩⟩
  else ⟨0, Fin.elim0⟩

/-- Leave the cursor one stride past the final read, without wrapping it
    into a loop that may no longer be active at the next tracker event. -/
@[inline] def afterLast (x step : Playhead) (path : Positions length limit) : Playhead :=
  if h : 0 < path.1.val then (path.2 ⟨path.1.val-1, by omega⟩).val + step else x

def cursorAfter (x step : Playhead) (loopAt : Option (Fin length)) (n : Nat) : Playhead :=
  x.afterLast step (x.positions step loopAt n)

private theorem eq_of_raw {x y : Playhead} (h : x.raw = y.raw) : x = y :=
  congrArg (Fixed.mk (u := .sample) (frac := 16)) h

private theorem loopPosition_raw (x : Playhead) (start : Fin length)
    (h : start.val * 65536 ≤ x.raw) :
    (x.loopPosition start).val.raw =
      start.val * 65536 + (x.raw - start.val * 65536) % ((length - start.val) * 65536) := by
  unfold loopPosition
  split
  · rename_i inside
    change x.raw >>> 16 < length at inside
    rw [Nat.shiftRight_eq_div_pow] at inside
    rw [Nat.mod_eq_of_lt (by omega)]
    exact (Nat.add_sub_of_le h).symm
  · rfl

-- Folding the loop at the split or only at the last read gives the same phase.
private theorem loopPosition_add (x : Playhead) (start : Fin length) (d : Nat) :
    (loopPosition ⟨(x.loopPosition start).val.raw + d⟩ start).val =
      (loopPosition ⟨x.raw + d⟩ start).val := by
  by_cases h : start.val * 65536 ≤ x.raw
  · apply eq_of_raw
    rw [loopPosition_raw x start h, loopPosition_raw _ start (by dsimp; omega),
        loopPosition_raw _ start (by dsimp; omega)]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_add_comm h, Nat.mod_add_mod]
  · have inside : (x.down 0).whole < length := by
      change x.raw >>> 16 < length
      rw [Nat.shiftRight_eq_div_pow]
      omega
    simp [loopPosition, inside]

private theorem cursorAfter_oneShot (x step : Playhead) (length n : Nat)
    (moving : 0 < step.raw) :
    (x.cursorAfter step (none : Option (Fin length)) n).raw =
      x.raw + min n ((length * 65536 + (step.raw-1) - x.raw) / step.raw) * step.raw := by
  unfold cursorAfter
  rw [positions, dite_eq_left moving]
  dsimp only [afterLast]
  split
  · rename_i h
    change x.raw + (_ - 1) * step.raw + step.raw = _
    rw [Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  · rename_i h
    rw [show min n ((length * 65536 + (step.raw-1) - x.raw) / step.raw) = 0 from
          Nat.eq_zero_of_not_pos h, Nat.zero_mul, Nat.add_zero]

private theorem cursorAfter_loop (x step : Playhead) (start : Fin length) (n : Nat)
    (moving : 0 < step.raw) :
    (x.cursorAfter step (some start) (n+1)).raw =
      (loopPosition ⟨x.raw + n * step.raw⟩ start).val.raw + step.raw := by
  unfold cursorAfter
  rw [positions, dite_eq_left moving]
  rfl

theorem cursorAfter_zero (x step : Playhead) (loopAt : Option (Fin length)) :
    x.cursorAfter step loopAt 0 = x := by
  unfold cursorAfter afterLast
  split
  · omega
  · rfl

/-- Splitting a run of source pairs preserves the exact Q16 cursor. -/
theorem cursorAfter_add (x step : Playhead) (loopAt : Option (Fin length)) (a b : Nat) :
    (x.cursorAfter step loopAt a).cursorAfter step loopAt b =
      x.cursorAfter step loopAt (a+b) := by
  by_cases moving : 0 < step.raw
  · cases loopAt with
    | none =>
      apply eq_of_raw
      simp only [cursorAfter_oneShot _ step _ _ moving]
      rw [Nat.sub_add_eq, Nat.mul_comm (min a ..), Nat.sub_mul_div, Nat.mul_comm step.raw,
        Nat.add_assoc, ← Nat.add_mul]
      congr 2
      omega
    | some start =>
      cases a with
      | zero => simp [cursorAfter_zero]
      | succ a =>
        cases b with
        | zero => simp [cursorAfter_zero]
        | succ b =>
          apply eq_of_raw
          simp only [Nat.add_succ, cursorAfter_loop _ step start _ moving, Nat.add_mul,
            Nat.succ_mul, Nat.add_assoc, loopPosition_add]
  · simp [cursorAfter, afterLast, positions, moving]

/-- Reading pair `i` of a bounded path is equivalent to advancing to
    that pair and reading once. Both paths use the fallback after the end. -/
theorem positions_read (x step : Playhead) (loopAt : Option (Fin length)) (n i : Nat)
    (read : {p : Playhead // (p.down 0).whole < length} → α) (silent : α) :
    let path := x.positions step loopAt n
    let next := (x.cursorAfter step loopAt (min i n)).positions step loopAt (min 1 (n-i))
    (if h : i < path.1.val then read (path.2 ⟨i,h⟩) else silent) =
      if h : 0 < next.1.val then read (next.2 ⟨0,h⟩) else silent := by
  by_cases moving : 0 < step.raw
  · dsimp only
    rw [positions, dite_eq_left moving, positions, dite_eq_left moving]
    cases loopAt with
    | none =>
      simp only [cursorAfter_oneShot _ step _ _ moving]
      split <;> split <;> rename_i left right
      all_goals
        simp only [Nat.sub_add_eq, Nat.mul_comm (min (min i n) ..), Nat.sub_mul_div] at right
      · apply congrArg read
        apply Subtype.ext
        apply eq_of_raw
        simp only [Nat.zero_mul, Nat.add_zero]
        congr 2
        omega
      · omega
      · omega
      · rfl
    | some start =>
      simp only [Fin.val_last, Nat.zero_mul, Nat.add_zero]
      split <;> split
      · rename_i h _
        rw [Nat.min_eq_left (Nat.le_of_lt h)]
        apply congrArg read
        apply Subtype.ext
        cases i with
        | zero => simp [cursorAfter_zero]
        | succ i =>
          simp only [cursorAfter_loop _ step start _ moving, Nat.succ_mul, ← Nat.add_assoc,
            loopPosition_add]
      · omega
      · omega
      · rfl
  · simp [positions, moving]

end Fixed

/-- An exact value, with a closed interval for its numerator. Bounds and
    evidence are erased, leaving a single mathematical integer. -/
structure BoundedFixed (u : Kind) (frac : Nat) (lo hi : Int) where
  private mk ::
  private raw : Int
  private lower : lo ≤ raw
  private upper : raw ≤ hi

namespace BoundedFixed

@[inline] def ofScaled (n : Int) (lower : lo ≤ n := by omega) (upper : n ≤ hi := by omega) :
    BoundedFixed u f lo hi := ⟨n, lower, upper⟩

def ofScaled? (n : Int) : Option (BoundedFixed u f lo hi) :=
  if h : lo ≤ n ∧ n ≤ hi then some ⟨n, h.1, h.2⟩ else none

@[inline] def constant (n : Int) : BoundedFixed u f n n := ⟨n, Int.le_refl _, Int.le_refl _⟩

@[inline] def ofFin (v : Fin n) : BoundedFixed u f 0 (n-1 : Int) :=
  ⟨v.val, by omega, by omega⟩

@[inline] def ofInt16 (x : Int16) : BoundedFixed u f (-32768) 32767 :=
  ⟨x.toInt, x.le_toInt, by have := x.toInt_lt; omega⟩

@[inline] def whole (x : BoundedFixed u 0 lo hi) : Int := x.raw

instance : LT (BoundedFixed u f lo hi) := ⟨fun x y => x.raw < y.raw⟩
instance : DecidableLT (BoundedFixed u f lo hi) :=
  fun x y => inferInstanceAs (Decidable (x.raw < y.raw))

@[inline] def widen (x : BoundedFixed u f a b) (lo hi : Int)
    (l : lo ≤ a := by decide) (h : b ≤ hi := by decide) : BoundedFixed u f lo hi :=
  ⟨x.raw, Int.le_trans l x.lower, Int.le_trans x.upper h⟩

@[inline] def clip (x : BoundedFixed u f a b) (lo hi : Int) (h : lo ≤ hi := by decide) :
    BoundedFixed u f lo hi :=
  ⟨max lo (min hi x.raw), Int.le_max_left _ _, Int.max_le.mpr ⟨h, Int.min_le_left _ _⟩⟩

@[inline] def neg (x : BoundedFixed u f a b) : BoundedFixed u f (-b) (-a) :=
  ⟨-x.raw, Int.neg_le_neg x.upper, Int.neg_le_neg x.lower⟩

@[inline] def abs (x : BoundedFixed u f lo hi) : BoundedFixed u f 0 (max (-lo) hi) :=
  ⟨max (-x.raw) x.raw, by omega, by have := x.lower; have := x.upper; omega⟩

/-- Integrating one tick changes only the unit. -/
@[inline] def displacement (v : BoundedFixed .velocity f lo hi) : BoundedFixed .world f lo hi :=
  ⟨v.raw, v.lower, v.upper⟩

/-- The particle simulation stores the height as a signed word after each move. -/
@[inline] def wrap16 (x : BoundedFixed u f lo hi) : BoundedFixed u f (-32768) 32767 :=
  .ofScaled ((x.raw + 32768) % 65536 - 32768)

@[inline] def add (x : BoundedFixed u f a b) (y : BoundedFixed u f c d) :
    BoundedFixed u f (a+c) (b+d) :=
  ⟨x.raw + y.raw, Int.add_le_add x.lower y.lower, Int.add_le_add x.upper y.upper⟩

@[inline] def sub (x : BoundedFixed u f a b) (y : BoundedFixed u f c d) :
    BoundedFixed u f (a-d) (b-c) :=
  ⟨x.raw - y.raw, Int.sub_le_sub x.lower y.upper, Int.sub_le_sub x.upper y.lower⟩

def productLo (a b c d : Int) := min (min (a*c) (a*d)) (min (b*c) (b*d))
def productHi (a b c d : Int) := max (max (a*c) (a*d)) (max (b*c) (b*d))

private theorem endpoints {lo x hi : Int} (l : lo ≤ x) (h : x ≤ hi) (k : Int) :
    min (lo*k) (hi*k) ≤ x*k ∧ x*k ≤ max (lo*k) (hi*k) := by
  rcases Int.le_total 0 k with hk | hk
  · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_right l hk),
           Int.le_trans (Int.mul_le_mul_of_nonneg_right h hk) (Int.le_max_right _ _)⟩
  · exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_right h hk),
           Int.le_trans (Int.mul_le_mul_of_nonpos_right l hk) (Int.le_max_left _ _)⟩

/-- Both factors can cross zero, so either endpoint can supply an extremum. -/
@[inline] def scale (x : BoundedFixed u f a b) (k : BoundedFixed .scalar g c d) :
    BoundedFixed u (f+g) (productLo a b c d) (productHi a b c d) := by
  have mid := endpoints x.lower x.upper k.raw
  have left := endpoints k.lower k.upper a
  have right := endpoints k.lower k.upper b
  simp only [Int.mul_comm _ a] at left
  simp only [Int.mul_comm _ b] at right
  refine ⟨x.raw * k.raw, ?_, ?_⟩
  · exact Int.le_trans (Int.le_min.mpr
      ⟨Int.le_trans (Int.min_le_left _ _) left.1, Int.le_trans (Int.min_le_right _ _) right.1⟩) mid.1
  · exact Int.le_trans mid.2 (Int.max_le.mpr
      ⟨Int.le_trans left.2 (Int.le_max_left _ _), Int.le_trans right.2 (Int.le_max_right _ _)⟩)

@[inline] def up (x : BoundedFixed u f lo hi) (target : Nat)
    (_h : f ≤ target := by omega) :
    BoundedFixed u target (lo * 2^(target-f)) (hi * 2^(target-f)) :=
  have pos : (0 : Int) ≤ 2^(target-f) := Int.pow_nonneg (by decide)
  ⟨x.raw * 2^(target-f), Int.mul_le_mul_of_nonneg_right x.lower pos,
   Int.mul_le_mul_of_nonneg_right x.upper pos⟩

@[inline] def down (x : BoundedFixed u f lo hi) (target : Nat)
    (_h : target ≤ f := by omega) :
    BoundedFixed u target (lo / 2^(f-target)) (hi / 2^(f-target)) :=
  have pos : (0 : Int) < 2^(f-target) := Int.pow_pos (by decide)
  ⟨x.raw / 2^(f-target), Int.ediv_le_ediv pos x.lower, Int.ediv_le_ediv pos x.upper⟩

@[inline] def trunc (x : BoundedFixed u f lo hi) :
    BoundedFixed u 0 (lo.tdiv (2^f)) (hi.tdiv (2^f)) :=
  have pos : (0 : Int) < 2^f := Int.pow_pos (by decide)
  ⟨x.raw.tdiv (2^f), Int.tdiv_le_tdiv pos x.lower, Int.tdiv_le_tdiv pos x.upper⟩

/-- Divide by a positive integer scale, keeping the unit and binary point.
    The register division rounds negative quotients toward zero. -/
@[inline] def divBy (x : BoundedFixed u f lo hi) (d : Int) (pos : 0 < d := by decide) :
    BoundedFixed u f (lo.tdiv d) (hi.tdiv d) :=
  ⟨x.raw.tdiv d, Int.tdiv_le_tdiv pos x.lower, Int.tdiv_le_tdiv pos x.upper⟩

/-- Divide like units. The magnitude cannot exceed the aligned numerator. -/
@[inline] def ratio (x : BoundedFixed u f lo hi) (y : BoundedFixed u g c d) (target : Nat)
    (h : f ≤ target + g := by omega) (_nonzero : 0 < c ∨ d < 0 := by decide) :
    BoundedFixed .scalar target (min (lo*2^(target+g-f)) (-(hi*2^(target+g-f))))
      (max (-(lo*2^(target+g-f))) (hi*2^(target+g-f))) := by
  let n := x.up (target+g) h
  have limit : (n.raw.tdiv y.raw).natAbs ≤ n.raw.natAbs := by
    rw [Int.natAbs_tdiv]
    exact Nat.div_le_self _ _
  have := n.lower
  have := n.upper
  exact ⟨n.raw.tdiv y.raw, by omega, by omega⟩

-- Require the whole interval to fit, then use the carrier's round-trip
-- theorem to show that storing this particular numerator preserves it.
@[inline] def toInt8 (x : BoundedFixed u f lo hi)
    (l : -(2^7 : Int) ≤ lo := by decide) (h : hi < (2^7 : Int) := by decide) :
    Fixed u f Int8 :=
  .literal x.raw (Int8.toInt_ofInt_of_le (Int.le_trans l x.lower) (Int.lt_of_le_of_lt x.upper h))

@[inline] def toInt16 (x : BoundedFixed u f lo hi)
    (l : -(2^15 : Int) ≤ lo := by decide) (h : hi < (2^15 : Int) := by decide) :
    Fixed u f Int16 :=
  .literal x.raw (Int16.toInt_ofInt_of_le (Int.le_trans l x.lower) (Int.lt_of_le_of_lt x.upper h))

@[inline] def toInt32 (x : BoundedFixed u f lo hi)
    (l : -(2^31 : Int) ≤ lo := by decide) (h : hi < (2^31 : Int) := by decide) :
    Fixed u f Int32 :=
  .literal x.raw (Int32.toInt_ofInt_of_le (Int.le_trans l x.lower) (Int.lt_of_le_of_lt x.upper h))

@[inline] def toInt64 (x : BoundedFixed u f lo hi)
    (l : -(2^63 : Int) ≤ lo := by decide) (h : hi < (2^63 : Int) := by decide) :
    Fixed u f Int64 :=
  .literal x.raw (Int64.toInt_ofInt_of_le (Int.le_trans l x.lower) (Int.lt_of_le_of_lt x.upper h))

@[inline] def toNat (x : BoundedFixed u f lo hi) (l : 0 ≤ lo := by decide) :
    Fixed u f Nat :=
  .literal x.raw (Int.toNat_of_nonneg (Int.le_trans l x.lower))

@[inline] def toUInt64 (x : BoundedFixed u f lo hi)
    (l : 0 ≤ lo := by decide) (h : hi < (2^64 : Int) := by decide) :
    Fixed u f UInt64 :=
  .literal x.raw (by
    change ((UInt64.ofNat x.raw.toNat).toNat : Int) = x.raw
    rw [UInt64.toNat_ofNat_of_lt' (by have := x.upper; unfold UInt64.size; omega)]
    exact Int.toNat_of_nonneg (Int.le_trans l x.lower))

@[inline] def toFin (x : BoundedFixed u 0 lo hi) (n : Nat)
    (_l : 0 ≤ lo := by decide) (_h : hi < n := by decide) : Fin n :=
  ⟨x.raw.toNat, by have := x.lower; have := x.upper; omega⟩

end BoundedFixed
end Second
