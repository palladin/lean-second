import Second.Audio.Song
import Second.Trig
import Second.Audio.Mixer

namespace Second.Audio

-- Maximum step at period 1, in Q16 sample units.
abbrev Stride := BoundedFixed .sample 16 0 (14317056 * 65536 / (sampleRate : Int))

/-- Hxy remembers the speed and depth independently. Kxy uses the
    same oscillator while its own parameter controls the volume slide. -/
structure Vibrato where
  speed : Fin 16 := 0
  depth : Fin 16 := 0
  phase : Fin 64 := 0

private def Vibrato.configure (v : Vibrato) (param : UInt8) : Vibrato :=
  have := param.toNat_lt
  let speed : Fin 16 := ⟨param.toNat / 16, by omega⟩
  let depth : Fin 16 := ⟨param.toNat % 16, by omega⟩
  { v with speed := if speed == 0 then v.speed else speed
           depth := if depth == 0 then v.depth else depth }

private def Vibrato.advance (v : Vibrato) : Int × Vibrato :=
  -- The tracker peak is 255/256. At full positive deflection H81
  -- adds seven period units, while the negative peak subtracts eight.
  let wave := (Trig.sin (.ofSteps (16*v.phase.val))).clip (-255) 255
  let depth := BoundedFixed.constant (u := .scalar) (f := 0) (v.depth.val*8)
  let bend := ((wave.scale depth).down 0).whole
  (bend, { v with phase := v.phase + v.speed.castLE (by decide) })

structure Voice where
  sample : Option Sample := none
  cursor : Playhead := .literal 0
  volume : Fin 65 := 0
  note : Nat := 0
  period : Nat := 0
  bend : Int := 0
  target : Nat := 0
  slide : Nat := 0
  glide : Nat := 0
  vibrato : Vibrato := {}
  repeatParam : UInt8 := 0
  repeatAge : Nat := 0
  release : Option (Instant .source) := none
  stride : Stride := .ofScaled 0 (by decide) (by decide)

/-- All tracker state lives on the source clock. Only the output resampler
    needs to carry a fractional position between blocks. -/
structure Tracker where
  voices : Vector Voice 8 := .replicate _ {}
  beat : Instant .tracker := 0
  remaining : Duration .source := 0

structure Player extends Tracker where
  phase : DMA.Phase := 0

/-- Both voice rendering and stereo mixing fill bounded slices of a vector. -/
@[inline] private def write (out : Vector α total) (offset : Nat) (fits : offset + n ≤ total)
    (f : Fin n → α) : Vector α total := Id.run do
  let mut result := out
  for h : i in [:n] do
    result := result.set (offset+i) (f ⟨i,h.upper⟩) (by have : i < n := h.upper; omega)
  return result

private theorem get_write (out : Vector α total) (offset : Nat) (fits : offset + n ≤ total)
    (f : Fin n → α) (j : Fin total) :
    (write out offset fits f)[j.val] =
      if h : offset ≤ j.val ∧ j.val < offset + n then f ⟨j.val-offset,by omega⟩
      else out[j.val] := by
  suffices ∀ (k i : Nat) (size : i+k = n) (buf : Vector α total),
      (Id.run <| forIn' (m := Id) (List.range' i k) buf fun t ht acc =>
        have bound : t < n := by obtain ⟨_,_,_⟩ := List.mem_range'.mp ht; omega
        ForInStep.yield (acc.set (offset+t) (f ⟨t,bound⟩) (by omega)))[j.val] =
        if h : offset+i ≤ j.val ∧ j.val < offset+n then f ⟨j.val-offset,by omega⟩
        else buf[j.val] by
    simpa only [write, Id.run, bind, pure, Std.Legacy.Range.forIn'_eq_forIn'_range',
      Std.Legacy.Range.size, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] using
      this n 0 (Nat.zero_add _) out
  intro k
  induction k with
  | zero =>
    intro i size buf
    simp only [List.range'_zero, List.forIn'_nil]
    rw [dite_eq_right (by omega)]
    rfl
  | succ k ih =>
    intro i size buf
    simp only [List.range'_succ, List.forIn'_cons, bind]
    rw [ih (i+1) (by omega)]
    split <;> split
    · rfl
    · omega
    · have atIndex : j.val = offset+i := by omega
      simp only [Vector.getElem_set, atIndex, ↓reduceIte, Nat.add_sub_cancel_left]
    · simp only [Vector.getElem_set, ite_eq_right (show offset+i ≠ j.val by omega)]

namespace Voice

private def atSample (index : Nat) : Playhead :=
  let position := BoundedFixed.constant (u := .sample) (f := 0) index
  (position.up 16).toNat (by omega)

private def periods : Vector Nat 12 :=
  #v[27392, 25856, 24384, 23040, 21696, 20480, 19328, 18240, 17216, 16256, 15360, 14512]

private def tuned (note rate : Nat) : Nat :=
  let period := periods.get ⟨note % 12, by omega⟩
  min 32767 ((period >>> (note/12)) * 8363 / rate)

private def trigger (v : Voice) (event : Cell) : Voice :=
  let sample := event.sample.or v.sample
  let volume := (event.volume.or (event.sample.map (·.snd.volume))).getD v.volume
  let base := { v with sample, volume }
  match event.key, sample with
  | .cut, _ => { base with period := 0, target := 0, volume := 0, release := none }
  | .play octave tone, some ⟨length, s⟩ =>
    let note := 12*octave + tone.val
    let period := tuned note s.c4Rate.val
    let play (start : Fin length) :=
      { base with cursor := atSample start.val, note, period, target := period, bend := 0,
                  vibrato.phase := 0, repeatAge := 0, release := none }
    let first : Fin length := ⟨0,s.nonempty⟩
    match event.effect with
    | .glide _ =>
      -- Portamento starts at the audible period, including the last
      -- vibrato bend. The sample continues as the oscillator resets.
      if v.period > 0 then
        { base with period := ((v.period : Int) + v.bend).toNat, target := period, vibrato.phase := 0 }
      else play first
    | .offset start =>
      -- A start past the sample end cuts the voice. Only playback
      -- that started inside the clip can wrap around its loop.
      if h : start < length then play ⟨start,h⟩
      else { base with period := 0, target := 0, volume := 0, release := none }
    | _ => play first
  | _, _ => base

private def approach (fromPitch target amount : Nat) :=
  if fromPitch < target then min target (fromPitch + amount)
  else max target (fromPitch - amount)

/-- Fine slides change the first tick only. A new note can fade in
    from zero. A slide alone cannot restart a silent DMA voice. -/
private def volumeStep (volume : Fin 65) (param tick : Nat) (timing : Timing) (key : Key) : Fin 65 :=
  let up := param/16
  let down := param%16
  let value := if down == 15 && up > 0 then volume.val + (if tick == 0 then up else 0)
    else if up == 15 && down > 0 then volume.val - (if tick == 0 then down else 0)
    else if down > 0 then volume.val - down else volume.val + up
  match timing with
  | .dma _ =>
    let attack := tick == 0 && (key matches .play ..)
    if volume == 0 && !attack then 0 else ⟨min 63 value, by omega⟩
  | .continuous => ⟨min 64 value, by omega⟩

private def pitchStep (param tick : Nat) : Nat :=
  if param ≥ 224 then
    if tick == 0 then param%16 * (if param ≥ 240 then 4 else 1) else 0
  else if tick == 0 then 0 else param*4

/-- E/F update the driver's unsigned period word. Only the frequency
    conversion clamps it to 64–32767. Subsequent slides see the word. -/
private def slidePeriod (timing : Timing) (up : Bool) (period delta : Nat) : Nat :=
  match timing with
  | .dma _ =>
    let p := period.toUInt16
    let d := delta.toUInt16
    (if up then p-d else p+d).toNat
  | .continuous =>
    max 1 (min 32767 (if up then period - delta else period + delta))

/-- Qxy retriggers after y tracker ticks. The high nibble specifies
    the change in volume. Restarting preserves the fractional phase. -/
private def retrigger (v : Voice) (param : UInt8) : Voice :=
  let code := if param == 0 then v.repeatParam else param
  let interval := code.toNat % 16
  if interval == 0 || v.repeatAge < interval then
    { v with repeatParam := code, repeatAge := v.repeatAge + 1 }
  else
    let op := code.toNat / 16
    let level := v.volume.val
    let step := #v[0,1,2,4,8,16,0,0][op%8]
    let value := match op with
      | 6 => level * 10 / 16
      | 7 => level / 2
      | 14 => level * 3 / 2
      | 15 => level * 2
      | _ => if op < 8 then level-step else level+step
    { v with cursor := v.cursor % atSample 1, volume := ⟨min 64 value, by omega⟩
             repeatParam := code, repeatAge := 1 }

/-- The stereo driver divides the integral frequency by 5277h. Its
    minimum period also bounds the Q16 step at the slower mixer rate. -/
private def increment (timing : Timing) (period : Nat) : Stride :=
  match timing with
  | .continuous =>
    have := Nat.div_le_self 14317056 period
    .ofScaled (14317056 / period * 65536 / sampleRate : Nat)
      (Int.natCast_nonneg _) (by unfold sampleRate; omega)
  | .dma _ =>
    if period == 0 then .ofScaled 0 (by decide) (by decide) else
    let divisor := max 64 (min 32767 period)
    have : 14317056 / divisor ≤ 14317056 / 64 := Nat.div_le_div_left (by omega) (by decide)
    .ofScaled (14317056 / divisor * 65536 / 0x5277 : Nat)
      (Int.natCast_nonneg _) (by unfold sampleRate; omega)

/-- Qxy rewinds the sample pointer. The driver still releases a one-shot
    on the first refill after its original run, including the last cell.
    A loop has no scheduled release. -/
private def releaseAt (v : Voice) (onset : Instant .source) : Option (Instant .source) := do
  let ⟨len,clip⟩ ← v.sample
  guard clip.repeatFrom.isNone
  let (whole,frac) := v.stride.toNat.split
  let step := whole.toNat * 65536 + frac.val
  guard (step != 0)
  let length : Duration .source := ⟨(len*65536 + step-1)/step⟩
  return DMA.refillAtOrAfter (onset + length + (32 : Duration .source))

/-- The stereo driver stores volume in six bits before applying a slide.
    The continuous mixer keeps the module's full 0–64 range. -/
private def volumeLimit (v : Voice) : Timing → Voice
  | .dma _ => { v with volume := min 63 v.volume }
  | .continuous => v

/-- D/E/F share parameter memory. G and H remember their own rates. -/
def advance (v : Voice) (e : Cell) (tick : Nat) (timing : Timing := .continuous)
    (onset : Instant .source := 0) : Voice := Id.run do
  let start := match e.effect with
    | .delay atTick => atTick
    | _ => 0
  let triggered := (if tick == start then v.trigger e else v).volumeLimit timing
  let mut v := match e.effect with
    | .retrigger _ => triggered
    | _ => { triggered with repeatAge := 0 }
  let mut pitchBend := (0 : Int)
  let reuse (value previous : Nat) := if value == 0 then previous else value
  match e.effect with
  | .retrigger param => v := retrigger v param
  | .arpeggio chord =>
    if let some ⟨_, sample⟩ := v.sample then
      let extra := match tick % 3 with
        | 1 => chord.toNat / 16
        | 2 => chord.toNat % 16
        | _ => 0
      pitchBend := (tuned (v.note + extra) sample.c4Rate.val : Int) - v.period
  | .volumeSlide amount =>
    let param := reuse amount v.slide
    let volume := volumeStep v.volume param tick timing e.key
    v := { v with volume, slide := param }
  | .pitchSlide up amount =>
    if v.period > 0 then
      let param := reuse amount v.slide
      let delta := pitchStep param tick
      let sounding := ((v.period : Int) + v.bend).toNat
      v := { v with period := slidePeriod timing up sounding delta, slide := param }
  | .glide speed =>
    let glide := reuse speed v.glide
    if tick > 0 then v := { v with glide, period := approach v.period v.target (glide*4) }
  | .vibrato _ | .vibratoSlide _ =>
    -- On the first tick of a continuing vibrato row the driver leaves
    -- the previous pitch in place. A fresh note loads its own period.
    if tick == 0 then
      if let .hold := e.key then pitchBend := v.bend
    else
      let oscillator := match e.effect with
        | .vibrato param => v.vibrato.configure param
        | _ => v.vibrato
      if let .vibratoSlide amount := e.effect then
        let slide := reuse amount v.slide
        v := { v with volume := volumeStep v.volume slide tick timing e.key, slide }
      let (bend, next) := oscillator.advance
      pitchBend := bend
      v := { v with vibrato := next }
  | _ => pure ()
  let period := ((v.period : Int) + pitchBend).toNat
  let next := { (v.volumeLimit timing) with bend := pitchBend, stride := increment timing period }
  match timing, e.key, e.effect, tick with
  | .dma _, .play .., .retrigger _, 0 => return { next with release := next.releaseAt onset }
  | _, _, _, _ => return next

/-- The active prefix of a voice has a bounded PCM read at each position.
    Silence still retains the instrument and its tracker effect memory. -/
private structure Span (n : Nat) where
  next : Voice
  count : Fin (n+1)
  read : Fin count.val → UInt8

private def beforeRelease (release : Option (Instant .source)) (first : Instant .source) (n : Nat) :=
  min n (release.elim n (fun stop => (stop.since first).val))

private theorem beforeRelease_add (release : Option (Instant .source))
    (first : Instant .source) (a b : Nat) :
    beforeRelease release first a + beforeRelease release (first + (⟨a⟩ : Duration .source)) b =
      beforeRelease release first (a+b) := by
  cases release <;> simp [beforeRelease, Instant.since] <;> omega

/-- Seeking uses only the endpoint. Mixing also evaluates the samples.
    Both paths obey the same release, end-of-sample and loop rules. -/
private def span (v : Voice) (first : Instant .source) (n : Nat) : Span n :=
  match v.sample with
  | none => ⟨v, 0, Fin.elim0⟩
  | some ⟨_,clip⟩ =>
    let limit := beforeRelease v.release first n
    let step := v.stride.toNat
    let path := v.cursor.positions step clip.repeatFrom limit
    let next := { v with cursor := v.cursor.afterLast step path }
    ⟨next, path.1.castLE (Nat.succ_le_succ (Nat.min_le_left ..)), fun i =>
      let p := path.2 i
      clip.pcm.get ⟨_,p.property⟩⟩

private theorem span_zero (v : Voice) (first : Instant .source) :
    (v.span first 0).next = v := by
  rcases h : v.sample with _ | ⟨_,clip⟩ <;>
    simp [span, h, ← Fixed.cursorAfter.eq_def, beforeRelease, Fixed.cursorAfter_zero]
  rw [← h]

private theorem span_add (v : Voice) (first : Instant .source) (a b : Nat) :
    ((v.span first a).next.span (first + (⟨a⟩ : Duration .source)) b).next = (v.span first (a+b)).next := by
  rcases h : v.sample with _ | ⟨_,clip⟩ <;>
    simp only [span, h, ← Fixed.cursorAfter.eq_def, Fixed.cursorAfter_add, beforeRelease_add]

private def Span.render (piece : Span n) (mixer : Mixer α) : Vector α n :=
  let weight := mixer.weight piece.next.volume
  write (.replicate n mixer.silent) 0 (n := piece.count.val) (by omega)
    fun i => weight (piece.read i)

private theorem Span.render_get (piece : Span n) (mixer : Mixer α) (i : Fin n) :
    (piece.render mixer)[i.val] =
      if h : i.val < piece.count.val then
        mixer.weight piece.next.volume (piece.read ⟨i.val,h⟩)
      else mixer.silent := by
  simp only [render, get_write _ _ _ _ i, Nat.zero_le, Nat.zero_add, true_and,
    Nat.sub_zero, Vector.getElem_replicate]

private def Span.input (piece : Span 1) : MixSpec.Input :=
  if h : 0 < piece.count.val then ⟨piece.next.volume, piece.read ⟨0,h⟩⟩
  else MixSpec.silent

private theorem Span.render_input (piece : Span 1) (mixer : Mixer α) :
    (piece.render mixer)[0] = mixer.weight piece.input.volume piece.input.byte := by
  rw [render_get _ _ (⟨0,by decide⟩ : Fin 1)]
  simp only [input]
  split <;> rfl

/-- Every sample of a voice is precisely the first sample after skipping
    its prefix, including a release or a loop crossing inside the span. -/
private theorem span_get (v : Voice) (first : Instant .source) (mixer : Mixer α) (i : Fin n) :
    ((v.span first n).render mixer)[i.val] =
      (((v.span first i.val).next.span (first + (⟨i.val⟩ : Duration .source)) 1).render mixer)[0] := by
  rcases h : v.sample with _ | ⟨length,clip⟩
  · simp [span, h, Span.render_get _ _ i, Span.render_get _ _ (⟨0, by decide⟩ : Fin 1)]
  · have prior : beforeRelease v.release first i.val =
        min i.val (beforeRelease v.release first n) := by
      cases v.release <;> simp [beforeRelease] <;> omega
    have single : beforeRelease v.release (first + (⟨i.val⟩ : Duration .source)) 1 =
        min 1 (beforeRelease v.release first n - i.val) := by
      cases v.release <;> simp [beforeRelease, Instant.since] <;> omega
    have advance : (v.span first i.val).next =
        { v with cursor :=
          v.cursor.cursorAfter v.stride.toNat clip.repeatFrom (beforeRelease v.release first i.val) } := by
      simp [span, h, Fixed.cursorAfter]
    rw [advance]
    simp only [span, h]
    rw [Span.render_get _ _ i, Span.render_get _ _ (⟨0, by decide⟩ : Fin 1)]
    have read := Fixed.positions_read v.cursor v.stride.toNat clip.repeatFrom
      (beforeRelease v.release first n) i.val
      (fun p => mixer.weight v.volume (clip.pcm.get ⟨_,p.property⟩)) mixer.silent
    rw [← prior, ← single] at read
    exact read

end Voice

private def Song.sourceBoundary (song : Song rowCount) (tick : Instant .tracker) : Instant .source :=
  match song.timing with
  | .continuous => ⟨tick.val * sampleRate * 5 / (song.tempo.val * 2)⟩
  | .dma start => DMA.sourceAt (start.byteAt song tick)

def Song.boundary (song : Song rowCount) (tick : Instant .tracker) : Instant .output :=
  let pos := song.sourceBoundary tick
  match song.timing with
  | .continuous => ⟨pos.val⟩
  | .dma _ => DMA.outputAt pos

def Song.endTime (song : Song rowCount) := song.boundary ⟨song.ticks⟩

namespace Tracker

private def advance (player : Tracker) (song : Song rowCount) (more : player.beat.val < song.ticks) :
    Tracker :=
  let t := player.beat
  let onset := song.sourceBoundary t
  let beat := song.beats[t.val]
  let voices := Vector.zipWith (fun v e => v.advance e beat.phase.val song.timing onset)
    player.voices song.rows[beat.row]
  let remaining := (song.sourceBoundary t.next).since onset
  { player with voices, beat := t.next, remaining }

private def chunk (p : Tracker) (song : Song rows) (n : Nat) : Vector (Voice.Span n) 8 × Tracker :=
  let first : Instant .source := ⟨(song.sourceBoundary p.beat).val - p.remaining.val⟩
  let pieces := p.voices.map (·.span first n)
  (pieces, { p with voices := pieces.map Voice.Span.next, remaining := ⟨p.remaining.val - n⟩ })

private theorem chunk_zero (p : Tracker) (song : Song rows) : (p.chunk song 0).2 = p := by
  simp only [chunk, Vector.map_map, Function.comp_def, Voice.span_zero, Vector.map_id',
    Nat.sub_zero]

private theorem chunk_start (p : Tracker) (song : Song rows) {a : Nat}
    (valid : p.remaining.val ≤ (song.sourceBoundary p.beat).val) (fits : a ≤ p.remaining.val) :
    (⟨(song.sourceBoundary p.beat).val - (p.remaining.val - a)⟩ : Instant .source) =
      (⟨(song.sourceBoundary p.beat).val - p.remaining.val⟩ : Instant .source) +
        (⟨a⟩ : Duration .source) := by
  apply congrArg Instant.mk
  dsimp only
  omega

private theorem chunk_add (p : Tracker) (song : Song rows) (a b : Nat)
    (valid : p.remaining.val ≤ (song.sourceBoundary p.beat).val) (fits : a ≤ p.remaining.val) :
    ((p.chunk song a).2.chunk song b).2 = (p.chunk song (a+b)).2 := by
  simp only [chunk, Vector.map_map, Function.comp_def,
    chunk_start p song valid fits, Voice.span_add, Nat.sub_add_eq]

private abbrev Observer (total : Nat) (σ : Type) :=
  {size : Nat} → (offset : Nat) → offset + size ≤ total → Vector (Voice.Span size) 8 → σ → σ

/-- Consume the current span, advancing the tracker only if more samples
    were requested. Even a zero-length event consumes a tracker tick. -/
@[specialize] private def walk (p : Tracker) (song : Song rows) (n : Nat) (out : σ)
    (observe : Observer total σ) (fits : n ≤ total) : σ × Tracker :=
  let size := min n p.remaining.val
  let part := p.chunk song size
  let result := observe (total-n) (by omega) part.1 out
  if h : p.remaining.val < n ∧ p.beat.val < song.ticks then
    walk (part.2.advance song h.2) song (n - p.remaining.val) result observe (by omega)
  else (result, part.2)
termination_by song.ticks - p.beat.val
decreasing_by simp only [advance, Instant.next, chunk]; omega

/-- The observer may mix samples or discard them, but cannot influence
    which tracker events run or where the voices end up. -/
private theorem walk_state {p : Tracker} {song : Song rows} {n : Nat} {x : σ} {y : τ}
    {f : Observer m σ} {g : Observer k τ} {hm : n ≤ m} {hk : n ≤ k} :
    (p.walk song n x f hm).2 = (p.walk song n y g hk).2 := by
  conv => lhs; rw [walk]
  conv => rhs; rw [walk]
  dsimp only
  split
  · exact walk_state
  · rfl
termination_by song.ticks - p.beat.val
decreasing_by simp only [advance, Instant.next, chunk]; omega

private def skip (p : Tracker) (song : Song rows) (n : Nat) :=
  (p.walk song n () (fun _ _ _ _ => ()) (Nat.le_refl n)).2

private theorem skip_within (p : Tracker) (song : Song rows) {n : Nat} (h : n ≤ p.remaining.val) :
    p.skip song n = (p.chunk song n).2 := by
  unfold skip
  rw [walk]
  simp [Nat.not_lt_of_ge h]
  rw [Nat.min_eq_left h]

private def resume (p : Tracker) (song : Song rows) (n : Nat) : Tracker :=
  if more : p.beat.val < song.ticks then (p.advance song more).skip song n else p

private theorem skip_past (p : Tracker) (song : Song rows) {n : Nat} (h : p.remaining.val < n) :
    p.skip song n = (p.chunk song p.remaining.val).2.resume song (n - p.remaining.val) := by
  unfold resume skip
  rw [walk]
  simp only [h, true_and]
  split <;> rw [Nat.min_eq_right (Nat.le_of_lt h)]
  · rw [dite_eq_left (by assumption)]
    exact walk_state
  · rw [dite_eq_right (by assumption)]

private theorem skip_end (p : Tracker) (song : Song rows) (n : Nat)
    (empty : p.remaining.val = 0) (done : ¬ p.beat.val < song.ticks) :
    p.skip song n = p := by
  unfold skip
  rw [walk]
  simp only [done, and_false, ↓reduceDIte]
  rw [empty, Nat.min_zero, chunk_zero]

/-- A split either falls in the pending span or moves past one tracker
    event. The latter case also covers multiple events at one sample. -/
private theorem skip_add (p : Tracker) (song : Song rows) (a b : Nat)
    (valid : p.remaining.val ≤ (song.sourceBoundary p.beat).val) :
    (p.skip song a).skip song b = p.skip song (a+b) := by
  by_cases fits : a ≤ p.remaining.val
  · rw [skip_within p song fits]
    have left : (p.chunk song a).2.remaining.val = p.remaining.val - a := rfl
    by_cases both : a + b ≤ p.remaining.val
    · rw [skip_within _ song (n := b) (by omega), skip_within _ song both, chunk_add _ _ _ _ valid fits]
    · rw [skip_past _ song (n := b) (by omega), skip_past p song (by omega),
          left, chunk_add _ _ _ _ valid fits, Nat.add_sub_of_le fits,
          show b - (p.remaining.val - a) = a + b - p.remaining.val by omega]
  · have past : p.remaining.val < a := by omega
    rw [skip_past p song past, skip_past p song (by omega), Nat.sub_add_comm (Nat.le_of_lt past)]
    unfold resume
    split
    · exact skip_add _ song _ _ (by simp only [advance, Instant.since]; omega)
    · apply skip_end
      · simp [chunk]
      · assumption
termination_by song.ticks - p.beat.val
decreasing_by
  have more : p.beat.val < song.ticks := by assumption
  simp only [advance, Instant.next, chunk]
  omega

/-- Write each mixed span into its own slice of the output. -/
@[inline] private def put (mixer : Mixer α) : Observer total (Vector Stereo total) :=
  fun offset fits pieces output =>
    let tracks := pieces.map (·.render mixer)
    write output offset fits (mixer.combine tracks)

private def mix (player : Tracker) (song : Song rowCount) (mixer : Mixer α) (length : Duration .source) :
    Vector Stereo length.val × Tracker :=
  player.walk song length.val (.replicate _ ⟨0,0⟩) (put mixer) (Nat.le_refl _)

/-- Resolve all events at this source instant. The observer sees the eight
    unweighted voice inputs, or keeps the supplied value at song end. -/
private def first (p : Tracker) (song : Song rows) (observe : MixSpec.Inputs → α) (z : α) : α :=
  if 0 < p.remaining.val then
    let spans := (p.chunk song 1).1
    observe fun v => (spans.get v).input
  else if h : p.beat.val < song.ticks then (p.advance song h).first song observe z
  else z
termination_by song.ticks - p.beat.val
decreasing_by simp only [advance, Instant.next]; omega

private theorem first_map (p : Tracker) (song : Song rows) (observe : MixSpec.Inputs → α)
    (z : α) (f : α → β) :
    f (p.first song observe z) = p.first song (f ∘ observe) (f z) := by
  conv => lhs; rw [first]
  conv => rhs; rw [first]
  split
  · rfl
  · split
    · exact first_map _ song observe z f
    · rfl
termination_by song.ticks - p.beat.val
decreasing_by simp only [advance, Instant.next]; omega

private theorem first_past (p : Tracker) (song : Song rows) (observe : MixSpec.Inputs → α) (z : α)
    {i : Nat} (past : p.remaining.val ≤ i) :
    (p.skip song i).first song observe z =
      if h : p.beat.val < song.ticks then
        (((p.chunk song p.remaining.val).2.advance song h).skip song (i-p.remaining.val)).first song observe z
      else z := by
  have empty : (p.chunk song p.remaining.val).2.remaining.val = 0 := Nat.sub_self _
  rcases Nat.eq_or_lt_of_le past with eq | lt
  · subst i
    rw [skip_within p song (Nat.le_refl _), first, ite_eq_right (by omega), Nat.sub_self]
    split <;> rename_i h
    · erw [dite_eq_left h, skip_within _ _ (Nat.zero_le _), chunk_zero]
    · erw [dite_eq_right h]
  · rw [skip_past p song lt, resume]
    split <;> rename_i h
    · erw [dite_eq_left h]
    · erw [dite_eq_right h, first, ite_eq_right (by omega), dite_eq_right h]

private theorem chunk_first (p : Tracker) (song : Song rows) (mixer : Mixer α) (z : Stereo)
    (i : Fin n) (fits : n ≤ p.remaining.val)
    (valid : p.remaining.val ≤ (song.sourceBoundary p.beat).val) :
    mixer.combine ((p.chunk song n).1.map (·.render mixer)) i =
      (p.skip song i.val).first song mixer.column z := by
  erw [skip_within _ _ (by omega), first, ite_eq_left (show 0 < p.remaining.val - i.val by omega)]
  apply congrArg mixer.stereo
  funext v
  have map_get {β γ : Type} {k} (xs : Vector β k) (f : β → γ) (j : Fin k) :
      (xs.map f).get j = f (xs.get j) := Vector.getElem_map _ j.isLt
  simp only [chunk, map_get, chunk_start p song valid (Nat.le_trans (Nat.le_of_lt i.isLt) fits)]
  exact (Voice.span_get _ _ _ i).trans (Voice.Span.render_input _ mixer)

/-- An observer writes only the requested interval. Each pair written is
    the one obtained by skipping directly to that source position. -/
private theorem walk_get (p : Tracker) (song : Song rows) (mixer : Mixer α)
    (out : Vector Stereo total) (fits : n ≤ total) (j : Fin total)
    (valid : p.remaining.val ≤ (song.sourceBoundary p.beat).val) :
    (p.walk song n out (put mixer) fits).1[j.val] =
      if j.val < total-n then out[j.val]
      else (p.skip song (j.val-(total-n))).first song mixer.column out[j.val] := by
  let k := min n p.remaining.val
  let part := p.chunk song k
  let written := put mixer (total := total) (total-n) (by unfold k; omega) part.1 out
  have slot : written[j.val] =
      if total-n ≤ j.val ∧ j.val < total-n+k then
        (p.skip song (j.val-(total-n))).first song mixer.column out[j.val]
      else out[j.val] := by
    unfold written put
    rw [get_write _ _ _ _ j]
    split
    · exact chunk_first p song mixer _ (n := k) ⟨_,by omega⟩ (Nat.min_le_right ..) valid
    · rfl
  rw [walk]
  dsimp only
  split
  · rename_i h
    have size : k = p.remaining.val := Nat.min_eq_right (Nat.le_of_lt h.1)
    rw [walk_get _ song mixer written _ j (by simp only [advance, Instant.since]; omega)]
    rw [slot]
    split
    · split <;> split <;> first | rfl | omega
    · rename_i past
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [first_past p song mixer.column _ (by omega), dite_eq_left h.2]
      erw [Nat.min_eq_right (Nat.le_of_lt h.1), show j.val - (total - (n-p.remaining.val)) =
        j.val - (total-n) - p.remaining.val by omega]
  · rename_i done
    change written[j.val] = _
    rw [slot]
    split <;> split
    · omega
    · rfl
    · rfl
    · have past : p.remaining.val ≤ j.val - (total-n) := by omega
      rw [first_past _ _ _ _ past, dite_eq_right (by omega)]
termination_by song.ticks - p.beat.val
decreasing_by simp only [advance, Instant.next, chunk]; omega

private def initial (song : Song rows) : Tracker :=
  { remaining := (song.sourceBoundary 0).since 0 }

/-- Skipping a prefix and mixing the rest has the same endpoint as
    walking the entire interval, for any mixer and any sample count. -/
private theorem mix_skip (song : Song rows) (mixer : Mixer α) (a : Nat) (b : Duration .source) :
    (((initial song).skip song a).mix song mixer b).2 =
      (initial song).skip song (a + b.val) := by
  rw [← skip_add _ _ a b.val (by simp [initial, Instant.since])]
  exact walk_state

private theorem skip_valid (p : Tracker) (song : Song rows) (i : Nat)
    (valid : p.remaining.val ≤ (song.sourceBoundary p.beat).val) :
    (p.skip song i).remaining.val ≤ (song.sourceBoundary (p.skip song i).beat).val := by
  by_cases fits : i ≤ p.remaining.val
  · rw [skip_within _ _ fits]
    simp only [chunk]
    omega
  · rw [skip_past _ _ (by omega), resume]
    split
    · exact skip_valid _ song _ (by simp only [advance, Instant.since]; omega)
    · simp [chunk]
termination_by song.ticks - p.beat.val
decreasing_by
  have more : p.beat.val < song.ticks := by assumption
  simp only [advance, Instant.next, chunk]
  omega

private def pairAt (song : Song rows) (mixer : Mixer α) (i : Nat) : Stereo :=
  ((initial song).skip song i).first song mixer.column ⟨0,0⟩

/-- The tracker supplies only byte and volume to the mixing specification. -/
def inputsAt (song : Song rows) (i : Instant .source) : MixSpec.Inputs :=
  ((initial song).skip song i.val).first song id (fun _ => MixSpec.silent)

private theorem pairAt_spec (song : Song rows) (mixer : Mixer α) (spec : MixSpec.Inputs → Int × Int)
    (column : ∀ xs, (mixer.column xs).channels = spec xs)
    (quiet : spec (fun _ => MixSpec.silent) = (0,0)) (i : Nat) :
    (pairAt song mixer i).channels = spec (inputsAt song ⟨i⟩) := by
  unfold pairAt inputsAt
  rw [first_map _ _ _ _ Stereo.channels, first_map _ _ id _ spec, quiet,
    show Stereo.channels ∘ mixer.column = spec from funext column]
  rfl

private theorem mix_get (song : Song rows) (mixer : Mixer α) (start : Nat)
    (count : Duration .source) (i : Nat) (hi : i < count.val) :
    (((initial song).skip song start).mix song mixer count).1[i] =
      pairAt song mixer (start+i) := by
  have valid : (initial song).remaining.val ≤ (song.sourceBoundary (initial song).beat).val :=
    by simp [initial, Instant.since]
  rw [mix, walk_get _ song mixer _ _ ⟨i,hi⟩ (skip_valid _ _ _ valid)]
  simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Vector.getElem_replicate,
    skip_add _ _ _ _ valid, pairAt]

/-- Reading into the two-pair preview agrees with an uninterrupted mix.
    The preview itself does not move the cursor handed to the next block. -/
private theorem preview_get (song : Song rows) (mixer : Mixer α) (start : Nat)
    (count : Duration .source) (i : Nat) (hi : i < count.val + 2) :
    let mixed := ((initial song).skip song start).mix song mixer count
    (mixed.1 ++ (mixed.2.mix song mixer 2).1)[i] = pairAt song mixer (start+i) := by
  dsimp only
  rw [Vector.getElem_append]
  split
  · exact mix_get _ _ _ _ _ _
  · rw [mix_skip, mix_get, Nat.add_assoc, Nat.add_sub_of_le (by omega)]

end Tracker

namespace Player

/-- Enter a chapter at the same sample as sequential playback. Skipped
    voices advance arithmetically without reading or mixing their PCM. -/
def seek (song : Song rowCount) (sample : Instant .output) : Player :=
  let (position,phase) : Instant .source × DMA.Phase := match song.timing with
    | .continuous => (⟨sample.val⟩,0)
    | .dma _ => DMA.position sample
  ⟨(Tracker.initial song).skip song position.val, phase⟩

/-- Interpolation can read across the next block boundary. Preview two
    pairs from the next state without consuming them. Seeking reconstructs
    the same fractional position from the absolute output sample. -/
def stream (player : Player) (song : Song rowCount) (count : Duration .output)
    (gain : Fade := .ofScaled 128) : Vector Stereo count.val × Player :=
  match song.timing with
  | .continuous =>
    let (out,next) := player.mix song (Mixer.continuous gain) ⟨count.val⟩
    (out, ⟨next, player.phase⟩)
  | .dma _ =>
    let mixer := Mixer.dma gain
    let advanceBy := DMA.advance player.phase count
    let (pcm,next) := player.mix song mixer advanceBy.1
    let (ahead,_) := next.mix song mixer 2
    let out := Mixer.resample count player.phase (pcm ++ ahead)
    (out, ⟨next, advanceBy.2⟩)

/-- Streaming any number of output pairs from a seek reaches the exact
    player at their sum, including all voices and the fractional phase. -/
theorem stream_seek (song : Song rows) (a : Instant .output) (b : Duration .output) (gain : Fade) :
    ((seek song a).stream song b gain).2 = seek song (a + b) := by
  cases h : song.timing <;>
    simp only [stream, seek, h, DMA.position_add, Instant.val_add, Tracker.mix_skip]

/-- The playback state is independent of the output buffer boundaries. -/
theorem stream_add (song : Song rows) (start : Instant .output) (a b : Duration .output)
    (gain : Fade) :
    ((seek song start).stream song (a+b) gain).2 =
      (((seek song start).stream song a gain).2.stream song b gain).2 := by
  simp only [stream_seek, Instant.add_assoc]

/-- The stereo pair at an absolute output position, including the fractional
    DMA interpolation phase when the tracker runs on the source clock. -/
def sampleAt (song : Song rows) (t : Instant .output) (gain : Fade) : Stereo :=
  match song.timing with
  | .continuous => Tracker.pairAt song (Mixer.continuous gain) t.val
  | .dma _ =>
    let (pos,phase) := DMA.position t
    let pair := Tracker.pairAt song (Mixer.dma gain)
    Mixer.interpolatePair (pair pos.val) (pair (pos.val+1)) phase

/-- The player implements the integer mixing equations for any tracker inputs
    and fade. Tracker events and instrument reads are shared with playback. -/
theorem sampleAt_spec (song : Song rows) (t : Instant .output) (level : Fin 129) :
    (sampleAt song t (.ofFin level)).channels =
      MixSpec.output song.timing (Tracker.inputsAt song) t level := by
  cases h : song.timing with
  | continuous =>
    simp only [sampleAt, h, MixSpec.output]
    exact Tracker.pairAt_spec song _ _ (fun xs => Mixer.continuous_column xs level)
      (MixSpec.continuous_silent level) _
  | dma =>
    have pair := Tracker.pairAt_spec song _ _ (fun xs => Mixer.dma_column xs level) (MixSpec.dma_silent level)
    simp only [sampleAt, h, MixSpec.output, Mixer.interpolatePair_channels, pair,
      DMA.position, DMA.advance, Instant.since, Instant.val_zero, Nat.sub_zero,
      show (0 : DMA.Phase).val = 0 by rfl, Nat.zero_add, Nat.mul_comm DMA.step]
    rfl

theorem stream_get (song : Song rows) (start : Instant .output) (count : Duration .output)
    (gain : Fade) (i : Fin count.val) :
    ((seek song start).stream song count gain).1[i.val] =
      sampleAt song (start + (⟨i.val⟩ : Duration .output)) gain := by
  cases h : song.timing with
  | continuous =>
    simp only [stream, seek, sampleAt, h, Instant.val_add, Tracker.mix_get]
  | dma =>
    simp only [seek, h]
    simp only [stream, sampleAt, h, DMA.position_add]
    rw [Mixer.resample_get _ _ _ i]
    rw [Tracker.preview_get, Tracker.preview_get]
    simp only [Instant.val_add, Nat.add_assoc]

/-- Splitting an output buffer preserves every stereo pair. Both parts
    use the same gain, and the second starts from the actual streamed state. -/
theorem stream_samples_add (song : Song rows) (start : Instant .output) (a b : Duration .output)
    (gain : Fade) :
    ((seek song start).stream song (a+b) gain).1 =
      ((seek song start).stream song a gain).1 ++
      (((seek song start).stream song a gain).2.stream song b gain).1 := by
  rw [stream_seek]
  apply Vector.ext
  intro i hi
  rw [stream_get _ _ _ _ ⟨i,hi⟩, Vector.getElem_append]
  split <;> rename_i left
  · rw [stream_get _ _ _ _ ⟨i,left⟩]
  · have right : i-a.val < b.val := by rw [Duration.val_add] at hi; omega
    rw [stream_get _ _ _ _ ⟨i-a.val,right⟩, Instant.add_assoc]
    have offset : a + (⟨i-a.val⟩ : Duration .output) = ⟨i⟩ :=
      Duration.ext (Nat.add_sub_of_le (Nat.le_of_not_gt left))
    rw [offset]

@[inline] def render (player : Player) (song : Song rowCount) (tick : Instant .video)
    (gain : Fade := .ofScaled 128) : Block tick.val × Player :=
  let (out,next) := player.stream song (samplesIn tick) gain
  (⟨out⟩, next)

theorem render_seek (song : Song rows) (sample : Instant .output) (tick : Instant .video)
    (gain : Fade) :
    ((seek song sample).render song tick gain).2 = seek song (sample + samplesIn tick) :=
  stream_seek song sample (samplesIn tick) gain

end Player
end Second.Audio
