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
  cursor : Playhead Nat := .literal 0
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

structure Player where
  voices : Vector Voice 8 := .replicate _ {}
  beat : Instant .tracker := 0
  remaining : Duration .source := 0
  phase : DMA.Phase := 0  -- fractional source pair at the next output sample

namespace Voice

private def atSample (index : Nat) : Playhead Nat :=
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

private def locate (clip : Clip n) (cursor : Playhead Nat) :
    Option { p : Playhead Nat // (p.down 0).whole < n } :=
  if h : (cursor.down 0).whole < n then some ⟨cursor, h⟩
  else clip.repeatFrom.map fun start =>
    let wrapped := cursor.wrapLoop start
    ⟨wrapped.val, wrapped.property.2⟩

/-- Render one contiguous piece between tracker events. Only a one-shot
    sample can run out of data before the next event. -/
private def render (v : Voice) (mixer : Mixer α) (first : Instant .source) (n : Nat) :
    Voice × Vector α n := Id.run do
  let mut result := Vector.replicate n mixer.silent
  let some ⟨_, sample⟩ := v.sample | return (v, result)
  let stride := v.stride.toNat
  if stride == .literal 0 then return (v, result)
  let weight := mixer.weight v.volume
  let mut cursor := v.cursor
  let active := min n (v.release.elim n (fun stop => (stop.since first).val))
  for h : i in [:active] do
    let some ⟨pos, valid⟩ := locate sample cursor | break
    result := result.set i (weight (sample.pcm.get ⟨_, valid⟩)) (Nat.lt_of_lt_of_le h.upper (Nat.min_le_left ..))
    cursor := pos + stride
  return ({ v with cursor }, result)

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

namespace Player

private def advance (player : Player) (song : Song rowCount) : Player :=
  let t := player.beat
  let onset := song.sourceBoundary t
  let voices := if h : t.val < song.ticks then
      let beat := song.beats[t.val]
      Vector.zipWith (fun v e => v.advance e beat.phase.val song.timing onset) player.voices song.rows[beat.row]
    else .replicate _ {}
  let remaining := (song.sourceBoundary t.next).since onset
  { player with voices, beat := t.next, remaining }

/-- Enter a chapter at the same sample as sequential playback. Skipped
    voices advance arithmetically without reading or mixing their PCM. -/
def seek (song : Song rowCount) (sample : Instant .output) : Player := Id.run do
  let (position,phase) : Instant .source × DMA.Phase := match song.timing with
    | .continuous => (⟨sample.val⟩,0)
    | .dma _ => DMA.position sample
  let onset := song.sourceBoundary 0
  let mut p : Player := { remaining := onset.since position, phase }
  let mut left := (position.since onset).val
  for _ in [:song.ticks] do
    if left == 0 then break
    p := p.advance song
    let take := min left (min p.remaining.val (sampleRate*5/2))
    let count : BoundedFixed .scalar 0 0 (sampleRate*5/2 : Nat) := .ofScaled take
    let voices := p.voices.map fun v =>
      { v with cursor := v.cursor + (v.stride.scale count).toNat }
    p := { p with voices, remaining := ⟨p.remaining.val - take⟩ }
    left := left - take
  return p

/-- Split the mix at each tracker event on the source clock. -/
private def mix (player : Player) (song : Song rowCount) (mixer : Mixer α) (length : Duration .source) :
    Vector Stereo length.val × Player := Id.run do
  let count := length.val
  let mut out : Vector Stereo count := Vector.replicate count ⟨0, 0⟩
  let mut p := player
  let mut first := 0
  for _ in [:count] do
    if first == count then break
    if p.remaining == 0 then p := p.advance song
    let stop := min count (first + p.remaining.val)
    let time : Instant .source := ⟨(song.sourceBoundary p.beat).val - p.remaining.val⟩
    let rendered := p.voices.map (·.render mixer time (stop - first))
    let voices := rendered.map Prod.fst
    let tracks := rendered.map Prod.snd
    for h : i in [:stop - first] do
      let sample := mixer.combine tracks ⟨i, h.upper⟩
      out := out.set (first + i) sample (by have : i < stop - first := h.upper; omega)
    p := { p with voices, remaining := ⟨p.remaining.val - (stop - first)⟩ }
    first := stop
  return (out, p)

/-- Interpolation can read across the next block boundary. Preview two
    pairs from the next state without consuming them. Seeking reconstructs
    the same fractional position from the absolute output sample. -/
def render (player : Player) (song : Song rowCount) (tick : Instant .video) (gain : Fade := .ofScaled 128) :
    Block tick.val × Player :=
  let count := samplesIn tick
  match song.timing with
  | .continuous =>
    let (out,next) := player.mix song (Mixer.continuous gain) ⟨count.val⟩
    (⟨out⟩,next)
  | .dma _ =>
    let mixer := Mixer.dma gain
    let advanceBy := DMA.advance player.phase count
    let (pcm,next) := player.mix song mixer advanceBy.1
    let (ahead,_) := next.mix song mixer 2
    let out := Mixer.resample count player.phase (pcm ++ ahead)
    (⟨out⟩,{ next with phase := advanceBy.2 })

end Player
end Second.Audio
