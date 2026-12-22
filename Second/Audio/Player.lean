import Second.Audio.Song
import Second.Trig
import Second.Audio.Mixer

namespace Second.Audio

-- Maximum step at period 1, in Q16 sample units.
abbrev Stride := BoundedFixed .sample 16 0 (14317056 * 65536 / (sampleRate : Int))

structure Voice where
  sample : Option Sample := none
  cursor : Playhead Nat := .literal 0
  volume : Fin 65 := 0
  note : Nat := 0
  period : Nat := 0
  target : Nat := 0
  slide : Nat := 0
  glide : Nat := 0
  vibrato : Nat := 0
  phase : Nat := 0
  repeatParam : UInt8 := 0
  repeatAge : Nat := 0
  stride : Stride := .ofScaled 0 (by decide) (by decide)

structure Player where
  voices : Vector Voice 8 := .replicate _ {}
  beat : Nat := 0         -- next tracker tick
  remaining : Nat := 0    -- source pairs left until that tick
  phase : DMA.Phase := 0     -- fractional source pair at the next output sample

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
  | .cut, _ => { base with period := 0, target := 0, volume := 0 }
  | .play octave tone, some ⟨_, s⟩ =>
    let note := 12*octave + tone.val
    let period := tuned note s.c4Rate.val
    let play (start : Nat) :=
      { base with cursor := atSample start, note, period, target := period, phase := 0, repeatAge := 0 }
    match event.effect with
    | .glide _ => if v.period > 0 then { base with target := period } else play 0
    | .offset start => play start
    | _ => play 0
  | _, _ => base

private def approach (fromPitch target amount : Nat) :=
  if fromPitch < target then min target (fromPitch + amount)
  else max target (fromPitch - amount)

/-- Fine slides change the first tick of a row only. -/
private def volumeStep (volume : Fin 65) (param tick : Nat) : Fin 65 :=
  let up := param/16
  let down := param%16
  let value := if down == 15 && up > 0 then volume.val + (if tick == 0 then up else 0)
    else if up == 15 && down > 0 then volume.val - (if tick == 0 then down else 0)
    else if down > 0 then volume.val - down else volume.val + up
  ⟨min 64 value, by omega⟩

private def pitchStep (param tick : Nat) : Nat :=
  if param ≥ 224 then
    if tick == 0 then param%16 * (if param ≥ 240 then 4 else 1) else 0
  else if tick == 0 then 0 else param*4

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

/-- D/E/F share parameter memory. G and H remember their own rates. -/
def advance (v : Voice) (e : Cell) (tick : Nat) (timing : Timing := .continuous) : Voice := Id.run do
  let start := match e.effect with
    | .delay atTick => atTick
    | _ => 0
  let triggered := if tick == start then v.trigger e else v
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
    let volume := volumeStep v.volume param tick
    v := { v with volume, slide := param }
  | .pitchSlide up amount =>
    if v.period > 0 then
      let param := reuse amount v.slide
      let delta := pitchStep param tick
      let p := if up then v.period - delta else v.period + delta
      v := { v with period := max 1 (min 32767 p), slide := param }
  | .glide speed =>
    let glide := reuse speed v.glide
    if tick > 0 then v := { v with glide, period := approach v.period v.target (glide*4) }
  | .vibrato _ | .vibratoSlide _ =>
    let vibrato : Nat := match e.effect with
      | .vibrato rateDepth => reuse rateDepth v.vibrato
      | _ => v.vibrato
    if tick > 0 then
      if let .vibratoSlide amount := e.effect then
        let slide := reuse amount v.slide
        v := { v with volume := volumeStep v.volume slide tick, slide }
      let depth := BoundedFixed.constant (u := .scalar) (f := 0) ((vibrato % 16)*8)
      pitchBend := ((Trig.sin (.ofSteps (v.phase * 16))).scale depth).down 0 |>.whole
      v := { v with vibrato, phase := (v.phase + vibrato/16) % 64 }
  | _ => pure ()
  let period := ((v.period : Int) + pitchBend).toNat
  return { v with stride := increment timing period }

private def locate (clip : Clip n) (cursor : Playhead Nat) :
    Option { p : Playhead Nat // (p.down 0).whole < n } :=
  if h : (cursor.down 0).whole < n then some ⟨cursor, h⟩
  else clip.repeatFrom.map fun start =>
    let wrapped := cursor.wrapLoop start
    ⟨wrapped.val, wrapped.property.2⟩

/-- Render one contiguous piece between tracker events. Only a one-shot
    sample can run out of data before the next event. -/
private def render (v : Voice) (mixer : Mixer α) (n : Nat) : Voice × Vector α n := Id.run do
  let mut result := Vector.replicate n mixer.silent
  let some ⟨_, sample⟩ := v.sample | return (v, result)
  let stride := v.stride.toNat
  if stride == .literal 0 then return (v, result)
  let weight := mixer.weight v.volume
  let mut cursor := v.cursor
  for h : i in [:n] do
    let some ⟨pos, valid⟩ := locate sample cursor | break
    result := result.set i (weight (sample.pcm.get ⟨_, valid⟩))
    cursor := pos + stride
  return ({ v with cursor }, result)

end Voice

private def Song.sourceBoundary (song : Song rowCount) (tick : Nat) : Nat :=
  match song.timing with
  | .continuous => tick * sampleRate * 5 / (song.tempo.val * 2)
  | .dma start =>
    -- STMIK rounds the cumulative request to 64-byte cells with a
    -- two-byte guard. One stereo pair occupies two bytes.
    32 * ((start.byteAt song tick + 65) / 64)

/-- Convert an absolute tracker boundary to output pairs, rounding down. -/
def Song.boundary (song : Song rowCount) (tick : Nat) : Nat :=
  let n := song.sourceBoundary tick
  match song.timing with
  | .continuous => n
  | .dma _ => DMA.outputAt n

def Song.duration (song : Song rowCount) : Nat :=
  song.boundary song.ticks

namespace Player

private def advance (player : Player) (song : Song rowCount) : Player :=
  let t := player.beat
  let voices := if h : t < song.ticks then
      let beat := song.beats[t]
      Vector.zipWith (fun v e => v.advance e beat.phase.val song.timing) player.voices song.rows[beat.row]
    else .replicate _ {}
  { player with voices, beat := t+1, remaining := song.sourceBoundary (t+1) - song.sourceBoundary t }

/-- Enter a chapter at the same sample as sequential playback. Skipped
    voices advance arithmetically without reading or mixing their PCM. -/
def seek (song : Song rowCount) (sample : Nat) : Player := Id.run do
  let (position,phase) : Nat × DMA.Phase := match song.timing with
    | .continuous => (sample,0)
    | .dma _ => DMA.position sample
  let onset := song.sourceBoundary 0
  let mut p : Player := { remaining := onset - position, phase }
  let mut left := position - onset
  for _ in [:song.ticks] do
    if left == 0 then break
    p := p.advance song
    let take := min left (min p.remaining (sampleRate*5/2))
    let count : BoundedFixed .scalar 0 0 (sampleRate*5/2 : Nat) := .ofScaled take
    let voices := p.voices.map fun v =>
      { v with cursor := v.cursor + (v.stride.scale count).toNat }
    p := { p with voices, remaining := p.remaining - take }
    left := left - take
  return p

/-- Split the mix at each tracker event on the source clock. -/
private def mix (player : Player) (song : Song rowCount) (mixer : Mixer α) (count : Nat) :
    Vector Stereo count × Player := Id.run do
  let mut out : Vector Stereo count := Vector.replicate count ⟨0, 0⟩
  let mut p := player
  let mut first := 0
  for _ in [:count] do
    if first == count then break
    if p.remaining == 0 then p := p.advance song
    let stop := min count (first + p.remaining)
    let rendered := p.voices.map (·.render mixer (stop - first))
    let voices := rendered.map Prod.fst
    let tracks := rendered.map Prod.snd
    for h : i in [:stop - first] do
      let sample := mixer.combine tracks ⟨i, h.upper⟩
      out := out.set (first + i) sample (by have : i < stop - first := h.upper; omega)
    p := { p with voices, remaining := p.remaining - (stop - first) }
    first := stop
  return (out, p)

/-- Interpolation can read across the next block boundary. Preview two
    pairs from the next state without consuming them. Seeking reconstructs
    the same fractional position from the absolute output sample. -/
def render (player : Player) (song : Song rowCount) (tick : Nat) (gain : Fade := .ofScaled 128) :
    Block tick × Player :=
  let count := samplesIn tick
  match song.timing with
  | .continuous =>
    let (out,next) := player.mix song (Mixer.continuous gain) count
    (⟨out⟩,next)
  | .dma _ =>
    let mixer := Mixer.dma gain
    let stop := player.phase.val + DMA.step*count
    let (pcm,next) := player.mix song mixer (stop/DMA.unit)
    let (ahead,_) := next.mix song mixer 2
    let out := Mixer.resample count player.phase (pcm ++ ahead)
    (⟨out⟩,{ next with phase := Fin.ofNat DMA.unit stop })

end Player
end Second.Audio
