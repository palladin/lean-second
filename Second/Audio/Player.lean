import Second.Audio.Song
import Second.Trig
import Second.Time

namespace Second.Audio

-- Maximum step at period 1, in Q16 sample units.
abbrev Stride := BoundedFixed .sample 16 0 (14317056 * 65536 / (sampleRate : Int))
abbrev Fade := BoundedFixed .scalar 7 0 128

-- Each unsigned PCM byte is centered, expanded by 256 and weighted by
-- a volume from 0 to 64. Track how many voices contribute to the sum.
private abbrev Mix (voices : Int) :=
  BoundedFixed .amplitude 8 (-32768 * 64 * voices) (32512 * 64 * voices)

structure Voice where
  sample : Option Sample := none
  cursor : Playhead Nat := .literal 0
  volume : Fin 65 := 0
  period : Nat := 0
  target : Nat := 0
  slide : Nat := 0
  glide : Nat := 0
  vibrato : Nat := 0
  phase : Nat := 0
  stride : Stride := .ofScaled 0 (by decide) (by decide)

structure Player where
  voices : Vector Voice 8 := .replicate _ {}
  beat : Nat := 0         -- next tracker tick
  remaining : Nat := 0    -- samples left until that tick

namespace Voice

private def atSample (index : Nat) : Playhead Nat :=
  let position := BoundedFixed.constant (u := .sample) (f := 0) index
  (position.up 16).toNat (by omega)

private def periods : Vector Nat 12 :=
  #v[27392, 25856, 24384, 23040, 21696, 20480, 19328, 18240, 17216, 16256, 15360, 14512]

private def trigger (v : Voice) (event : Cell) : Voice :=
  let sample := event.sample.or v.sample
  let volume := (event.volume.or (event.sample.map (·.snd.volume))).getD v.volume
  let base := { v with sample, volume }
  match event.key, sample with
  | .cut, _ => { base with period := 0, target := 0, volume := 0 }
  | .play octave tone, some ⟨_, s⟩ =>
    let period := min 32767 ((periods.get tone >>> octave) * 8363 / s.c4Rate.val)
    let play (start : Nat) :=
      { base with cursor := atSample start, period, target := period, phase := 0 }
    match event.effect with
    | .glide _ => if v.period > 0 then { base with target := period } else play 0
    | .offset start => play start
    | _ => play 0
  | _, _ => base

private def approach (fromPitch target amount : Nat) :=
  if fromPitch < target then min target (fromPitch + amount)
  else max target (fromPitch - amount)

/-- D/E/F share parameter memory. G and H remember their own rates. -/
def advance (v : Voice) (e : Cell) (tick : Nat) : Voice := Id.run do
  let mut v := if tick == 0 then v.trigger e else v
  let mut pitchBend := (0 : Int)
  let reuse (value previous : Nat) := if value == 0 then previous else value
  match e.effect with
  | .volumeSlide amount =>
    let param := reuse amount v.slide
    let volume : Fin 65 := ⟨min 64 (v.volume.val + param/16 - param%16), by omega⟩
    v := { v with volume, slide := param }
  | .pitchSlide up amount =>
    if tick > 0 && v.period > 0 then
      let param := reuse amount v.slide
      let p := if up then v.period - param*4 else v.period + param*4
      v := { v with period := max 1 (min 32767 p), slide := param }
  | .glide speed =>
    let glide := reuse speed v.glide
    if tick > 0 then v := { v with glide, period := approach v.period v.target (glide*4) }
  | .vibrato rateDepth =>
    let vibrato := reuse rateDepth v.vibrato
    if tick > 0 then
      let depth := BoundedFixed.constant (u := .scalar) (f := 0) ((vibrato % 16)*8)
      pitchBend := ((Trig.sin (.ofSteps (v.phase * 16))).scale depth).down 0 |>.whole
      v := { v with vibrato, phase := (v.phase + vibrato/16) % 64 }
  | _ => pure ()
  let period := ((v.period : Int) + pitchBend).toNat
  let frequency := 14317056 / period
  have limit := Nat.div_le_self 14317056 period
  let stride : Stride := .ofScaled (frequency * 65536 / sampleRate : Nat)
    (Int.natCast_nonneg _) (by unfold sampleRate; omega)
  return { v with stride }

/-- Render one contiguous piece between tracker events. Retain the fractional
    phase when a loop wraps, even if a single step spans several loops. -/
private def render (v : Voice) (n : Nat) : Voice × Vector (Mix 1) n := Id.run do
  let mut result := Vector.replicate n (.ofScaled 0 : Mix 1)
  let some ⟨length, sample⟩ := v.sample | return (v, result)
  let stride := v.stride.toNat
  if stride == .literal 0 then return (v, result)
  let gain := BoundedFixed.ofFin (u := .scalar) (f := 8) v.volume
  let endPos := atSample length
  let mut cursor := v.cursor
  for h : i in [:n] do
    if ¬ cursor < endPos then
      let some loopAt := sample.repeatFrom | break
      let first := atSample loopAt.val
      cursor := first + (cursor - first) % (endPos - first)
    let pos := (cursor.down 0).whole
    if valid : pos < length then
      let byte := sample.pcm.get ⟨pos, valid⟩
      have := byte.toNat_lt
      let signal : BoundedFixed .amplitude 0 (-32768) 32512 :=
        .ofScaled (((byte.toNat : Int) - 128) * 256)
      result := result.set i (signal.scale gain)
    cursor := cursor + stride
  return ({ v with cursor }, result)

end Voice

def Song.boundary (song : Song rowCount) (tick : Nat) : Nat :=
  tick * sampleRate * 5 / (song.tempo.val * 2)

def Song.duration (song : Song rowCount) : Nat :=
  song.boundary (rowCount * song.speed.val)

namespace Player

private def advance (player : Player) (song : Song rowCount) : Player :=
  let t := player.beat
  let voices := match song.rows[t / song.speed.val]? with
    | some row => Vector.zipWith (fun v e => v.advance e (t % song.speed.val)) player.voices row
    | none => .replicate _ {}
  ⟨voices, t+1, song.boundary (t+1) - song.boundary t⟩

/-- Enter a chapter at the same sample as sequential playback. Skipped
    voices advance arithmetically without reading or mixing their PCM. -/
def seek (song : Song rowCount) (sample : Nat) : Player := Id.run do
  let mut p : Player := {}
  let mut left := sample
  for _ in [:rowCount * song.speed.val] do
    if left == 0 then break
    p := p.advance song
    let take := min left (min p.remaining (sampleRate*5/2))
    let count : BoundedFixed .scalar 0 0 (sampleRate*5/2 : Nat) := .ofScaled take
    let voices := p.voices.map fun v =>
      { v with cursor := v.cursor + (v.stride.scale count).toNat }
    p := { p with voices, remaining := p.remaining - take }
    left := left - take
  return p

/-- Even at full gain, four voices per side and 3:1 panning fit signed PCM. -/
private def stereo (fade : Fade) (tracks : Vector (Vector (Mix 1) n) 8) (i : Fin n) : Stereo :=
  let side (parity : Fin 2) : Mix 4 :=
    let voice (j : Fin 4) := (tracks.get ⟨2*j.val + parity.val, by omega⟩).get i
    ((voice 0).add (voice 1)).add ((voice 2).add (voice 3))
  let pan (near far : Mix 4) :=
    let weight (n : Int) := BoundedFixed.constant (u := .scalar) (f := 2) n
    let sum := (near.scale (weight 3)).add (far.scale (weight 1))
    let output : BoundedFixed .amplitude 0 (-32768) 32512 := (sum.scale fade).trunc
    output.toInt16.whole
  let (l, r) := (side 0, side 1)
  ⟨pan l r, pan r l⟩

/-- A video tick can straddle two tracker ticks. Split the mix at that
    exact sample, so the tracker stays independent of screen refresh. -/
def render (player : Player) (song : Song rowCount) (tick : Nat) (gain : Fade := .ofScaled 128) :
    Block tick × Player := Id.run do
  let count := samplesIn tick
  let mut out : Block tick := Vector.replicate count ⟨0, 0⟩
  let mut p := player
  let mut first := 0
  for _ in [:count] do
    if first == count then break
    if p.remaining == 0 then p := p.advance song
    let stop := min count (first + p.remaining)
    let rendered := p.voices.map (·.render (stop - first))
    let voices := rendered.map Prod.fst
    let tracks := rendered.map Prod.snd
    for h : i in [:stop - first] do
      let sample := stereo gain tracks ⟨i, h.upper⟩
      out := out.set (first + i) sample (by have : i < stop - first := h.upper; omega)
    p := { p with voices, remaining := p.remaining - (stop - first) }
    first := stop
  return (out, p)

end Player
end Second.Audio
