import Second.Demo
import Second.Headless
import AssetCompiler.Inputs

open Second

private def expect (ok : Bool) (what : String) : IO Unit := do
  unless ok do throw (IO.userError what)

private def position : Pixel := .literal 688128
private def half : Coefficient := .literal 8192
private def byteMax : Fixed .pixel 0 Int8 := .literal 127
private def uncertain : BoundedFixed .world 4 (-32769) 32768 := .ofScaled 0

-- Each of these expressions must remain ill-typed.
#guard_msgs (drop info) in
#check_failure position.raw
#guard_msgs (drop info) in
#check_failure uncertain.raw
#guard_msgs (drop info) in
#check_failure (⟨1⟩ : Pixel)
#guard_msgs (drop info) in
#check_failure (⟨1, by decide, by decide⟩ : BoundedFixed .pixel 0 0 2)
#guard_msgs (drop info) in
#check_failure (Binary.encode 128 : Int8)
#guard_msgs (drop info) in
#check_failure position + (.literal 256 : Shade)
#guard_msgs (drop info) in
#check_failure position + (.literal 256 : Fixed .pixel 8 Int64)
#guard_msgs (drop info) in
#check_failure position + (.literal 65536 : Fixed .pixel 16 Int32)
#guard_msgs (drop info) in
#check_failure position.down 17
#guard_msgs (drop info) in
#check_failure (.literal 1 : Fixed .pixel 32 Int32).down 0
#guard_msgs (drop info) in
#check_failure (.literal 128 : Fixed .pixel 0 Int8)
#guard_msgs (drop info) in
#check_failure byteMax.scale (.literal 2 : Fixed .scalar 0 Int8)
#guard_msgs (drop info) in
#check_failure byteMax.addExact (.literal 1)
#guard_msgs (drop info) in
#check_failure (⟨1, .literal (2^63-1), .literal 1, .literal 0, .literal 0⟩ : Edge).advance
#guard_msgs (drop info) in
#check_failure uncertain.toInt16
#guard_msgs (drop info) in
#check_failure uncertain.toUInt64
#guard_msgs (drop info) in
#check_failure uncertain.toNat
#guard_msgs (drop info) in
#check_failure (.ofScaled 129 : Audio.Fade)
#guard_msgs (drop info) in
#check_failure (.ofScaled 304 : Balls.Speed 1)
#guard_msgs (drop info) in
#check_failure (BoundedFixed.ofInt16 (u := .texture) (f := 0) 0 |>.up 16).neg.toInt32
#guard_msgs (drop info) in
#check_failure (BoundedFixed.ofScaled 0 : BoundedFixed .world 4 0 (2^31)).toInt32
#guard_msgs (drop info) in
#check_failure (BoundedFixed.ofScaled 0 : BoundedFixed .world 4 (-(2^63)-1) 0).toInt64
#guard_msgs (drop info) in
#check_failure uncertain.scale uncertain
#guard_msgs (drop info) in
#check_failure uncertain.ratio uncertain 16
#guard_msgs (drop info) in
#check_failure uncertain.widen (-32768) 32767
#guard_msgs (drop info) in
#check_failure (BoundedFixed.ofScaled 128 : BoundedFixed .pixel 0 (-128) 127)
#guard_msgs (drop info) in
#check_failure Tunnel.scene Embedded.path (Embedded.tunnel.slice 0 35327)
#guard_msgs (drop info) in
#check_failure (fun (p : Pixels 256 256) => Zoom.Portrait.ofTrack p Embedded.title.palette Embedded.path)
#guard_msgs (drop info) in
#check_failure Embedded.tunnel.word 35327
#guard_msgs (drop info) in
#check_failure (fun (clip : Audio.Clip 1) (start : Fin 2) => { clip with repeatFrom := some start })
#guard_msgs (drop info) in
#check_failure (fun (clip : Audio.Clip 1) => { clip with pcm := Embedded.tunnel })

private def arithmetic : IO Unit := do
  let product : Fixed .pixel 30 Int64 := position.scale half
  let result : Pixel := product.down 16
  expect (result == .literal 344064 && result.split == (5, 16384)) "10.5 pixels at half scale"
  let negative : Fixed .pixel 1 Int64 := .literal (-3)
  expect ((negative.down 0).whole == -2 && negative.trunc.whole == -1) "signed rounding"
  expect (negative.split == (-2, 1)) "negative decomposition"
  let big : Fixed .pixel 0 := .literal 127
  let byte : MachineFixed .pixel 8 0 := .literal 127
  expect ((big + .literal 1).whole == 128 && (byte + .literal 1).whole.toInt == -128)
    "carrier semantics"
  let signed : MachineFixed .world 8 1 := .literal (-3)
  expect ((signed.down 0).whole.toInt == -2) "signed BitVec shift"
  let edge : Edge := ⟨7, position, .literal 32768, .literal 256, .literal 64⟩
  expect (edge.advance.x == .literal 720896 && edge.advance.color == .literal 320) "scanline step"

private def intervals : IO Unit := do
  let a : BoundedFixed .shade 8 0 300 := .ofScaled 200
  let b : BoundedFixed .shade 8 (-100) 0 := .ofScaled (-20)
  let sum : BoundedFixed .shade 8 (-100) 300 := a.add b
  let difference : BoundedFixed .shade 8 0 400 := a.sub b
  expect (sum.toInt64 == .literal 180 && difference.toInt32 == .literal 220) "interval sums"
  let input (n : Int) : Option (BoundedFixed .world 2 (-3) 5) := BoundedFixed.ofScaled? n
  expect ((input (-4)).isNone && (input 6).isNone) "reject invalid input"
  for i in [:9] do
    let x := (i : Int) - 3
    let some v := input x | throw (IO.userError "missing valid coordinate")
    for j in [:10] do
      let k := (j : Int) - 7
      let some scalar := (BoundedFixed.ofScaled? k : Option (BoundedFixed .scalar 3 (-7) 2))
        | throw (IO.userError "missing valid scalar")
      let product : BoundedFixed .world 5 (-35) 21 := v.scale scalar
      expect (product.toInt8.split == ((x*k) / 32, Fin.ofNat 32 ((x*k)%32).toNat)) "signed product"
      expect ((product.down 0).whole == x*k / 32 && product.trunc.whole == (x*k).tdiv 32)
        "interval rounding"
  let p := BoundedFixed.constant (u := .pixel) (f := 50) (2^50)
  let k := BoundedFixed.constant (u := .scalar) (f := 50) (2^50)
  let wide := p.scale k
  expect ((wide.down 0).toInt8.whole == 1) "reduce a 101-bit product before storing it"
  let x : BoundedFixed .amplitude 0 (-128) 127 := .ofScaled (-128)
  let y : BoundedFixed .amplitude 0 (-128) 127 := .ofScaled 127
  expect (x.toInt8.whole == -128 && y.toInt8.whole == 127) "inclusive signed endpoints"
  let minimum := (BoundedFixed.ofInt16 (u := .texture) (f := 0) (-32768)).up 16
  expect (minimum.neg.toInt64.split == (32768, 0) && minimum.abs.toInt64.split == (32768, 0))
    "quarter turn at the most negative texture coordinate"
  let hi : Balls.Height := .ofScaled 32767
  let lo : Balls.Height := .ofScaled (-32768)
  let step : Balls.Speed 1 := .ofScaled 1
  expect ((hi.add step.displacement).wrap16.toInt16 == lo.toInt16 &&
          (lo.sub step.displacement).wrap16.toInt16 == hi.toInt16) "signed height wrap"
  let cursor : Playhead Nat := .literal (2^64 - 1)
  expect ((cursor + .literal 1).split == (2^48, 0)) "advance beyond a 64-bit cursor"

private def fullVolume : IO Unit := do
  -- Loop a single byte at a stride of three samples, starting halfway through.
  let voice (byte : UInt8) : Audio.Voice :=
    let pcm : Bytes 1 := ⟨ByteArray.mk #[byte], rfl⟩
    { sample := some ⟨1, ⟨pcm, some 0, 64, ⟨8363, by decide⟩, by decide⟩⟩, volume := 64
      cursor := .literal (2^72 + 32768), stride := .ofScaled (3*65536) (by decide) (by decide) }
  let render (l r : UInt8) (fade : Audio.Fade) :=
    let voices := Vector.ofFn fun i : Fin 8 => voice (if i.val % 2 == 0 then l else r)
    let player : Audio.Player := { voices, remaining := samplesIn 0 }
    player.render ⟨#v[], ⟨3, by decide⟩, ⟨130, by decide⟩⟩ 0 fade
  let check (l r : UInt8) (fade : Audio.Fade) (left right : Int16) := do
    let (audio, next) := render l r fade
    expect (audio.toArray.all fun s => s.left == left && s.right == right) "full-volume panning"
    expect (next.voices[0].cursor.split == (3, 32768)) "loop preserves sub-sample phase"
  check 0 0 (.ofScaled 128) (-32768) (-32768)
  check 255 255 (.ofScaled 128) 32512 32512
  check 0 255 (.ofScaled 128) (-16448) 16192
  check 0 255 (.ofScaled 0) 0 0

namespace AssetTests
open AssetCompiler

-- Mutate a single byte while retaining the length proof.
private def edit (b : Bytes n) (i : Fin n) (v : UInt8) : Bytes n :=
  have size : b.data.data.size = n := b.size_eq
  ⟨⟨b.data.data.set i.val v (by omega)⟩,
    by change (Array.set _ _ _ _).size = n; rw [Array.size_set]; exact size⟩

#guard_msgs (drop info) in
#check_failure (⟨edit Source.track 2 0, by native_decide⟩ : LensTrack)
#guard_msgs (drop info) in
#check_failure (Source.track.slice 0 18863 : Bytes (4 + 2*1430 + 8*2000))
#guard_msgs (drop info) in
#check_failure (⟨edit Source.image 4 0, by native_decide, by native_decide⟩ : Portrait)
#guard_msgs (drop info) in
#check_failure (Source.music.slice 0 128 : Tracker.File)

example : ¬ SixBit ((edit Source.image 16 64).slice 16 768) := by native_decide
example : ¬ SixBit ((edit Source.title 16 64).slice 16 768) := by native_decide
example : ¬ Raster.Valid (Source.title.data.extract 0 44574) := by native_decide
example : ¬ Raster.Valid (Source.title.data.push 0) := by native_decide
example : ¬ Raster.Complete ⟨#[(320,0)], some 127⟩ := by native_decide
example : ¬ Raster.Complete ⟨#[(320,0),(0,1)], none⟩ := by native_decide
example : ¬ Raster.Complete ⟨#[(321,0)], none⟩ := by native_decide

private def bank := score.source.bank
private def looped := score.source.layout.instrument 1
private def emptyLoop :=
  ([24, 25, 26, 27] : List (Fin 80)).foldl (fun h i => edit h i 0) looped

example : ¬ Tracker.ValidOrders (edit Source.music 96 77) := by native_decide
example : ¬ Tracker.Instrument.Valid (edit looped 28 65) := by native_decide
example : ¬ Tracker.Instrument.Valid emptyLoop := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, instrument := 1 } (bank.set 0 none) :=
  by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, instrument := 55 } bank := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, volume := some 65 } bank := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, note := 12 } bank := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, command := 1, argument := 4 } bank :=
  by native_decide

-- A note flag with no following key or instrument leaves a partial packet.
example : (Tracker.unpack ⟨#[0x20 ^^^ 0x0a]⟩).complete = false := by native_decide

end AssetTests

private def visuals (s : Show) : IO Unit := do
  expect (Trig.oscillate (.ofSteps 256) 256 == 256 && Trig.oscillate (.ofSteps (-256)) 256 == -256 &&
          (Trig.cos (.ofSteps 512)).toInt16 == .literal (-256))
    "Q8 quarter turns"
  let plane : Pixels 2 3 := .replicate _ 0
  let marked := Pixels.plot plane 1 2 17
  expect (Pixels.atXY marked 1 2 == 17 && Pixels.plot marked (-1) 1 99 == marked)
    "signed pixel clipping"
  let t := s.timeline
  let first := (t.video.step 0 t.video.start).1
  expect (first.palette.toArray.all (· == Color.white)) "opening flash"
  let (tunnel, _) := t.video.step 534 t.video.start
  expect (tunnel.height == 200 && tunnel.pixels.toArray.all (· == 0)) "tunnel starts at local zero"
  expect (tunnel.palette[128] == Color.gray 38 && tunnel.palette[132] == Color.black)
    "tunnel grey ramp"
  let (dark, trail) := s.tunnel.step 19 s.tunnel.start
  let (ring, _) := s.tunnel.step 20 trail
  expect (dark.pixels.toArray.all (· == 0) &&
          (ring.pixels.toArray.filter (· == 126)).size == 64) "first visible tunnel ring"
  let zoom := (s.zoom.step 37 ()).1
  expect (zoom.width == 160 && zoom.height == 100 && zoom.rgb.size == 48000)
    "native zoom raster"
  let mut particles := Balls.scene.start
  for h : i in [:630] do
    particles := (Balls.scene.step ⟨i, by have : i < 630 := h.upper; omega⟩ particles).2
  let orbit := particles.cloud[75]
  expect (particles.steps == 500 && orbit.x.toInt32 == .literal 14080 &&
          orbit.z.toInt32 == .literal 0 && orbit.y.toInt16 == .literal 3743) "first orbit launch"
  -- Starting with an empty cloud isolates the launch at one local tick.
  let launch (age : Fin 2450) := (Balls.scene.step ⟨130 + age.val, by omega⟩ Balls.scene.start).2
  let vortex := (launch 899).cloud[289]
  expect (vortex.y.toInt16 == .literal 7703) "first vortex launch"
  let scattered := (launch 1699).cloud[251]
  expect (scattered.x.toInt16 == .literal (-14776) && scattered.z.toInt16 == .literal (-12562))
    "first scatter launch"
  let emitted (age : Fin 2450) := (launch age).cloud.toArray.any fun p =>
    p.x.toInt16 != .literal 0 || p.z.toInt16 != .literal 0
  expect (emitted 2358 && !emitted 2359) "final launch before the particle fade"
  let last := (t.video.step 6614 t.video.start).1
  expect (last.palette.toArray.all (· == Color.black)) "final fade"

private def playback (s : Show) : IO Unit := do
  let timeline := s.timeline
  let all := timeline.all
  expect (all.ticks == 6615 && s.song.rows.size == 1636 &&
          s.song.duration == timeline.samples + 27) "cut duration"
  expect (timeline.find? "missing").isNone "unknown chapter"
  let report := Headless.run true (timeline.play s.song all)
  expect (report.frames == all.ticks && report.samples == sampleAt all.ticks) "sample accounting"
  expect (report.peak > 4000 && report.peak < 32767) "signal level"
  let some full := report.audio | throw (IO.userError "missing stereo data")
  expect (full.size == 4 * report.samples) "stereo byte count"
  let mut cursor := 0
  for c in timeline.chapters do
    expect (cursor == c.first) s!"gap before {c.name}"
    let excerpt := Headless.run true (timeline.play s.song c 100)
    let begin := sampleAt c.first
    let stop := sampleAt (c.first + 100)
    expect (excerpt.audio == some (full.extract (4*begin) (4*stop))) s!"audio seek for {c.name}"
    let some frame := excerpt.last | throw (IO.userError "missing video")
    expect (frame.rgb.size == frame.width * frame.height * 3) s!"RGB storage for {c.name}"
    cursor := cursor + c.ticks
  expect (cursor == all.ticks) "coverage"
  IO.println s!"Played {report.frames} frames, {report.samples} stereo samples, peak {report.peak}."

def main : IO Unit := do
  arithmetic
  intervals
  fullVolume
  visuals demo
  playback demo
  IO.println "All tests passed."
