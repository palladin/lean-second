import Second.Demo
import Second.Headless
import AssetCompiler.Inputs
import AssetCompiler.Flight
import AssetCompiler.Media
import AssetCompiler.Opening
import AssetCompiler.Tables
import AssetCompiler.Tunnel
import AssetCompiler.Timing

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
#check_failure (fun (x : Fixed .pixel 16) (y : Fixed .shade 16) => x + y)
#guard_msgs (drop info) in
#check_failure (fun (x : Fixed .pixel 16) (y : Fixed .pixel 8) => x + y)
#guard_msgs (drop info) in
#check_failure (fun (x : Fixed .pixel 16) (y : Fixed .pixel 16 Nat) => x + y)
#guard_msgs (drop info) in
#check_failure (.literal (2^63-1) : Pixel) + (.literal 1 : Pixel)
#guard_msgs (drop info) in
#check_failure (.literal (2^63-1) : Pixel).addExact (.literal 1)
#guard_msgs (drop info) in
#check_failure (fun (x : MachineFixed .pixel 8 0) => x + x)
#guard_msgs (drop info) in
#check_failure (fun (x : Tunnel.Coordinate) => x + x)
-- A negative subtrahend must not bypass the sum check.
#guard_msgs (drop info) in
#check_failure (.literal (2^63-1) : Pixel) - (.literal (-1) : Pixel)
#guard_msgs (drop info) in
#check_failure -(.literal (-(2^63)) : Pixel)
#guard_msgs (drop info) in
#check_failure (.literal (2^63-1) : Pixel).subExact (.literal (-1))
#guard_msgs (drop info) in
#check_failure (.literal (-(2^63)) : Pixel).subExact (.literal 1)
#guard_msgs (drop info) in
#check_failure (.literal (-(2^63)) : Pixel).negExact
#guard_msgs (drop info) in
#check_failure (fun (x : MachineFixed .pixel 8 0) => x - x)
#guard_msgs (drop info) in
#check_failure (fun (x : MachineFixed .pixel 8 0) => -x)
#guard_msgs (drop info) in
#check_failure (fun (x : Tunnel.Coordinate) => x - x)
#guard_msgs (drop info) in
#check_failure (fun (x : Tunnel.Coordinate) => -x)
#guard_msgs (drop info) in
#check_failure (.literal 0 : Fixed .pixel 0 UInt16).subExact (.literal 1)
#guard_msgs (drop info) in
#check_failure (.literal 1 : Fixed .pixel 0 UInt16).negExact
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
#check_failure (BoundedFixed.ofScaled 0 : BoundedFixed .sample 16 0 (2^64)).toUInt64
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
#check_failure uncertain.divBy 0
#guard_msgs (drop info) in
#check_failure uncertain.divBy (-1)
#guard_msgs (drop info) in
#check_failure uncertain.widen (-32768) 32767
#guard_msgs (drop info) in
#check_failure (BoundedFixed.ofScaled 128 : BoundedFixed .pixel 0 (-128) 127)
#guard_msgs (drop info) in
#check_failure AssetCompiler.Tunnel.geometry AssetCompiler.Source.path (AssetCompiler.Source.tunnel.slice 0 35327)
#guard_msgs (drop info) in
#check_failure (fun (p : Zoom.Portrait) (xs : Vector Zoom.Pose 1999) => { p with motion := xs })
#guard_msgs (drop info) in
#check_failure AssetCompiler.Source.tunnel.word 35327
#guard_msgs (drop info) in
#check_failure (fun (clip : Audio.Clip 1) (start : Fin 2) => { clip with repeatFrom := some start })
#guard_msgs (drop info) in
#check_failure (fun (clip : Audio.Clip 1) => { clip with pcm := AssetCompiler.Source.tunnel })
#guard_msgs (drop info) in
#check_failure Display.Aperture.read .linear (Vector.replicate 65537 (0 : UInt8)) 0
#guard_msgs (drop info) in
#check_failure Tunnel.Destination.plot (64000 : Fin 65536)
#guard_msgs (drop info) in
#check_failure (fun (art : Pam.Art) (pad : Pixels 320 200) => Pam.scene art pad)
#guard_msgs (drop info) in
#check_failure (fun (art : Scroll.Art Scroll.hills) (t : Fin 2024) =>
  Scroll.paint art t)

#guard_msgs (drop info) in
#check_failure (fun (p : Pixels 320 200) => (p : Pixels 160 400))
#guard_msgs (drop info) in
#check_failure (fun (p : Pixels 320 200) => p.reshape 320 400)
#guard_msgs (drop info) in
#check_failure Second.Data.parse ⟨#[1]⟩ (Second.Data.byte ⟨#[2]⟩)
#guard_msgs (drop info) in
#check_failure (set (0 : Fin 3) : Second.Data.Read 2 Unit)
#guard_msgs (drop info) in
#check_failure (withReader (fun b : Bytes 1 => b) Second.Data.byte : Second.Data.Read 1 Nat)
example : Second.Data.parse ⟨#[1,2]⟩ Second.Data.word = some 513 := by native_decide
example : (Second.Data.readAt ⟨#[1]⟩ 1 Second.Data.byte).isNone := by native_decide
example : (Second.Data.parse ⟨#[1,2]⟩ Second.Data.byte).isNone := by native_decide

example [Binary α] (x y : Fixed u 0 α) (h : x.DiffFits y) :
    Binary.decode (x.subExact y h).whole = Binary.decode x.whole - Binary.decode y.whole := h

example [Binary α] (x : Fixed u 0 α) (h : x.NegFits) :
    Binary.decode (x.negExact h).whole = -Binary.decode x.whole := h

private def arithmetic : IO Unit := do
  let product : Fixed .pixel 30 Int64 := position.scale half
  let result : Pixel := product.down 16
  expect (result == .literal 344064 && result.split == (5, 16384)) "10.5 pixels at half scale"
  let negative : Fixed .pixel 1 Int64 := .literal (-3)
  expect ((negative.down 0).whole == -2 && negative.trunc.whole == -1) "signed rounding"
  expect (negative.split == (-2, 1)) "negative decomposition"
  let big : Fixed .pixel 0 := .literal 127
  let count : Fixed .sample 0 Nat := .literal (2^64-1)
  let byte : MachineFixed .pixel 8 0 := .literal 126
  let almost : Fixed .pixel 0 Int64 := .literal (2^63-2)
  expect ((big + .literal 1).whole == 128 && (count + .literal 1).whole == 2^64)
    "unbounded fixed-point sums"
  expect ((byte.addExact (.literal 1)).whole.toInt == 127 &&
    (almost.addExact (.literal 1)).whole == Int64.maxValue) "exact sums at carrier limits"
  let lo : Fixed .pixel 0 Int64 := .ofWhole Int64.minValue
  let hi : Fixed .pixel 0 Int64 := .ofWhole Int64.maxValue
  let near := lo.subExact (.literal (-1))
  expect ((lo.subExact lo).whole == 0 && near.negExact.whole == Int64.maxValue &&
    (hi.negExact.subExact (.literal 1)).whole == Int64.minValue)
    "exact differences and negation at carrier limits"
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
  let wave : BoundedFixed .pixel 1 (-64) 64 := .ofScaled (-31)
  let offset : BoundedFixed .pixel 0 (-2) 2 := (wave.down 0).divBy 15
  expect ((wave.down 0).whole == -16 && offset.whole == -1)
    "ripple shifts down before dividing toward zero"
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
  let limit : BoundedFixed .sample 16 0 (2^64-1) := .ofScaled (2^64-1)
  let cursor : Playhead := limit.toNat
  expect (limit.toUInt64.split == cursor.split) "largest unsigned cursor preserves its fraction"
  expect ((cursor + .literal 1).split == (2^48, 0)) "advance beyond a 64-bit cursor"

private def fullVolume : IO Unit := do
  -- Loop a single byte at a stride of three samples, starting halfway through.
  let voice (byte : UInt8) : Audio.Voice :=
    let pcm : Bytes 1 := ⟨ByteArray.mk #[byte], rfl⟩
    { sample := some ⟨1, ⟨pcm, some 0, 64, ⟨8363, by decide⟩, by decide⟩⟩, volume := 64
      cursor := .literal (2^72 + 32768), stride := .ofScaled (3*65536) (by decide) (by decide) }
  let render (l r : UInt8) (fade : Audio.Fade) (dma : Bool) :=
    let voices := Vector.ofFn fun i : Fin 8 => voice (if i.val % 2 == 0 then l else r)
    let player : Audio.Player := { voices, remaining := ⟨(samplesIn 0).val⟩ }
    let silent := Audio.Song.ofRows #v[] ⟨3, by decide⟩ ⟨130, by decide⟩ 0 (by native_decide)
    player.render (if dma then silent.onDMA {} else silent) 0 fade
  let check (l r : UInt8) (fade : Audio.Fade) (left right : Int16) := do
    let (audio, next) := render l r fade false
    expect (audio.toArray.all fun s => s.left == left && s.right == right) "full-volume panning"
    expect (next.voices[0].cursor.split == (3, 32768)) "loop preserves sub-sample phase"
  check 0 0 (.ofScaled 128) (-32768) (-32768)
  check 255 255 (.ofScaled 128) 32512 32512
  check 0 255 (.ofScaled 128) (-16448) 16192
  check 0 255 (.ofScaled 0) 0 0
  let (loud, next) := render 0 255 (.ofScaled 128) true
  expect (loud.toArray.all fun s => s.left == 32512 && s.right == -32768)
    "DMA lane order and eight-bit saturation"
  expect (next.phase.val == 109221 * (samplesIn 0).val % 262144) "20 to 48 kHz resampling phase"
  let (quiet, _) := render 0 255 (.ofScaled 0) true
  expect (quiet.toArray.all (· == ⟨0,0⟩)) "zero master volume"
  let ramp : Vector Stereo 4 := #v[⟨-120,120⟩,⟨0,0⟩,⟨120,-120⟩,⟨240,-240⟩]
  let resampled := Audio.Mixer.resample 5 0 ramp
  expect (resampled.toArray.map Stereo.left == #[-120,-71,-21,29,79] &&
          resampled.toArray.map Stereo.right == #[120,70,20,-30,-80]) "fractional stereo ramp"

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
#check_failure (⟨edit Source.platform 4 0, by native_decide, by native_decide⟩ : Bitmap)
#guard_msgs (drop info) in
#check_failure (Source.music.slice 0 128 : Tracker.File Tracker.main)

example : ¬ SixBit ((edit Source.platform 16 64).slice 16 768) := by native_decide
-- Reject a bad IFF extent, width, compression method, first run and palette bank.
example : (PBM.decode (edit Source.image 7 0)).isNone := by native_decide
example : (PBM.decode (edit Source.image 21 0)).isNone := by native_decide
example : (PBM.decode (edit Source.image 30 0)).isNone := by native_decide
example : (PBM.decode (edit Source.image 3106 130)).isNone := by native_decide
example : (PBM.decode (edit Source.image 3107 64)).isNone := by native_decide
example : ¬ SixBit ((edit Source.title 16 64).slice 16 768) := by native_decide
example : ¬ Raster.Valid (Source.title.data.extract 0 44574) := by native_decide
example : ¬ Raster.Valid (Source.title.data.push 0) := by native_decide
example : ¬ Raster.Complete ⟨#[(320,0)], some 127⟩ := by native_decide
example : ¬ Raster.Complete ⟨#[(320,0),(0,1)], none⟩ := by native_decide
example : ¬ Raster.Complete ⟨#[(321,0)], none⟩ := by native_decide

private def bank := score.source.bank
private def looped := score.source.layout.instrument ⟨1,by decide⟩
private def emptyLoop :=
  ([24, 25, 26, 27] : List (Fin 80)).foldl (fun h i => edit h i 0) looped

example : ¬ Tracker.ValidOrders Tracker.main (edit Source.music ⟨96,by decide⟩ 77) := by native_decide
example : ¬ Tracker.Instrument.Valid 600860 (edit looped 28 65) := by native_decide
example : ¬ Tracker.Instrument.Valid 600860 emptyLoop := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, instrument := 1 } (bank.set 0 none) :=
  by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, instrument := 55 } bank := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, volume := some 65 } bank := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, note := 12 } bank := by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, command := 1, argument := 0 } bank :=
  by native_decide

-- The first module has a smaller bank and its own order table and extents.
example : ¬ Tracker.ValidOrders Tracker.intro (edit Source.prelude ⟨96,by decide⟩ 77) :=
  by native_decide
example : ¬ Tracker.Event.Valid { channel := 0, instrument := 45 } introduction.source.bank :=
  by native_decide
#guard_msgs (drop info) in
#check_failure (Source.prelude : Tracker.File Tracker.main)
#guard_msgs (drop info) in
#check_failure AssetCompiler.Flight.model (edit Source.model1 36 0)
-- Even a valid palette index can be too high for the face’s ramp.
#guard_msgs (drop info) in
#check_failure AssetCompiler.Flight.model (edit Source.model1 4760 241)
#guard_msgs (drop info) in
#check_failure Opening.explosionArt (edit Source.packets 0 0) Opening.fire
#guard_msgs (drop info) in
#check_failure AssetCompiler.Flight.prepare .landing Embedded.hangar.models
  (edit Source.objects 786 4) Source.scenes Source.flight

-- Corrupt the final byte of each 0xffff terminator. Check the edits
-- outside #check_failure so an invalid index cannot satisfy the test.
private def badLandingPath := edit Source.flight (Fin.last _) 0
private def badCityPath := edit Media.motion (Fin.last _) 0

#guard_msgs (drop info) in
#check_failure AssetCompiler.Flight.prepare .landing Embedded.hangar.models
  Source.objects Source.scenes badLandingPath
#guard_msgs (drop info) in
#check_failure AssetCompiler.Flight.prepare .city City.flight.models
  Media.city Media.directory badCityPath
#guard_msgs (drop info) in
#check_failure AssetCompiler.Flight.prepare .city City.flight.models
  (edit Media.city 786 43) Media.directory Media.motion
#guard_msgs (drop info) in
#check_failure Data.regions 426384 (edit Media.cards 0 0)
#guard_msgs (drop info) in
#check_failure Data.regions 223376 (Media.cube.slice 0 22712)

-- A note flag with no following key or instrument leaves a partial packet.
example : (Tracker.unpack ⟨#[0x20 ^^^ 0x0a]⟩).complete = false := by native_decide

end AssetTests

private def checkVisuals : IO Unit := do
  let s := Second.visuals
  expect (Trig.oscillate (.ofSteps 256) 256 == 256 && Trig.oscillate (.ofSteps (-256)) 256 == -256 &&
          (Trig.cos (.ofSteps 512)).toInt16 == .literal (-256))
    "Q8 quarter turns"
  let plane : Pixels 2 3 := .fill 0
  let marked := Pixels.plot plane 1 2 17
  expect (Pixels.atXY marked 1 2 == 17 && Pixels.plot marked (-1) 1 99 == marked)
    "signed pixel clipping"
  let wide := marked.reshape 3 2
  expect (wide.atXY 2 1 == 17 && wide.toArray == marked.toArray) "explicit raster reshape"
  let t := shortDemo.timeline
  let first := t.video.frameAt 0
  expect (first.palette.toArray.all (· == Color.white)) "opening flash"
  let tunnel := t.video.frameAt 534
  expect (tunnel.height == 200 && tunnel.pixels.toArray.all (· == 0)) "tunnel starts at local zero"
  expect (tunnel.palette[128] == Color.gray 38 && tunnel.palette[132] == Color.black)
    "tunnel grey ramp"
  let (dark, trail) := s.tunnel.step 25 (s.tunnel.stateAt 25)
  let (ring, _) := s.tunnel.step 26 trail
  expect (dark.pixels.toArray.all (· == 0) &&
          ring.pixels.toArray.countP (· == 121) == 64) "first visible tunnel ring at depth 74"
  let face := Lens.scene s.portrait
  let still := face.frameAt 250
  expect (still.pixels.toArray == AssetCompiler.portrait.pixels.toArray) "artist portrait on screen"
  -- The development EXB file has the same palette but lacks the forehead star.
  let atPoint := Pixels.atXY s.portrait.page
  expect (atPoint 166 49 == 9 && atPoint 145 62 == 11 && atPoint 185 62 == 12 &&
          atPoint 153 80 == 15 && atPoint 177 80 == 15) "retail pentagram"
  let lensFrame := face.frameAt
  expect ((lensFrame 1184).rgb.data == still.rgb.data && (lensFrame 1185).rgb.toArray.all (· == 0) &&
          (lensFrame 1186).rgb.toArray.all (· == 255) && (lensFrame 1188).palette[0] == Color.gray 60)
    "portrait hold, blank retrace and rotation flash"
  let zoom := (Zoom.scene s.portrait).frameAt 37
  expect (zoom.rgb.data == (face.frameAt (1185+37)).rgb.data) "short and full zoom share the portrait"
  expect (zoom.width == 160 && zoom.height == 100 && zoom.rgb.data.size == 48000)
    "native zoom raster"
  let simulation := Balls.simulation Embedded.ballScan
  let particles : Balls.Cloud 500 := (simulation.stateAt 500).cloud
  let orbit := particles[62]
  expect (orbit.x.toInt32 == .literal 14080 &&
          orbit.z.toInt32 == .literal 0 && orbit.y.toInt16 == .literal 3743) "first orbit launch"
  -- Starting with an empty cloud isolates the launch at one local tick.
  let launch (age : Fin 2450) : Balls.Cloud (age.val+1) :=
    (simulation.step age {}).2.cloud
  let vortex := (launch 899)[32]
  expect (vortex.y.toInt16 == .literal 7703) "first vortex launch"
  let scattered := (launch 1699)[439]
  expect (scattered.x.toInt16 == .literal (-14776) && scattered.z.toInt16 == .literal (-12562))
    "first scatter launch"
  let emitted (age : Fin 2450) := (launch age).toArray.any fun p =>
    p.x.toInt16 != .literal 0 || p.z.toInt16 != .literal 0
  expect (emitted 2358 && !emitted 2359) "final launch before the particle fade"
  let last := t.video.frameAt 6614
  expect (last.palette.toArray.all (· == Color.black)) "final fade"

  let moving {n : Nat} (scene : Scene n) (a b : Fin n) (label : String)
      (check : Frame → Bool := fun _ => true) := do
    let x := (scene.frameAt a).rgb.data
    let frame := scene.frameAt b
    let y := frame.rgb.data
    expect (x != y && x.data.any (· != 0) && y.data.any (· != 0) && check frame) label
  let wipe := s.glenz.frameAt 480
  expect (wipe.palette[255] == Color.black && wipe.pixels.toArray[0]? == some 255)
    "black edges on the title wipe"
  moving s.glenz 1220 2107 "both glass solids overlap" fun f =>
    f.pixels.toArray.any fun p => p ≥ 16 && p%16 != 0
  let rings (t : Fin 4006) := (s.techno.frameAt t).palette
  expect ((rings 191).toArray.all (· == Color.white)) "rings fade to white"
  expect (rings 277 == rings 286 && rings 286 != rings 287) "palette follows the pan"
  moving s.techno 327 1000 "EGA interference"
  moving s.techno 1733 2890 "rotating bars"
  moving s.techno 3500 3700 "troll enters"
  moving s.panic 0 3 "CRT collapse"
  moving Scroll.forest 420 1310 "mountain text projection"
  moving Scroll.water 950 1500 "water text projection"
  moving face 18 814 "wipe and refracting lens"
  moving s.plasma 342 1181 "plasma palette change"
  moving s.plasma 2800 4130 "texture mapped cube"
  let cube := s.plasma.frameAt 3090
  let row (y : Nat) := cube.pixels.toArray.extract (320*y) (320*(y+1))
  expect (cube.height == 400 && (List.range 133).all (fun n =>
    row (3*n) == row (3*n+1) && row (3*n) == row (3*n+2))) "three scanlines per cube row"
  moving s.finale.ice 97 655 "spring deformation"
  moving Terrain.scene 260 780 "wave field"
  let waves := Timeline.part .sinfld Terrain.scene
  let (page, s₁) := waves.video.step 500 (waves.video.stateAt 500)
  let (held, s₂) := waves.video.step 501 s₁
  let (last, s₃) := waves.video.step 502 s₂
  let (next, _) := waves.video.step 503 s₃
  expect (page.pixels.toArray == held.pixels.toArray && held.pixels.toArray == last.pixels.toArray &&
          last.pixels.toArray != next.pixels.toArray) "three refreshes per terrain page"
  moving s.finale.city 1460 3770 "city and 3D lettering"
  moving s.finale.endLogo 138 581 "closing logo"
  moving Credits.credits 154 5360 "credit cards"
  moving Credits.roll 540 11202 "end scroll"

-- Every smoothly shaded corner needs its own valid normal.
#guard_msgs (drop info) in
#check_failure (fun (ns : Vector (Fin 7) 2) => (Flight.Shading.gouraud ns : Flight.Shading 7 3))
#guard_msgs (drop info) in
#check_failure (fun (ns : Vector (Fin 8) 3) => (Flight.Shading.gouraud ns : Flight.Shading 7 3))
#guard_msgs (drop info) in
#check_failure (fun (view : Geometry.Affine .world .camera) => Flight.Placement.visible view)
#guard_msgs (drop info) in
#check_failure (fun (v : Geometry.Vec .world) (view : Geometry.Affine .model .world) => view.point v)
#guard_msgs (drop info) in
#check_failure Embedded.column 1 4 "A"
#guard_msgs (drop info) in
#check_failure Embedded.column 2 4 "𐀀"
#guard_msgs (drop info) in
#check_failure Embedded.strokes #v[14] #v[13] (⟨⟨#[1]⟩, rfl⟩ : Bytes 1)

-- Equal numbers on different clocks are different positions.
#guard_msgs (drop info) in
#check_failure sampleAt (1 : Instant .tracker)
#guard_msgs (drop info) in
#check_failure ((1 : Instant .video) + (2 : Instant .video))
#guard_msgs (drop info) in
#check_failure ((1 : Instant .output) + (2 : Duration .source))
#guard_msgs (drop info) in
#check_failure Audio.DMA.sourceAt (200 : Instant .source)
#guard_msgs (drop info) in
#check_failure Audio.DMA.refillAtOrAfter (12000 : Instant .output)
#guard_msgs (drop info) in
#check_failure (Audio.Score.rest 0 1).finish (0 : Fin 686)
#guard_msgs (drop info) in
#check_failure (Audio.Score.rest 0 2).finishAt (sampleAt 0)
#guard_msgs (drop info) in
#check_failure (Audio.Score.rest 0 2).finishAt (sampleAt 3)
example (s : Audio.Score 33657 (68986+1)) :
    s.finishAt ⟨43408072 * sampleRate / 44100⟩ = s.finish ⟨242, by decide⟩ := by rfl
#guard_msgs (drop info) in
#check_failure Audio.DMA.advance 0 (sampleAt 1)
#guard_msgs (drop info) in
#check_failure Audio.DMA.pairPeriod 0
#guard_msgs (drop info) in
#check_failure Audio.DMA.pairPeriod 769
#guard_msgs (drop info) in
#check_failure Audio.Player.seek Embedded.song (3 : Instant .source)

-- A step consumes only its own boundary. A cut starts a new local clock.
#guard_msgs (drop info) in
#check_failure (fun (s : Scene 2) => s.step 1 s.start)
#guard_msgs (drop info) in
#check_failure (fun (s : Scene 2) => s.step 0 (s.step 0 s.start).2)
#guard_msgs (drop info) in
#check_failure Terrain.scene.step 1 Terrain.scene.start
#guard_msgs (drop info) in
#check_failure (Balls.simulation Embedded.ballScan).step 4 ((Balls.simulation Embedded.ballScan).stateAt 3)
#guard_msgs (drop info) in
#check_failure (fun (s : Scene 2) => (s.seek 0).render (1 : Fin 2))
#guard_msgs (drop info) in
#check_failure (fun (s : Scene 2) (state : s.State 0) => (state : s.Cursor 0))

example (s : Scene n) (t : Fin n) (cursor : s.Cursor t.castSucc) :
    (cursor.render t).1.image = s.frameAt t ∧ (cursor.render t).2 = s.seek t.succ := by
  rw [Scene.Cursor.render_eq_seek]
  exact ⟨rfl, rfl⟩

-- At the cut both streams deliver the incoming content, even after an empty prefix.
example (a : Scene n) (b : Scene (m+1)) :
    (a.seq b).frameAt ⟨n, by omega⟩ = b.frameAt 0 := by
  simpa only [Fin.natAdd, Fin.val_zero, Nat.add_zero] using a.seq_frameAt_right b 0

example (a : Audio.Score x cut) (b : Audio.Score cut stop) (more : cut < stop) :
    (a.seq b).blockAt cut ⟨a.ordered, more⟩ = b.blockAt cut ⟨Nat.le_refl _, more⟩ :=
  a.seq_blockAt_right b cut ⟨Nat.le_refl _, more⟩

-- Only completed pages can be presented, and only latched pages can be read.
#guard_msgs (drop info) in
#check_failure (fun (b : Display.Bank 8) => b.commit (b.begin 0))
#guard_msgs (drop info) in
#check_failure (fun (b : Display.Bank 8) => (b.begin 0).present)
#guard_msgs (drop info) in
#check_failure (fun (p : Display.Page .ready (0 : Fin 8)) => p.scan)
#guard_msgs (drop info) in
#check_failure (fun (b : Display.Bank 8) (p : Display.Page .ready (0 : Fin 8)) =>
  b.commit (slot := 1) p)

-- A coincident sample count does not make two audio blocks interchangeable.
example : samplesIn 1 = samplesIn 2 := by decide
#guard_msgs (drop info) in
#check_failure (fun (b : Block 1) => (b : Block 2))
#guard_msgs (drop info) in
#check_failure (fun (m : Geometry.Matrix .world .camera 9) (x : Geometry.Vec .model) => m.apply x)
#guard_msgs (drop info) in
#check_failure (fun (f : Geometry.Face 15) => (f : Geometry.Face 14))
#guard_msgs (drop info) in
#check_failure (Chapter.excerpt 7 4 : Chapter (.part .alku 10) 7 11)
#guard_msgs (drop info) in
#check_failure (Chapter.excerpt (edit := .part .alku 10) 7 3 : Chapter (.part .alku 10) 7 9)
#guard_msgs (drop info) in
#check_failure (fun (a : Partition (.part .alku 10) 0 4) (b : Partition (.part .alku 10) 5 10) => a.seq b)
#guard_msgs (drop info) in
#check_failure (fun (a : Partition (.part .alku 10) 0 4) (b : Partition (.part .alku 10) 3 10) => a.seq b)
#guard_msgs (drop info) in
#check_failure (fun (p : Program Unit 1 4) (q : Program Unit 5 7) => p.bind fun _ => q)
#guard_msgs (drop info) in
#check_failure (fun (p : Program Unit 1 4) (q : Program Unit 3 7) => p.bind fun _ => q)
#guard_msgs (drop info) in
#check_failure (fun (s : Show (.part .alku 100)) (c : Chapter (.part .alku 101) 0 101) => s.play c)
#guard_msgs (drop info) in
#check_failure Audio.Score.cue 0 32000 Embedded.song
#guard_msgs (drop info) in
#check_failure Show.mk visuals.timeline ⟨Audio.Score.rest 0 69005⟩
#guard_msgs (drop info) in
#check_failure { Soundtrack.full with score := Audio.Score.rest 0 69005 }
#guard_msgs (drop info) in
#check_failure (fun (m : Bytes 8001) => AssetCompiler.Tables.maps AssetCompiler.Source.rings m)
#guard_msgs (drop info) in
#check_failure (fun (b : Vector (Fin 2049) 8192) => (b : Plasma.Wave))
#guard_msgs (drop info) in
#check_failure (fun (r : Headless.Report false 0 7) => r.pcm)
#guard_msgs (drop info) in
#check_failure (fun (p : Playhead) => p.wrapLoop (⟨5, by decide⟩ : Fin 5))

-- A transition may change module, tempo and bank but never skip or repeat a tick.
#guard_msgs (drop info) in
#check_failure (fun (x : Audio.Score 0 7648) (y : Audio.Score 7649 69005) => x.seq y)
#guard_msgs (drop info) in
#check_failure (fun (x : Audio.Score 0 7648) (y : Audio.Score 7647 69005) => x.seq y)
#guard_msgs (drop info) in
#check_failure (fun (t : Timeline (.part .alku 69004)) => Show.mk t Soundtrack.full)
#guard_msgs (drop info) in
#check_failure Audio.Score.cue 0 7648 Soundtrack.intro (sampleAt 2000)
#guard_msgs (drop info) in
#check_failure Audio.Score.cue 90 89 Embedded.song

#guard_msgs (drop info) in
#check_failure (fun (t : Timeline (.part .alku 69005)) => Show.mk t Soundtrack.full)
#guard_msgs (drop info) in
#check_failure (fun (s : Show (.part .pam 10)) (c : Chapter (.part .alku 10) 0 10) => s.play c)
#guard_msgs (drop info) in
#check_failure (fun (s : Scene 2) => (Timeline.part .pam s).seq (.part .pam s))
#guard_msgs (drop info) in
#check_failure (Plan.part .pam 10).cue .glenz
#guard_msgs (drop info) in
#check_failure (Plan.part .pam 10).cue .pam 10

-- Moving a cut within an edit moves its cue without changing the total duration.
example : ((Plan.part .pam 3).seq (.part .glenz 7) |>.cue .glenz 2).val = 5 := by decide
example : ((Plan.part .pam 5).seq (.part .glenz 5) |>.cue .glenz 2).val = 7 := by decide

private def clocks : IO Unit := do
  let start : Audio.DMA := {}
  expect (start.byteAt Soundtrack.intro 1 == 1033 && Audio.DMA.sourceAt 200 == 128)
    "initial DMA countdown and cell rounding"
  expect (Audio.DMA.sourceAt 5595263 == 2797632 && Audio.DMA.sourceAt 5940544 == 2970272 &&
          Audio.DMA.sourceAt 5988991 == 2994528)
    "both guard bytes at a refill and an ordinary cell edge"
  expect (Soundtrack.barPeriod.toDuration == 9228 && Audio.DMA.refreshes 6 == 1 &&
          Audio.DMA.refreshes (Soundtrack.barPeriod.toDuration + 6) == 33)
    "bar flashes follow the tracker tempo"
  for tick in [0, 1, 7648, 7652, 33653, 33657, 69004] do
    let pos := sampleAt tick
    let (pairs, phase) := Audio.DMA.position pos
    let (count, next) := Audio.DMA.advance phase (samplesIn tick)
    expect (Audio.DMA.position (sampleAt tick.next) == (pairs + count, next))
      "source pair and resampling phase across a video refresh"

#guard_msgs (drop info) in
#check_failure (fun (s : Scene 3) => s.cadence 0)
#guard_msgs (drop info) in
#check_failure (fun (s : Scene 0) => s.cadence 2)

private def transitions : IO Unit := do
  let counter (seed : Nat) : Scene 3 :=
    Scene.stateful seed fun _ n => (.black n 1, n+1)
  let slow := (counter 1).cadence 2 3
  expect ((List.finRange 9).map (fun i => (slow.frameAt i).width) == [1,1,2,2,3,3,3,3,3])
    "seek into repeated pictures and the final hold"
  let empty := (counter 9).take 0
  let scene := (empty.seq ((counter 1).take 2)).seq ((counter 7).seq empty)
  let (a, s₁) := scene.step 0 scene.start
  let (b, s₂) := scene.step 1 s₁
  let (c, s₃) := scene.step 2 s₂
  let (d, s₄) := scene.step 3 s₃
  let (e, _) := scene.step 4 s₄
  expect ([a.width,b.width,c.width,d.width,e.width] == [1,2,7,8,9] &&
          (scene.frameAt 2).width == 7 && (scene.frameAt 4).width == 9)
    "streaming and seeking across a cut and empty scenes"
  let roll : Scene 3 := Scene.series id (fun n => Scene.hold n (.black n 1)) [0,2,0,1,0]
  let (first,next) := roll.step 0 roll.start
  let (held,next) := roll.step 1 next
  let (last,_) := roll.step 2 next
  expect ([first.width,held.width,last.width] == [2,2,1] && (roll.frameAt 2).width == 1)
    "stills with different durations and empty cuts"
  let image : Vector UInt8 2 := #v[23,42]
  let read (mode : Display.Aperture) (addr : Nat) := mode.read image addr (by cases mode <;> decide)
  expect (read .linear 2 == 0 && read .linear 65536 == 23 &&
          read .planar 65536 == 0 && read .planar 262145 == 42)
    "unused video memory is black until the scan address wraps"
  let bank : Display.Bank 2 := .clear
  let built := (bank.begin 1).rasterize fun p => p.set 0 42
  let next := bank.commit built
  expect ((next.latch 0).scan[0] == 0 && (next.latch 1).scan[0] == 42 &&
          (bank.latch 1).scan[0] == 0) "independent write and display addresses"

#guard_msgs (drop info) in
#check_failure (fun (f : TimedFrame 2) (b : Block 1) => Program.present f b)
#guard_msgs (drop info) in
#check_failure (⟨Frame.black 1 1⟩ : TimedFrame 0)
#guard_msgs (drop info) in
#check_failure (fun (r : Headless.Report true 7 7) => r.last (by decide))

private def effects : IO Unit := do
  let frame : Frame := ⟨1, 1, .fill 0, .replicate _ .black⟩
  let silent (t : Nat) : Block t := ⟨.replicate _ ⟨0,0⟩⟩
  let scene := Scene.hold 3 frame
  let picture (t : Fin 3) := (scene.sample t (scene.stateAt t.castSucc)).1
  let p := (Program.present (picture 1) (silent 1)).bind fun _ => Program.present (picture 2) (silent 2)
  let result := Headless.run true p
  expect (result.frames == 2 && result.samples == samplesBetween 1 3) "indexed presentation"
  let stop : Interpreter Option (Progress 1) := {
    present := fun clock _ block =>
      if clock.frames == 1 then none else some (clock.advance block) }
  expect (p.run stop (.start 1)).isNone "cancelled playback must not count as completion"
  let visits ← IO.mkRef (#[] : Array Nat)
  let observer (tag : Nat) (accept : Bool) : Interpreter (OptionT IO) (Progress 1) := {
    present := fun clock _ block => OptionT.mk do
      visits.modify (·.push tag)
      return if accept then some (clock.advance block) else none }
  let pair (a b : Bool) := (observer 1 a).product (observer 2 b)
  let run (a b : Bool) := (p.run (pair a b) (.start 1, .start 1)).run
  expect ((← run false true).isNone && (← visits.get) == #[1]) "left cancellation skips the right observer"
  visits.set #[]
  expect ((← run true false).isNone && (← visits.get) == #[1,2]) "right cancellation skips the next frame"
  visits.set #[]
  expect ((← run true true).isSome && (← visits.get) == #[1,2,1,2]) "observer order on every frame"
  let empty := Headless.run true (Program.pure () : Program Unit 7 7)
  expect (empty.frames == 0 && empty.samples == 0 && empty.last?.isNone) "empty interval"
  let head : Playhead := .literal (42*65536 + 19)
  let looped := head.wrapLoop (3 : Fin 8)
  expect (looped.val.split == (7,19)) "loop with a nonzero start and fractional position"

private def pitchAndLoops : IO Unit := do
  let clip : Audio.Clip 2 := ⟨⟨ByteArray.mk #[255,0],rfl⟩, some 1, 64, ⟨8363,by decide⟩, by decide⟩
  let note : Audio.Cell := { key := .play 4 0, sample := some ⟨2,clip⟩ }
  let start (fx : Audio.Effect) := ({} : Audio.Voice).advance {note with effect := fx} 0
  let last := start (.offset 1)
  let past := start (.offset 2)
  expect (last.cursor.split == (1,0) && last.period > 0 && past.stride.toNat == .literal 0)
    "only an in-range sample offset can start a loop"
  let bend (v : Audio.Voice) (param : UInt8) (t : Nat) :=
    v.advance { effect := .vibrato param } t
  let v := start .none
  let rising := bend (bend v 0x81 1) 0 2
  let held := bend rising 0 0
  let crest := bend held 0 1
  let trough := bend {crest with vibrato.phase := 48} 0 2
  expect (rising.bend == 5 && rising.stride.toNat == held.stride.toNat &&
          crest.bend == 7 && trough.bend == -8) "vibrato continuity and signed extrema"
  let deeper := bend crest 3 2
  let slower := bend deeper 0x20 3
  expect (deeper.vibrato.phase == 32 && deeper.vibrato.speed == 8 &&
          slower.vibrato.phase == 34 && slower.vibrato.depth == 3)
    "vibrato speed and depth have independent memory"
  let target := {note with key := .play 4 7, effect := .glide 8}
  let glide := rising.advance target 0
  let slide := trough.advance { effect := .pitchSlide false 32 } 0
  expect (glide.period == v.period+5 && glide.vibrato.phase == 0 &&
          (glide.advance target 1).period == v.period+5-32 && slide.period == v.period-8)
    "glide and pitch slide depart from the audible period"
  let fresh := trough.advance { note with effect := .pitchSlide true 1 } 0
  expect (fresh.period == v.period && fresh.bend == 0) "fresh note clears the previous pitch bend"
  let down := { note with effect := .volumeSlide 4 }
  expect ((v.advance down 0 (.dma {})).volume == 59 && (v.advance down 0).volume == 60)
    "six-bit DMA volume before the first slide"
  let muted := ({ v with volume := 1 } : Audio.Voice).advance {effect := .volumeSlide 1} 1 (.dma {})
  expect ((muted.advance {effect := .volumeSlide 48} 0 (.dma {})).volume == 0)
    "an upward slide alone cannot restart a silent DMA voice"
  let fadeIn := { note with volume := some 0, effect := .volumeSlide 16 }
  let attack := muted.advance fadeIn 0 (.dma {})
  expect (attack.volume == 1 && (attack.advance fadeIn 1 (.dma {})).volume == 2)
    "a fresh note can fade in from zero on its first tick"
  let high := ({ v with period := 61 } : Audio.Voice).advance {effect := .pitchSlide true 48} 1 (.dma {})
  let higher := high.advance {effect := .pitchSlide true 0} 2 (.dma {})
  expect (high.period == 65405 && higher.period == 65213 &&
          high.stride.toNat == .literal 1353 && higher.stride.toNat == high.stride.toNat)
    "period word wraps before frequency clamping and survives F00"
  let repeatNote := { note with effect := .retrigger 3 }
  let oneShot := { repeatNote with sample := some ⟨2,{ clip with repeatFrom := none }⟩ }
  let retrigger (cell : Audio.Cell) := v.advance cell 0 (.dma {}) 9996224
  let once := retrigger oneShot
  let again := ({ once with repeatAge := 3 } : Audio.Voice).advance oneShot 1 (.dma {}) 9996256
  expect (once.release.isSome && once.release == again.release &&
          (retrigger repeatNote).release.isNone && (again.advance note 0).release.isNone)
    "a retrigger keeps the one-shot deadline and a new note replaces it"

namespace Seek
open Second.Audio

-- A loop followed by an instrument change on a held note.
private def loop : Sample :=
  ⟨2, ⟨⟨⟨#[128, 128]⟩, rfl⟩, some 0, 64, ⟨8363, by decide⟩, by decide⟩⟩

private def oneShot : Sample :=
  ⟨128, ⟨⟨⟨Array.replicate 128 255⟩, by simp [ByteArray.size]⟩,
    none, 64, ⟨8363, by decide⟩, by decide⟩⟩

private def row (e : Cell) : Row := (Vector.replicate 8 ({} : Cell)).set 0 e
private def song : Song 3 :=
  Song.ofRows #v[row { key := .play 4 0, sample := some loop },
                  row { key := .hold, sample := some oneShot }, row {}]
    ⟨1, by decide⟩ ⟨125, by decide⟩ 3 (by native_decide)

private def score := Score.cue 0 3 song (_covers := by native_decide)

/-- Compare every possible splice in a short score, including the two
    blocks on either side of tracker events and DMA releases. -/
private def splices (s : Score 0 n) : IO Unit := do
  let rec check (i : Nat) (cursor : Score.Cursor s i) : IO Unit := do
    if more : i < n then
      let (block,next) := cursor.render more
      let direct := s.seek i ⟨by omega,by omega⟩
      expect (block.values == (direct.render more).1.values) s!"audio seek at tick {i}"
      check (i+1) next
  termination_by n-i
  check 0 (s.seek 0 ⟨by omega,by omega⟩)

private def effects := Song.ofRows
  #v[row {key := .play 4 0, sample := some loop},
     row {key := .play 4 0, sample := some oneShot, effect := .retrigger 2},
     row {key := .play 4 0, sample := some loop, effect := .offset 1},
     row {key := .play 5 0, sample := some oneShot, effect := .offset 128},
     row {key := .play 4 0, sample := some loop}, row {key := .cut}]
  ⟨4,by decide⟩ ⟨125,by decide⟩ 24 (by native_decide)

-- Stress the event clock with two tracker events per source sample.
private def dense := Song.ofRows
  #v[row {key := .play 4 0, sample := some ⟨1, ⟨⟨⟨#[255]⟩, rfl⟩,
    some 0, 64, ⟨8363, by decide⟩, by decide⟩⟩}]
  ⟨3000,by decide⟩ ⟨240000,by decide⟩ 3000 (by native_decide)

-- A split preserves both outputs of the player, including the state at the end.
example (song : Song rows) (start : Instant .output) (a b : Duration .output) (gain : Fade) :
    let p := Player.seek song start
    let (left,next) := p.stream song a gain
    let (right,stop) := next.stream song b gain
    p.stream song (a+b) gain = (left ++ right, stop) :=
  Prod.ext (Player.stream_samples_add song start a b gain) (Player.stream_add song start a b gain)

-- Exercise the compiled implementation of Player.stream_samples_add,
-- including the DMA interpolator's lookahead.
private def splitStream (song : Song rows) (a b : Duration .output) : IO Unit := do
  let start := Player.seek song 1
  let (left, next) := start.stream song a
  let right := (next.stream song b).1
  let together := (start.stream song (a+b)).1
  expect (together == left ++ right) s!"PCM split after {a} output pairs"

def run : IO Unit := do
  splitStream dense 0 97
  splitStream effects 959 4097
  splitStream (effects.onDMA {}) 306 4097
  splitStream (effects.onDMA {}) 4097 0
  let fast := Score.cue 0 2 dense (_covers := by native_decide)
  splices fast
  let block := ((fast.seek 0 ⟨by decide,by decide⟩).render (by decide)).1
  expect (block.toArray.all (·.left != 0)) "coincident tracker events do not consume output samples"
  splices score
  splices (.cue 0 32 effects (_covers := by native_decide))
  splices (.cue 0 32 (effects.onDMA {}) (_covers := by native_decide))
  let (_,atOne) := (score.seek 0 ⟨by decide,by decide⟩).render (by decide)
  let (_,atTwo) := atOne.render (by decide)
  let last := (atTwo.render (by decide)).1
  expect ((last.toArray.countP (·.left != 0)) == 319) "instrument change preserves the loop phase"

end Seek

private def tracker : IO Unit := do
  let song := Embedded.song
  expect (song.rows.size == 5220 && song.ticks == 21052) "tracker schedule"
  let beat (i : Fin 21052) (row speed phase : Nat) := do
    let b := song.beats.get i
    expect (b.row.val == row && b.speed.val == speed && b.phase.val == phase) s!"beat {i.val}"
  beat 6347 2115 3 2
  beat 6348 2116 6 0
  beat 7883 2371 6 5
  beat 7884 2372 3 0
  beat 10284 3172 6 0
  beat 10667 3235 6 5
  let note : Audio.Cell := { volume := some 34, effect := .delay 2 }
  let v : Audio.Voice := { volume := 17, cursor := .literal 131072 }
  expect ((v.advance note 0).volume == 17 && (v.advance note 1).volume == 17 &&
          (v.advance note 2).volume == 34) "SD2 delayed note"
  let q : Audio.Cell := { effect := .retrigger 3 }
  let repeated := (List.range 3).foldl (fun w t => w.advance q t) v
  expect (repeated.cursor == v.cursor && (repeated.advance q 3).cursor == .literal 0)
    "Q03 retrigger"
  let fast : Audio.Voice := { v with repeatAge := 4, cursor := .literal 131091 }
  let quiet := fast.advance { effect := .retrigger 0x74 } 1
  expect (quiet.volume == 8 && quiet.cursor.split == (0,19)) "Q74 volume and phase"
  let combined := ({ v with vibrato := { speed := 8, depth := 1 } } : Audio.Voice).advance
    { effect := .vibratoSlide 1 } 1
  expect (combined.vibrato.phase == 8 && combined.volume == 16) "K01 vibrato with volume slide"
  expect ((song.boundary 4908).val == shortDemo.timeline.samples.val + 27 &&
          demo.timeline.samples == 47259652) "score coverage"

private def introMusic : IO Unit := do
  let intro := Soundtrack.intro
  expect (intro.tempo.val == 120 && intro.speed.val == 6 &&
    intro.rows.size == 996 && intro.ticks == 5976) "opening score"
  expect (intro.boundary 0 == 307 && intro.boundary 1 == 1305 &&
          intro.boundary 4506 == 4504707) "tracker events land on complete DMA cells"
  let voice : Audio.Voice := { volume := 17, period := 1000 }
  let down : Audio.Cell := { effect := .volumeSlide 0xf2 }
  let up : Audio.Cell := { effect := .volumeSlide 0x2f }
  expect ((voice.advance down 0).volume == 15 && (voice.advance down 1).volume == 17 &&
          (voice.advance up 0).volume == 19 && (voice.advance up 1).volume == 17)
    "fine volume slides"
  let fine : Audio.Cell := { effect := .pitchSlide true 0xf1 }
  let extra : Audio.Cell := { effect := .pitchSlide true 0xe3 }
  expect ((voice.advance fine 0).period == 996 && (voice.advance extra 0).period == 997 &&
          (voice.advance fine 1).period == 1000) "fine and extra-fine pitch slides"
  let pause := Headless.run true (demo.play (.excerpt 7648 4))
  expect (pause.samples == samplesBetween 7648 7652 && pause.pcm.toArray.all (· == 0)) "module restart silence"
  -- Compare the score to direct module reads at independently chosen positions.
  let check {n : Nat} (song : Audio.Song n) (t : Nat) (offset : Instant .output) (h : t+1 ≤ 69005) := do
    let player := Audio.Player.seek song offset
    let (block, _) := player.render song ⟨t⟩
    let result := Headless.run true (demo.play (.excerpt t 1 h))
    expect (result.peak > 0 && result.pcm.data == block.pcm.data) s!"module at tick {t}"
  check intro 0 (5309) (by decide)
  check intro 5539 (sampleAt 5539 + (5309 : Duration .output)) (by decide)
  check Soundtrack.mainTrack 8033 (sampleAt 8033 + (5309 : Duration .output)) (by decide)

#guard_msgs (drop info) in
#check_failure (Flight.Schedule.Image.pad : Flight.Schedule.Image .city)
#guard_msgs (drop info) in
#check_failure Flight.Schedule.city #v[(1 : Duration .tracker)]
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.costs 3 "12"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.costs 2 "26"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.passes 1 "0 0"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.passes 1 "4 0\n0 0\n0 0\n0 0"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.passes 1 "0 0 140:3\n0 0\n0 0\n0 0"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.passes 1 "0 2941\n0 0\n0 0\n0 0"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.sweeps 2 8 "0\n9"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.sweeps 2 8 "1"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.sweeps 1 8 "1 2:x"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.sweeps 1 8 "0 1:6 1:7"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.sweeps 1 8 "0 1:6 2:5"
#guard_msgs (drop info) in
#check_failure AssetCompiler.Timing.sweeps 1 8 "0 200:1"
#guard_msgs (drop info) in
#check_failure Glenz.scene Embedded.title Embedded.platform Embedded.forestScan
#guard_msgs (drop info) in
#check_failure Balls.simulation Embedded.tunnelScan
#guard_msgs (drop info) in
#check_failure (⟨1,2,(0 : UInt16)⟩ : Flight.Projected)

private def pageTiming : IO Unit := do
  let slots := Flight.Schedule.landing #v[0,0,0,0,0]
  expect (slots.map (·.slot.val) == #[0,1,2,3,0] &&
          slots.map (·.latch.val) == #[16,17,18,19,26])
    "page retirement, writer stall and signed moving average"
  let trial := Flight.Schedule.city #v[0,4,1,0]
  let index (image : Flight.Schedule.Image .city) := match image with | .pose i => i.val
  expect (trial.map (·.slot.val) == #[1,2,3,0] && trial.map (·.latch.val) == #[2,5,8,9] &&
          trial.map (index ·.image) == #[0,0,2,2])
    "early page, missed swap, late pose skip and slot rollover"
  let land := Flight.Schedule.landing Embedded.landingCosts
  let city := Flight.Schedule.city Embedded.cityCosts
  expect (land.size == 114 && city.size == 2059) "all calibrated submissions consumed"
  let visible := Flight.Schedule.scanout 505 16 .pad land
  let pos := visible.map fun frame => match frame with | .pad => 0 | .pose i => i.val+1
  expect (pos[0] == 0 && pos[22] == 18 && pos[23] == 23 && pos[25] == 24 &&
          pos[26] == 26 && pos[503] == 503) "landing display cadence"
  -- Pose takes a scene boundary, one past the refresh just presented.
  expect (City.pose 34 == 15 && City.pose 35 == 16 &&
          City.pose 516 == 255 && City.pose 517 == 257 && City.pose 3617 == 1800)
    "city repeats, catch-up and final hold"
  let showCity := visuals.finale.city.frameAt
  expect ((showCity 73).height == 400 && (showCity 74).height == 200 &&
          (showCity 73).rgb.data == (showCity 71).rgb.data &&
          (showCity 74).rgb.data == (showCity 76).rgb.data &&
          (showCity 91).palette[251] == Color.white &&
          (showCity 91).palette[252] == Color.gray 61 &&
          (showCity 3895).palette[255] == Color.black &&
          (showCity 3896).palette[255] == Color.gray 4 &&
          (showCity 3911).palette.toArray.all (· == Color.white))
    "VGA stride and sixteen DAC writes starting at index 255"

open Glenz in
private def glassBanks : IO Unit := do
  expect ((Bank.mk 0).index 0 == 16 && (Bank.mk 14).index 15 == 255)
    "glass cannot address the floor bank"
  let some full := allocate? unlit (fun i => i.val < 15)
    | throw (IO.userError "the fifteenth bank must be usable")
  expect (full[14] == .fresh ⟨14⟩ && (allocate? full (fun i => i.val < 16)).isNone)
    "the sixteenth simultaneous face exhausts the glass palette"
  let some recycled := allocate? full (fun i => 0 < i.val && i.val ≤ 15)
    | throw (IO.userError "a culled face must free its bank")
  expect (recycled[0] == .back && recycled[1] == .held ⟨1⟩ && recycled[15] == .fresh ⟨0⟩)
    "retained faces and the first released bank"
  expect ((allocate? recycled (fun i => i.val < 15)).isNone)
    "face zero cannot borrow the bank that face fifteen will release"
  let mut prior := unlit
  let mut peak := 0
  let mut draws := 0
  for r in schedule.toArray do
    match r with
    | .finish => pure ()
    | .draw shape banks =>
      let layout := banks.layout
      draws := draws+1
      for i in List.finRange 24 do
        expect (match prior[i],layout[i] with
          | _, .back => !shape.needsBank i
          | .back, .fresh _ => shape.needsBank i
          | .held a, .held b | .fresh a, .held b => a == b && shape.needsBank i
          | _, _ => false) "glass lease lifetime"
        prior := prior.set i.val layout[i]
        expect (exclusive prior) "exclusive ownership during face traversal"
        peak := max peak (prior.toArray.countP (· != .back))
  expect (draws == 1589 && peak == 13) s!"Glenz used {draws} draws and peaked at {peak} banks"

open Glenz in
private def glassRaster : IO Unit := do
  let t : Triangle := ⟨⟨1,1⟩,⟨8,1⟩,⟨1,4⟩⟩
  let back : Triangle := ⟨t.b,t.a,t.c⟩
  let flat : Triangle := ⟨t.a,t.a,t.c⟩
  let front := (Pose.glass (.replicate _ flat)).needsBank
  expect (t.area == 21 && back.area == -21 && flat.area == 0 && front 0)
    "glass winding includes zero-area faces"
  let wrap : Triangle := ⟨⟨-32768,0⟩,⟨32767,0⟩,⟨0,2⟩⟩
  expect (wrap.area == -2 && brightness 1024 false == 8 && brightness 1024 true == 6 &&
          brightness 65536 true == 0 && brightness 4194304 false == 0)
    "signed projected words and double-word shifts into the light register"
  let first := Edges.triangle {} t 16
  let twice := first.triangle back 16
  expect (first.toggles.atXY 8 1 == 16 && first.toggles.atXY 5 2 == 16 &&
          first.toggles.atXY 1 4 == 0 && twice.toggles == blank &&
          twice.crossings.atXY 5 2 == 2) "Q16 half-open XOR edges"
  expect (platformRow (⟨3,by decide⟩ : Fin 6) == 49) "checkerboard stride truncates before scaling"
  let new := ((blank.set 1 8).set 2 9).set 16000 10
  let partialPage := (scan ⟨blank⟩ ⟨new⟩ ⟨2,#[],rfl⟩).pixels
  expect (partialPage[1] == 8 && partialPage[2] == 0 && partialPage[16000] == 0 &&
          new[16000] == 10) "Glenz samples span writes in linear address order"
  let s := visuals.glenz
  let transfer := s.frameAt 510
  expect ((s.frameAt 509).height == 400 && transfer.height == 200 &&
          transfer.pixels.toArray.countP (· != 0) == 2560 &&
          (s.frameAt 513).rgb.data == transfer.rgb.data)
    "one platform edge for the first four linear scans"
  let hit := s.frameAt 1661
  expect (hit.palette[1] == ⟨2,1,2⟩ && hit.palette[16] == Color.gray 30 &&
          hit.palette[32] == ⟨7,9,19⟩ && hit.pixels.toArray.countP (· != 0) == 22017)
    "glass and checkerboard fade at global tick 9309"
  let (a,state) := s.step 1753 (s.stateAt 1753)
  let (b,state) := s.step 1754 state
  let (c,_) := s.step 1755 state
  expect (a.pixels.toArray == b.pixels.toArray && a.palette != b.palette &&
          b.pixels.toArray != c.pixels.toArray && b.palette == c.palette)
    "a long draw updates the DAC before its page becomes visible"
  expect ((s.frameAt 2916).pixels.toArray.countP (· != 0) == 25959)
    "Glenz scanout during the red polygon at tick 10564"
  let fade := s.frameAt 2981
  let color (y : Nat) := fade.pixels.toArray[320*y+150]?.map fun k => fade.palette[k.toFin]
  expect (color 26 == some ⟨30,0,0⟩ && color 27 == some ⟨29,0,0⟩)
    "the ruby palette switches between adjacent scanlines"

#guard_msgs (drop info) in
#check_failure (get : Scanout.Paint 2 Scanout.Pages)
#guard_msgs (drop info) in
#check_failure (fun (p : Scanout.Visible) => (p : Scanout.Memory))
#guard_msgs (drop info) in
#check_failure (⟨7,#[(2,3),(3,1)],by decide⟩ : Scanout.Sweep 20 5)
#guard_msgs (drop info) in
#check_failure (⟨0,#[(2,3),(2,5)],by decide⟩ : Scanout.Sweep 20 5)
#guard_msgs (drop info) in
#check_failure (fun (s : Glenz.Pose) (l : Glenz.Layout) => Glenz.raster s l)
#guard_msgs (drop info) in
#check_failure (fun (s : Glenz.Pose) (b : Glenz.Assignment s) (t : Glenz.Pose) => Glenz.raster t b)
example : Glenz.exclusive (.replicate _ (.fresh ⟨0⟩)) = false := by native_decide
#guard_msgs (drop info) in
#check_failure (Scanout.timing #v[0] #v[0,0] #v[2,3] #v[4,3] : Scanout.Timing 7 1)

private def dotScanout : IO Unit := do
  let blank : Scanout.Page := .fill 0
  let sweep : Scanout.Sweep 16 := ⟨1,#[(3,9),(5,16)],by decide⟩
  let lines := sweep.lines
  expect (lines.toArray.extract 0 7 == #[1,3,6,9,12,16,16] && lines[199] == 16)
    "integer scanline interpolation rounds down and holds after the last sample"
  let clock : Scanout.Sweep 2 := ⟨1,#[(50,2)],by decide⟩
  let draw : Scanout.Paint 2 Unit := do
    Scanout.Paint.write 0 15999 12
    Scanout.Paint.write 1 15999 13
    Scanout.Paint.write 1 16000 14
    Scanout.Paint.write 1 64000 15
  let before := (Scanout.Sweep.pending.run ⟨blank⟩ draw).2
  let (_,pages) := clock.run ⟨blank⟩ draw
  let after := (Scanout.Sweep.complete.run ⟨blank⟩ draw).2
  expect (before.visible.pixels.toArray == blank.toArray &&
          after.visible.pixels.toArray == pages.memory.pixels.toArray &&
          before.memory.pixels.toArray == pages.memory.pixels.toArray &&
          after.memory.pixels.toArray == pages.memory.pixels.toArray)
    "early, partial and complete sweeps retain the same video memory"
  expect (pages.memory.pixels[15999] == 13 && pages.visible.pixels[15999] == 12 &&
          pages.visible.pixels[16000] == 14 && pages.memory.latched.visible.pixels[15999] == 13)
    "a late write misses the current row and persists into the next refresh"
  let origin : Tunnel.Point := (.ofWhole 0,.ofWhole 0)
  let dx := Tunnel.negWord (.ofWhole 1)
  let dy := Tunnel.subWord (.ofWhole 0) (.ofWhole 1)
  let shifted := Tunnel.project (.ofWhole 1,.ofWhole 2) (dx,dy)
  expect (match shifted with | .plot dst => dst.val == 320 | _ => false)
    "tunnel displacement wraps before clipping"
  let outside := Tunnel.project (.ofWhole 390,.ofWhole 30) origin
  let above := Tunnel.project (.ofWhole 3,.ofWhole 65535) origin
  let corner := Tunnel.project (.ofWhole 319,.ofWhole 199) origin
  expect (match outside, above, corner with
    | .outsideColumn .., .outsideRow .., .plot dst =>
      outside.erase == 390 && above.erase == 64003 && dst == 63999
    | _, _, _ => false) "horizontal and vertical clipping keep distinct erase addresses"
  let tunnel := visuals.tunnel
  let hit := tunnel.frameAt 562
  expect (hit.pixels.toArray.countP (· != 0) == 3575 &&
          hit.pixels.toArray.extract 62 65 == #[0,71,0] &&
          hit.palette[1] == ⟨0,0,42⟩ && hit.palette[255] == ⟨0,63,0⟩)
    "tunnel overlap and retained DAC colors at global tick 11284"
  let (last,state) := tunnel.step 1051 (tunnel.stateAt 1051)
  let (empty,_) := tunnel.step 1052 state
  expect (last.pixels.toArray.countP (· == 133) == 6 && empty.pixels.toArray.all (· == 0))
    "trailing rings clear the page as the last dots leave"
  let balls := visuals.balls
  let lead := balls.frameAt 0
  expect (lead.height == 400 && lead.pixels.toArray.countP (· == 64) == 960 &&
          (balls.frameAt 2).height == 200) "tripled rows during the particle mode change"
  let collision := balls.frameAt 145
  let pos := 320*148+224
  expect (collision.pixels.toArray.extract pos (pos+8) == #[112,87,87,112,87,87,112,87] &&
          collision.palette[255] == ⟨31,0,15⟩) "overlapping shadows at global tick 26301"
  expect (Balls.clippedShadow 0 == 0 && Balls.clippedShadow 63437 == 0xbbbb &&
          Balls.clippedShadow 63459 == 0xbebe)
    "clipped body restores carry a background word into the shadow address"
  let orbit := balls.frameAt 650
  expect (orbit.pixels.toArray.countP (· == 87) == 710 &&
          orbit.pixels.toArray.countP (· != 0) == 32547)
    "particle and shadow coverage at global tick 26806"

private def plasmaScanout : IO Unit := do
  let pass := Plasma.Pass.kOdd.index
  let scan := Embedded.plasmaScan.scan
  expect ((scan 1382)[pass].latch == .interrupted && (scan 1383)[pass].latch == .resumed)
    "a parameter read spans an interrupt and persists into the next field"
  let e : Plasma.Exposure := ⟨.normal,.replicate _ (81*21+10)⟩
  expect (e.rowStores 160 == 21 && e.rowStores 162 == 10 && e.rowStores 164 == 0)
    "full, partial and untouched rows at one write position"
  let frame := visuals.plasma.frameAt
  let strip (f : Frame) (x y : Nat) :=
    let start := y*f.width + x
    f.pixels.toArray.extract start (start+8)
  let entry := frame 80
  expect ((frame 76).height == 200 && (frame 77).height == 400 &&
          (frame 79).palette.toArray.all (· == Color.white) &&
          strip entry 0 61 == #[130,133,130,134,130,134,130,136] &&
          strip entry 0 62 == #[133,131,134,131,134,131,136,131] &&
          strip (frame 81) 0 61 == #[131,133,131,133,131,134,131,134])
    "plasma pass order, alternating lines and two-pixel pan"
  expect ((frame 1112).pixels.toArray.countP (· != 0) == 6*320 &&
          (frame 1113).pixels.toArray.all (· == 0) &&
          (frame 1115).palette.toArray.all (· == Color.black) &&
          (frame 1116).palette[128] == ⟨0,0,2⟩ && (frame 2149).palette[154] == ⟨1,1,0⟩)
    "falling display split and retained low bytes at both palette changes"
  expect (strip (frame 2112) 16 266 == #[127,182,128,180,128,180,129,179])
    "plasma writer during the second drop at global tick 23550"

private def cubeTexture : IO Unit := do
  expect (Cube.texel 1 255 == 37 && Cube.texel 28 65534 == 50)
    "texture displacement carries into the next row and wraps at 64 KiB"
  let step := Cube.latch 0x12345678 true 0xab
  expect (step == 0x1234ab78 && Cube.latch step false 0xcd == 0x1234abcd)
    "alternating output bytes share the U step register"
  let frame := visuals.plasma.frameAt
  expect ((frame 2713).palette.toArray.all (· == Color.black) &&
          (frame 2714).pixels.toArray.all (· == 0) &&
          (frame 2715).pixels.toArray.countP (· != 0) == 698)
    "black transfer at global tick 24152 and first cube projection"
  let spin := frame 3416
  let i := 163*320+102
  expect (spin.pixels.toArray.extract i (i+4) == #[59,59,63,63] &&
          spin.palette[32] == ⟨0,0,53⟩)
    "texture phase, step carry and face illumination during the spin"

private def scanConversion : IO Unit := do
  let base : Fixed .world 0 := .literal 32768
  let wide : Fixed .world 0 := .literal 2147483648
  expect (base.wrapWord.whole == -32768 && wide.wrapDword.whole == -2147483648)
    "signed word and dword wrap"
  let normal : Geometry.Normal .camera := Geometry.normal 16384 0 0
  expect (normal.brightness normal == 255 &&
          normal.brightness (Geometry.normal (-16384) 0 0) == 0 &&
          normal.brightness (Geometry.normal 0 16384 0) == 128) "Q14 lighting and saturation"
  expect ((Flight.Ramp.narrow 240).color 255 == 255 &&
          (Flight.Ramp.wide 225).color 255 == 255 &&
          (Flight.Ramp.wide 32).color 0 == 33) "palette ramp endpoints"
  let dark := Flight.Intensity.index 0
  let light := Flight.Intensity.index 255
  expect (dark.delta light == 256 && (dark.advance (-1)).sample == 255)
    "signed difference of unsigned Q8.8 shades"
  let point (x y : Int) (ink : UInt8) : Flight.Projected := ⟨x,y,.index ink⟩
  let black : Flight.Page := .fill 0
  let window := Flight.Raster.fill black
    #[point (-10) 10 5, point 330 10 5, point 330 190 5, point (-10) 190 5]
  expect (window.atXY 0 25 == 5 && window.atXY 318 173 == 5 &&
          window.atXY 0 24 == 0 && window.atXY 318 174 == 0 && window.atXY 319 25 == 0)
    "half-open clipped viewport"
  let ramp := Flight.Raster.fill black
    #[point 2 25 24, point 10 25 8, point 10 27 8, point 2 27 24]
  expect (ramp.atXY 2 25 == 22 && ramp.atXY 9 25 == 8 && ramp.atXY 10 25 == 0)
    "steep Gouraud spans advance before sampling"
  let turn := Flight.Raster.fill black
    #[point 10 25 7, point 40 36 7, point 28 31 7, point 15 32 7]
  expect (turn.atXY 12 27 == 7 && turn.atXY 26 32 == 0) "stop each edge at the first upward turn"
  let city := Flight.render City.flight (.fill 255)
  let near := city ⟨497,by decide⟩
  let folded := city ⟨1575,by decide⟩
  expect (near.atXY 117 150 == 35 && folded.atXY 183 95 == 151)
    "near clipping and a concave city face"

private def prologue : IO Unit := do
  let s := Second.visuals
  let first := demo.timeline.chapters.take 5
  expect (first.map (·.first) == [0,5539,7094,7473,7648] &&
          first.map (·.chapter.ticks) == [5539,1555,379,175,3074]) "opening cues"
  let frame := s.arrival.landscape.frameAt
  let title := frame 1300
  expect (title.height == 400 && title.rgb.toArray.any (· > 220) &&
          (frame 1000).palette.toArray.all (· == .black)) "title lettering and fade"
  expect ((frame 1491).palette[239] == .white && (frame 1553).palette[239] == .gray 1 &&
          (frame 3448).palette[239] == .gray 62 && (frame 3664).palette[239] == .gray 61)
    "lettering fade endpoints and landscape credit timing"
  expect ((frame 2890).pixels.toArray == (frame 2898).pixels.toArray &&
          (frame 2890).pixels.toArray != (frame 2899).pixels.toArray) "nine-tick pan"
  expect ((frame 5537).height == 400 && (frame 5538).rgb.data == (s.arrival.approach.frameAt 0).rgb.data)
    "landscape to landing palette"
  let change := s.arrival.approach.frameAt 70
  let horizon := (frame 5538).rgb.toArray
  let linear := (s.arrival.approach.frameAt 71).rgb.toArray
  let endOfScan := 183*320*3
  expect (change.height == 400 && (s.arrival.approach.frameAt 71).height == 200 &&
          change.rgb.toArray == linear.extract 0 endOfScan ++ horizon.extract endOfScan horizon.size &&
          (s.arrival.approach.frameAt 73).rgb.toArray == linear)
    "the last sky scan keeps the previous picture below the pad"
  let pad := s.arrival.approach.frameAt 1049
  let ship := s.arrival.approach.frameAt 1120
  let flyby := s.arrival.approach.frameAt 1334
  expect (ship.rgb.data != pad.rgb.data && flyby.rgb.data != pad.rgb.data && flyby.rgb.data != ship.rgb.data) "landing geometry"
  let last := s.arrival.approach.frameAt 1554
  let before := s.impact.frameAt 194
  expect (last.rgb.data == pad.rgb.data && before.rgb.data == last.rgb.data) "PAM inherits the landing pad"
  let impact := Pam.scene Embedded.explosion s.arrival
  expect ((impact.frameAt 195).palette[0] == .gray 62 &&
          (impact.frameAt 204).palette[0] == .gray 31 &&
          (impact.frameAt 205).palette[0] == .gray 15 &&
          (impact.frameAt 357).palette[0] == .gray 45 &&
          (impact.frameAt 358).palette[0] == .gray 55)
    "explosion palette latches"
  for tick in ([200,205,208,317,358] : List (Fin 379)) do
    let pages := impact.stateAt tick.castSucc
    let (image, next) := impact.step tick pages
    expect (next.data.front != pages.data.front && next.data.hidden == pages.data.visible &&
            next.data.visible != pages.data.hidden && image.pixels.toArray == next.data.visible.toArray)
      "alternating explosion pages"
  expect ((s.impact.frameAt 378).palette.toArray.all fun c =>
    c.r.val ≥ 62 && c.g.val ≥ 62 && c.b.val ≥ 62) "explosion flash"
  let logo := demo.timeline.video.frameAt 7647
  let glenz := demo.timeline.video.frameAt 7648
  expect (logo.rgb.data == glenz.rgb.data) "title survives module switch"

private def pixel (f : Frame) (x y : Nat) (index : UInt8) : Bool :=
  if h : x < f.width ∧ y < f.height then
    f.pixels.atXY ⟨x,h.1⟩ ⟨y,h.2⟩ == index
  else false

private def cuts : IO Unit := do
  let s := Second.visuals
  let first := s.arrival.approach.frameAt 74
  let last := s.arrival.approach.frameAt 1553
  expect (pixel first 3 185 210 && pixel first 63 185 208 &&
          (first.rgb.toArray.extract 0 (320*185*3) ==
            (s.arrival.approach.frameAt 77).rgb.toArray.extract 0 (320*185*3)) &&
          pixel last 159 97 7 && pixel last 160 97 239)
    "landing plane conversion and the final plane clear"
  let title := (Logo.title s.title).frameAt
  expect ((title 32).palette[0] == .gray 62 && (title 33).palette[15] == .white &&
          pixel (title 33) 319 111 15 && pixel (title 33) 0 112 0 &&
          (title 33).height == 200 && (title 34).height == 400) "title mode switch"
  let flash := s.techno.frameAt 1258
  expect (pixel flash 2 0 11 && pixel flash 319 199 13 &&
          pixel (s.techno.frameAt 1986) 159 100 11 &&
          (s.techno.frameAt 3406).pixels.toArray.all (· == 0))
    "last ring pan, collapsed bars and CRT handoff"
  let crt := s.panic.frameAt
  let previous := (s.techno.frameAt 4005).rgb.toArray
  let split := crt 0
  let cut := 183*320*3
  expect (split.height == 400 && split.rgb.toArray.extract cut previous.size ==
            previous.extract cut previous.size &&
          (crt 1).height == 200 && (crt 1).rgb.data == (crt 2).rgb.data &&
          (crt 3).height == 200 && pixel (crt 3) 40 84 63)
    "the CRT keeps the old lower rows and palette until the first short scan"
  expect (pixel (crt 60) 160 100 1 && (crt 71).palette[1] == .gray 32 &&
          (crt 91).palette[1] == .gray 31 && (crt 438).palette == Display.mode13)
    "CRT phosphor pulse and reset"
  let entry := s.finale.endLogo.frameAt
  for tick in ([627,628,629] : List (Fin 630)) do
    expect ((entry tick).rgb.toArray.all (· == 0)) "caption setup stays offscreen"
  let roll := Credits.roll.frameAt
  expect (pixel (roll 2) 325 0 3 && pixel (roll 3) 325 399 3 &&
          pixel (roll 23037) 0 13 7 && pixel (roll 23044) 7 14 7 &&
          pixel (roll 23045) 7 14 0) "first scroll row and text cursor"

private def projectionTiming : IO Unit := do
  let forest := Scroll.forest.frameAt
  let water := Scroll.water.frameAt 1637
  expect (pixel (forest 235) 237 39 136 && pixel (forest 1936) 216 89 138 &&
          (forest 2009).pixels.toArray.countP (· != 0) == 68*320 &&
          (forest 2010).palette.toArray.all (· == Color.black) &&
          pixel water 50 34 251 && pixel water 210 69 217)
    "timed projection passes and the cut after line 67"
  let fade := Scroll.water.frameAt 2007
  let shade (y : Nat) := fade.pixels.toArray[320*y+240]?.map fun k => fade.palette[k.toFin]
  expect (shade 0 == some ⟨0,0,22⟩ && shade 20 == some ⟨0,0,31⟩)
    "water displays both generations of the DAC in one frame"
  let face := (Lens.scene visuals.portrait).frameAt
  let flash := face 1188
  expect (pixel (face 514) 101 41 79 && pixel (face 615) 162 42 132 &&
          flash.height == 200 && pixel flash 6 10 57 && pixel flash 232 106 0 &&
          (face 1189).height == 100) "aligned lens words and delayed row doubling"
  expect (pixel (visuals.finale.ice.frameAt 111) 160 393 0 &&
          pixel (visuals.finale.ice.frameAt 212) 160 312 0 &&
          (visuals.finale.ice.frameAt 465).pixels.toArray.countP (· != 0) == 74000)
    "spring cache preserves blank lines and settles at full height"

variable {edit : Plan n}

private def splice (s : Show edit) (c : Chapter edit a b) (cut : Nat) : IO Unit := do
  let part := c.take (cut+45)
  let start := s.play (part.take cut)
  let rest := s.play (part.drop cut)
  let program : Program Unit a part.stop := start.bind fun _ => rest
  let joined := Headless.run true program
  let continuous := Headless.run true (s.play part)
  expect (joined.pcm.data == continuous.pcm.data) s!"audio splice in {c.name}"
  expect (joined.last?.map (·.rgb.data) == continuous.last?.map (·.rgb.data)) s!"video splice in {c.name}"

-- The last and first ticks of adjacent chapters cover both sides of each cut.
private def checkpoints (timeline : Timeline edit) : List (Fin n) :=
  timeline.chapters.flatMap fun ⟨_,_,c⟩ =>
    if h : 0 < c.ticks then
      [c.global ⟨0,h⟩, c.global ⟨c.ticks/2,by omega⟩, c.global ⟨c.ticks-1,by omega⟩].eraseDups
    else []

-- Check the native raster and every palette entry during the same continuous
-- run used for the audio comparisons. No archive or stored video is needed.
private def checkSeeks (video : Scene n) : Interpreter IO (fun _ => List (Fin n)) where
  present {tick} pending picture _ := do
    let frame := picture.image
    match pending with
      | t :: rest => do
        if t.val != tick then pure pending
        else
          let sought := video.frameAt t
          expect (frame.width == sought.width && frame.height == sought.height &&
                  frame.pixels.toArray == sought.pixels.toArray && frame.palette == sought.palette)
            s!"video seek at tick {tick}"
          pure rest
      | [] => pure []

private structure OutputHash where
  video : UInt64
  audio : UInt64

-- Fold the bytes sent to SDL in presentation order. Include the dimensions
-- of every RGB24 raster and preserve the tick boundaries of the S16LE blocks.
private def fingerprint : Interpreter Id (fun _ => OutputHash) where
  present prior picture block :=
    let frame := picture.image
    let video := mixHash (hash (frame.width, frame.height)) (hash frame.rgb.data)
    ⟨mixHash prior.video video, mixHash prior.audio (hash block.pcm.data)⟩

-- Collecting the fingerprint and recording chapter by chapter gives both
-- observers the same result as separate uninterrupted runs.
example [Monad m] [LawfulMonad m] {edit : Plan n} (s : Show edit) :
    (s.perform s.timeline.partition).run
        ((fingerprint.product (Headless.collect (first := 0) true)).lift (m := m))
        (⟨0,0⟩, Headless.start true 0) =
      let full := s.play s.timeline.all
      pure ((), (full.run fingerprint ⟨0,0⟩).2, Headless.run true full) := by
  rw [Show.perform_all, Program.run_lift, Program.run_product]
  rfl

private def playback (s : Show edit) (names : List String) (peak : Nat) (expected : OutputHash) :
    IO Unit := do
  let timeline := s.timeline
  let all := timeline.all
  expect (timeline.chapters.map (·.chapter.name) == names) "chapter order"
  expect (timeline.find? "missing").isNone "unknown chapter"
  let checks := checkpoints timeline
  let review := fingerprint.lift.product <|
    (checkSeeks timeline.video).product (Headless.collect (first := 0) true).lift
  let (_,actual,pending,report) ← (s.play all).run review (⟨0,0⟩, checks, Headless.start true 0)
  expect (actual.video == expected.video)
    s!"Expected RGB24 hash {expected.video} over {n} frames, got {actual.video}"
  expect (actual.audio == expected.audio)
    s!"Expected PCM hash {expected.audio} over {n} frames, got {actual.audio}"
  expect pending.isEmpty "all video seek checkpoints visited"
  expect (report.frames.val == n && report.samples == timeline.samples) "sample accounting"
  expect (report.peak == peak) s!"peak level {report.peak}"
  let full := report.pcm
  expect (full.data.size == 4 * report.samples.val) "stereo byte count"
  let mut cursor := 0
  for ⟨_,_,c⟩ in timeline.chapters do
    expect (cursor == c.first) s!"gap before {c.name}"
    let excerpt := Headless.run true (s.play c)
    let begin := (sampleAt ⟨c.first⟩).val
    let stop := (sampleAt ⟨c.stop⟩).val
    expect (excerpt.samples == c.samples && excerpt.frames.val == c.ticks) s!"duration of {c.name}"
    expect (excerpt.pcm.data == full.data.extract (4*begin) (4*stop))
      s!"audio seek for {c.name}"
    let some frame := excerpt.last? | throw (IO.userError "missing video")
    expect (frame.rgb.data.size == frame.width * frame.height * 3) s!"RGB storage for {c.name}"
    let clip := c.take 41
    let partialReport := Headless.run false (s.play clip)
    expect (partialReport.frames == 41 && partialReport.samples == samplesBetween ⟨c.first⟩ ⟨c.first+41⟩
      && (c.take (c.ticks+1)).stop == c.stop) "chapter clipping"
    if c.name == "pam" then splice s c 243
    if c.name == "techno" then splice s c 1886
    if c.name == "panicend" then splice s c 10
    if c.name == "tunneli" then splice s c 125
    if c.name == "sinfld" then splice s c 320
    if c.name == "u2e" then splice s c 681
    if c.name == "minvball" then splice s c 523
    cursor := c.stop
  expect (cursor == n) "coverage"
  IO.println s!"Played {report.frames} frames, {report.samples} stereo samples, peak {report.peak}. Checked {checks.length} video seeks."

private def reprise : IO Unit := do
  let song := Soundtrack.reprise
  expect (song.rows.size == 3486 && song.ticks == 24774 &&
          song.rows[2589].toArray.any (·.effect == .jump 33)) "MUSIC0 order jump"
  expect (Soundtrack.mainTrack.boundary 0 == 5246480 && song.boundary 0 == 23056479 &&
          song.beats[17432].row.val == 2589 && song.boundary 17432 == 40482458 &&
          song.beats[17438].row.val == 2590 && song.boundary 17438 == 40488449)
    "module onsets, B33 command and first row after the jump"
  let full := demo
  let pause := Headless.run true (full.play (.excerpt 33653 4))
  expect (pause.samples == samplesBetween 33653 33657 && pause.peak == 0) "second restart"
  let expected := Audio.Player.seek song (sampleAt 33950 + (5309 : Duration .output))
  let audio := (expected.render song 33950).1
  let result := Headless.run true (full.play (.excerpt 33950 1))
  expect (result.peak > 0 && result.pcm.data == audio.pcm.data) "MUSIC0 resumes at order 18"
  splice full (.excerpt 33642 500) 15
  splice full (.excerpt 59050 400) 60
  let ending := Headless.run false (full.play (.excerpt 68805 200))
  expect (ending.peak > 0 && ending.frames == 200) "final music rows"
  let finalBlock := Headless.run true (full.play (.excerpt 68986 1))
  let pcm := finalBlock.pcm.data
  expect (finalBlock.peak > 0 && (pcm.extract (4*242) pcm.size).data.all (· == 0))
    "sound stops partway through the final audible block"
  let silence := Headless.run false (full.play (.excerpt 68987 18))
  expect (silence.peak == 0 && silence.last.rgb.toArray.all (· == 0)) "silent exit"

#guard_msgs (drop info) in
#check_failure (fun (picture : Logo.Picture) => City.finale picture picture)

private def lineup : IO Unit := do
  let parts := demo.timeline.chapters
  expect (parts.map (·.first) == [0,5539,7094,7473,7648,10722,11783,15789,16229,18253,
    21438,26156,28728,30802,32862,33647,37559,38189,45955]) "reference cue points"
  expect (parts.map (·.chapter.ticks) == [5539,1555,379,175,3074,1061,4006,440,2024,3185,
    4718,2572,2074,2060,785,3912,630,7766,23050]) "reference lengths"
  expect (City.flight.models.size == 42 && City.flight.instances.size == 57 &&
          City.flight.motion.size == 1801) "city data"
  let lastIce := visuals.finale.ice.frameAt 784
  let firstCity := visuals.finale.city.frameAt 0
  expect (lastIce.rgb.data == firstCity.rgb.data) "ice to city"
  let alternate := Ice.prepare { Embedded.ice with pixels := .fill 23 }
  let cut := City.finale alternate Embedded.logo
  let gap (f : Frame) := f.pixels.toArray.extract 64000 65536
  let retained := gap (cut.endLogo.frameAt 9)
  expect (retained == alternate.settled.pixels.toArray.extract 64000 65536 &&
          retained != gap (visuals.finale.endLogo.frameAt 9) &&
          (cut.city.frameAt 0).pixels.toArray == alternate.settled.pixels.toArray)
    "the closing handoff retains the selected ice picture between VGA pages"
  let sequence := (List.range 21).map fun i =>
    (Credits.credits.frameAt ⟨min 7765 (370*i+150), by change _ < 7766; omega⟩).rgb.data
  expect (sequence.eraseDups.length == 21 && sequence.all (·.data.any (· != 0))) "21 distinct cards"
  let row := Credits.roll.frameAt
  expect ((row 543).pixels.toArray == (row 544).pixels.toArray &&
          (row 543).pixels.toArray != (row 545).pixels.toArray) "scroll cadence"
  let starMusic := Embedded.Hidden.song.onDMA {}
  expect (starMusic.rows.size == 872 && starMusic.ticks == 5648 &&
    starMusic.rows[489].toArray.any (·.effect == .jump 25)) "starfield soundtrack"
  let stars := Headless.run false (hidden.play (hidden.timeline.all.take 1750))
  expect (stars.peak > 1000 && stars.last.pixels.toArray.any (· ≥ 5) &&
    stars.last.pixels.toArray.any (· == 3)) "starfield and text planes"

-- A screen coordinate selects three consecutive bytes in row-major order.
example (f : Frame) (x : Fin f.width) (y : Fin f.height) :
    let i : Fin (f.width * f.height) := ⟨y.val * f.width + x.val, (Pixels.index x y).isLt⟩
    let c := f.palette.get (f.pixels.atXY x y).toFin
    let expand := fun v : Fin 64 => (v.val * 255 + 31) / 63
    ((f.rgb.get ⟨i.val*3, by omega⟩).toNat, (f.rgb.get ⟨i.val*3+1, by omega⟩).toNat,
      (f.rgb.get ⟨i.val*3+2, by omega⟩).toNat) = (expand c.r, expand c.g, expand c.b) := by
  intro i c expand
  exact (congrArg (fun t => (t.1.toNat, t.2.1.toNat, t.2.2.toNat)) (f.rgb_pixel (Pixels.index x y))).trans
    c.bytes_channels

private theorem unpack16 (x : Int16) :
    (x.toUInt16.toUInt8.toNat + 256 * (x.toUInt16 >>> 8).toUInt8.toNat).toUInt16.toInt16 = x := by
  have eq : x.toUInt16.toUInt8.toNat + 256 * (x.toUInt16 >>> 8).toUInt8.toNat = x.toUInt16.toNat := by
    have := x.toUInt16.toNat_lt
    rw [UInt16.toNat_toUInt8, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, show (8 : UInt16).toNat % 16 = 8 by rfl]
    omega
  rw [eq]
  simp

private def decodePair (b : Block tick) (i : Fin (samplesIn ⟨tick⟩).val) : Stereo :=
  let word := fun (lo hi : UInt8) => (lo.toNat + 256 * hi.toNat).toUInt16.toInt16
  let decode := fun bytes : UInt8 × UInt8 × UInt8 × UInt8 =>
    Stereo.mk (word bytes.1 bytes.2.1) (word bytes.2.2.1 bytes.2.2.2)
  decode (b.pcm.get ⟨i.val*4, by omega⟩, b.pcm.get ⟨i.val*4+1, by omega⟩,
    b.pcm.get ⟨i.val*4+2, by omega⟩, b.pcm.get ⟨i.val*4+3, by omega⟩)

private theorem pcm_sampleAt (song : Audio.Song rows) (start : Instant .output) (tick : Nat)
    (gain : Audio.Fade) (i : Fin (samplesIn ⟨tick⟩).val) :
    decodePair ((Audio.Player.seek song start).render song ⟨tick⟩ gain).1 i =
      Audio.Player.sampleAt song (start + (⟨i.val⟩ : Duration .output)) gain := by
  unfold decodePair
  rw [Block.pcm_sample _ i]
  simp only [unpack16]
  exact Audio.Player.stream_get song start (samplesIn ⟨tick⟩) gain i

-- Decode the actual four PCM bytes and compare with the integer equations.
-- The same fade level must account for every pair in the block.
example (song : Audio.Song rows) (start : Instant .output) (tick : Nat) (gain : Audio.Fade) :
    ∃ level : Fin 129, gain = .ofFin level ∧ ∀ i : Fin (samplesIn ⟨tick⟩).val,
      (decodePair ((Audio.Player.seek song start).render song ⟨tick⟩ gain).1 i).channels =
        Audio.MixSpec.output song.timing (Audio.Tracker.inputsAt song)
          (start + (⟨i.val⟩ : Duration .output)) level := by
  obtain ⟨level,rfl⟩ := gain.exists_level
  exact ⟨level, rfl, fun i => by rw [pcm_sampleAt, Audio.Player.sampleAt_spec]⟩

-- A single negative impulse distinguishes the two pan laws and exercises
-- rounding between a negative DMA pair and the subsequent silence.
private def impulse : Audio.MixSpec.Inputs :=
  fun i => if i = 0 then ⟨64,0⟩ else Audio.MixSpec.silent

example : Audio.MixSpec.continuous impulse 128 = (-6144,-2048) := by decide
example : Audio.MixSpec.continuous (fun _ => ⟨1,127⟩) 1 = (0,0) := by decide
example : Audio.MixSpec.dma impulse 128 = (0,-16384) := by decide
example : Audio.MixSpec.output (.dma {})
    (fun t => if t.val = 0 then impulse else fun _ => Audio.MixSpec.silent) 1 128 =
      (0,-9558) := by decide
example : Audio.MixSpec.dma (fun i => ⟨64, if i.val % 2 = 0 then 0 else 255⟩) 128 =
    (32512,-32768) := by decide

-- Every named cue must show the expected scene for its entire duration,
-- independently of the choice of artwork.
example (s : Visuals) :
    let editOf := fun {n} {p : Plan n} (_ : Show p) => p
    let full := editOf demo
    let short := editOf shortDemo
    s.timeline.Shows (full.cue .alku).val s.arrival.landscape ∧
    s.timeline.Shows (full.cue .u2a).val s.arrival.approach ∧
    s.timeline.Shows (full.cue .pam).val s.impact ∧
    s.timeline.Shows (full.cue .beglogo).val (Logo.title s.title) ∧
    s.timeline.Shows (full.cue .glenz).val s.glenz ∧
    s.timeline.Shows (full.cue .tunneli).val s.tunnel ∧
    s.timeline.Shows (full.cue .techno).val s.techno ∧
    s.timeline.Shows (full.cue .panicend).val s.panic ∧
    s.timeline.Shows (full.cue .mntscrl).val Scroll.forest ∧
    s.timeline.Shows (full.cue .lnszoom).val (Lens.scene s.portrait) ∧
    s.timeline.Shows (full.cue .plzpart).val s.plasma ∧
    s.timeline.Shows (full.cue .minvball).val (s.balls.take 2572) ∧
    s.timeline.Shows (full.cue .rayscrl).val Scroll.water ∧
    s.timeline.Shows (full.cue .sinfld).val Terrain.scene ∧
    s.timeline.Shows (full.cue .jplogo).val s.finale.ice ∧
    s.timeline.Shows (full.cue .u2e).val s.finale.city ∧
    s.timeline.Shows (full.cue .endlogo).val s.finale.endLogo ∧
    s.timeline.Shows (full.cue .cred).val Credits.credits ∧
    s.timeline.Shows (full.cue .endscrl).val Credits.roll ∧
    s.short.Shows (short.cue .beglogo).val ((Logo.reveal s.title 42 : Scene 534).fadeOut 48) ∧
    s.short.Shows (short.cue .tunneli).val s.tunnel ∧
    s.short.Shows (short.cue .lnszoom).val (Zoom.scene s.portrait) ∧
    s.short.Shows (short.cue .minvball).val (s.balls.map fun t frame =>
      if t.val < 32 then frame.tint (.blend .white (128 - 4*t.val)) else frame) ∧
    s.short.Shows (short.cue .endlogo).val ((Logo.reveal s.finale.logo 47 : Scene 440).fadeOut 64) ∧
    hidden.timeline.Shows ((editOf hidden).cue .ddstars).val Stars.scene := by
  unfold Visuals.timeline Visuals.short
  repeat' apply And.intro
  all_goals repeat first | exact .whole | exact .right .whole | apply Timeline.Shows.left

def main : IO Unit := do
  arithmetic
  intervals
  fullVolume
  checkVisuals
  clocks
  transitions
  effects
  pitchAndLoops
  Seek.run
  tracker
  introMusic
  reprise
  pageTiming
  glassBanks
  glassRaster
  dotScanout
  plasmaScanout
  cubeTexture
  scanConversion
  prologue
  cuts
  projectionTiming
  lineup
  splice demo (.excerpt 7643 500) 5
  splice demo (.excerpt 7643 500) 9
  playback shortDemo ["beglogo", "tunneli", "lnszoom", "minvball", "endlogo"] 24549
    ⟨10433434344064083706, 12964068365507264699⟩
  playback hidden ["ddstars"] 32768 ⟨16614936977034546141, 2491770789015362757⟩
  playback demo ["alku", "u2a", "pam", "beglogo", "glenz", "tunneli", "techno",
    "panicend", "mntscrl", "lnszoom", "plzpart", "minvball", "rayscrl", "sinfld",
    "jplogo", "u2e", "endlogo", "cred", "endscrl"] 32768
    ⟨17700963069473908486, 17138919925257709760⟩
  IO.println "All tests passed."
