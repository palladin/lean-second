import AssetCompiler.Waves
import AssetCompiler.Media
import AssetCompiler.Emit
import AssetCompiler.Data
import AssetCompiler.Source

namespace AssetCompiler.Tables
open Second Second.Techno

/-- Each EGA scanline holds the bitplanes side by side. The two maps
    share a center, so reflecting a quadrant completes both circles. -/
def maps (rings : Bytes 24000) (mask : Bytes 8000) : Map × Map := Id.run do
  let mut base := Vector.replicate (640*400) (0 : UInt8)
  let mut overlay := base
  for h : i in [:640*400] do
    let x := min (i%640) (639-i%640)
    let y := min (i/640) (399-i/640)
    let bit (b : UInt8) := (b >>> (7-x%8).toUInt8) &&& 1
    let plane (p : Fin 3) := bit (rings.get ⟨120*y + 40*p.val + x/8, by omega⟩)
    let top := bit (mask.get ⟨40*y + x/8, by omega⟩)
    base := base.set i (plane 0 ||| (plane 1 <<< 1) ||| (plane 2 <<< 2))
    overlay := overlay.set i (top <<< 3)
  return (base, overlay)

private def strip : Pixels 320 200 := Vector.ofFn fun i =>
  let pos := 64 + 80*(i.val/320) + (i.val%320)/8
  let bit (layer : Fin 2) :=
    let byte := Media.starText.get ⟨pos+40*layer.val,by omega⟩
    (byte >>> (7-i.val%8).toUInt8) &&& 1
  (4 : UInt8) ||| bit 0 ||| (bit 1 <<< 1)

@[inline] private def sample (wave : Bytes 65536) (atByte : UInt16) :=
  (wave.get atByte.toFin).toUInt16 ||| ((wave.get (atByte+1).toFin).toUInt16 <<< 8)

private def wave (src : Bytes 65536) :=
  Emit.u16 (Vector.ofFn (fun i : Fin 65536 => sample src i.val.toUInt16)).toArray

def emit : String :=
  let (base, overlay) := maps Source.rings Source.mask
  let cube := Data.regions 223376 Media.cube
  let knots := (cube.slice 0x13894 (2*1088)).words
  let angles := (cube.slice 0x28b10 (2*8192)).words
  let spline := Waves.spline.toArray.map (·.val.toUInt16)
  String.join [
    s!"def rings : Techno.Maps := ⟨{Emit.pixels base}, {Emit.pixels overlay}⟩\n",
    s!"def starStrip : Pixels 320 200 := {Emit.pixels strip}\n",
    s!"def waveX := {wave Media.waveX}\ndef waveY := {wave Media.waveY}\n",
    s!"def knots := {Emit.i16 knots.toArray}\ndef angles := {Emit.i16 angles.toArray}\n",
    s!"def spline := {Emit.i16 spline}\n",
    s!"def plasma : Plasma.Tables := ⟨{Emit.values Waves.narrow.toArray}, {Emit.values Waves.broad.toArray}, ",
    s!"{Emit.values Waves.phase.toArray}, {Emit.values Waves.ramp.toArray}⟩\n"]

end AssetCompiler.Tables
