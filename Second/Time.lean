import Std

namespace Second

def sampleRate := 48000
def milliHz := 70086

/-- Count stereo sample pairs from the start, rounding only the boundary. -/
def sampleAt (tick : Nat) := tick * sampleRate * 1000 / milliHz
def samplesIn (tick : Nat) := sampleAt (tick+1) - sampleAt tick

structure Stereo where
  left : Int16
  right : Int16

abbrev Block (tick : Nat) := Vector Stereo (samplesIn tick)

def pcmBytes (block : Block tick) : ByteArray := Id.run do
  let push (out : ByteArray) (s : Int16) :=
    let bits := s.toUInt16
    (out.push bits.toUInt8).push (bits >>> 8).toUInt8
  let mut out := ByteArray.emptyWithCapacity (4 * block.size)
  for s in block.toArray do out := push (push out s.left) s.right
  return out

end Second
