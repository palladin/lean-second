import ShowAssets
import Second.Audio.Score

namespace Second.Soundtrack

open Audio Embedded

/-- The two restarts preserve the DMA countdown. At the switches the
    outgoing modules have advanced by 5,248 and 19,299 tracker ticks. -/
private def opening : DMA := {}
private def middle := opening.after Intro.song 5248
private def ending := middle.after Embedded.song 19299

def intro := Intro.song.onDMA opening
def mainTrack := Embedded.song.onDMA middle
def reprise := Reprise.song.onDMA ending

/-- The first video refresh is 2,212 source pairs past the DMA origin
    in the retail run. Every cue uses this same absolute sample clock. -/
private def position (t : Nat) := DMA.outputAt 2212 + sampleAt t

def full : Score 0 69005 :=
  let first := Score.cue 0 7648 intro (position 0)
  let main := Score.cue 7652 33653 mainTrack (position 7652)
  -- The last 64 gain changes precede twenty silent refreshes.
  let fade (t : Fin 69005) : Fade := .ofScaled (2 * min 64 (68985 - t.val) : Nat)
  let last := Score.cue 33657 69005 reprise (position 33657) (gain := fade)
  first.seq (.rest 7648 7652)
    |>.seq main
    |>.seq (.rest 33653 33657)
    |>.seq last

end Second.Soundtrack
