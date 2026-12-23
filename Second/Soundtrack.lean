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

/-- The bars flash every eight rows at three tracker ticks per row.
    The driver writes two bytes for each stereo pair. -/
def barPeriod : Period .source := DMA.pairPeriod (mainTrack.dmaBytes 24)

/-- The first video refresh is 2,212 source pairs past the DMA origin
    in the retail run. Every cue uses this same absolute sample clock. -/
private def position (t : Instant .video) := DMA.outputAt DMA.firstScan + samplesBetween 0 t

def full : Score 0 69005 :=
  let first := Score.cue 0 7648 intro (position 0)
  let main := Score.cue 7652 33653 mainTrack (position 7652)
  -- The last ramp starts at 127/128 and drops two units per scan.
  -- The final quiet interval starts 43,408,072 capture pairs after
  -- the first scan, inside the output block for refresh 68,986.
  let fade (t : Fin 68987) : Fade := .ofScaled (128 - (2*(t.val-68927) - 1) : Nat)
  let last := Score.cue 33657 68987 reprise (position 33657) (gain := fade)
  let endPair : Instant .output := ⟨43408072 * sampleRate / 44100⟩
  let played := endPair.since (sampleAt 68986)
  first.seq (.rest 7648 7652)
    |>.seq main
    |>.seq (.rest 33653 33657)
    |>.seq (last.finish ⟨played.val, by unfold played endPair; decide⟩)
    |>.seq (.rest 68987 69005)

end Second.Soundtrack
