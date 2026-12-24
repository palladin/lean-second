import ShowAssets
import Second.Audio.Score
import Second.Show

namespace Second

/-- A soundtrack belongs to the edit whose cuts define its cues. -/
structure Soundtrack (edit : Plan ticks) where
  private mk ::
  score : Audio.Score 0 ticks

namespace Soundtrack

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

/-- The first restart begins at the Glenz cut. The second begins six
    refreshes into the flight. Both leave four silent refreshes. -/
def full : Soundtrack Visuals.fullPlan :=
  let plan := Visuals.fullPlan
  let pause := (plan.cue .glenz).val
  let resumeAt := (plan.cue .glenz 4).val
  let restart := (plan.cue .u2e 6).val
  let repriseAt := (plan.cue .u2e 10).val
  let first := Score.cue 0 pause intro (position 0)
  let main := Score.cue resumeAt restart mainTrack (position ⟨resumeAt⟩)
  -- The final quiet interval starts 43,408,072 capture pairs after
  -- the first scan, inside the last audible output block.
  let finalTick := (plan.cue .endscrl 23031).val
  let fade (t : Fin (finalTick+1)) : Fade :=
    .ofScaled (128 - (2*(t.val-(finalTick-59)) - 1) : Nat)
  let last := Score.cue repriseAt (finalTick+1) reprise (position ⟨repriseAt⟩) (gain := fade)
  let endPair : Instant .output := ⟨43408072 * sampleRate / 44100⟩
  ⟨first.seq (.rest pause resumeAt)
    |>.seq main
    |>.seq (.rest restart repriseAt)
    |>.seq (last.finishAt endPair)
    |>.seq (.rest (finalTick+1) _)⟩

private def shortFade {n : Nat} (t : Fin n) : Audio.Fade :=
  .ofScaled (min 128 (n - 1 - t.val) : Nat)

def short : Soundtrack Visuals.shortPlan :=
  ⟨.cue 0 _ Embedded.song (gain := shortFade)⟩

def hidden : Soundtrack (.part .ddstars 8000) :=
  ⟨.cue 0 _ (Embedded.Hidden.song.onDMA {})⟩

end Soundtrack
end Second
