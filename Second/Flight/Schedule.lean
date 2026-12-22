import Second.Clock
import Second.Flight.Model

namespace Second.Flight.Schedule

abbrev Retrace := Instant .video
abbrev Slot := Fin 4

/-- Only the landing has a leading page with no model on it. -/
inductive Image : Route → Type where
  | pad : Image .landing
  | pose (index : Fin r.frames) : Image r

structure Swap (route : Route) where
  slot : Slot
  latch : Retrace
  image : Image route

/-- The CPU and the display run independently. Each slot has a release
    time. A page retired at interrupt t becomes writable at t + 1. -/
structure Ring where
  writer : Slot := 0
  free : Vector Retrace 4 := .replicate _ 0
  cpu : Retrace := 0
  display : Retrace

private def later (x y : Retrace) : Retrace := ⟨max x.val y.val⟩

def Ring.finish (q : Ring) (cost : Duration .video) : Retrace :=
  later q.cpu q.free[q.writer] + cost

/-- A submission made after interrupt t can first be latched at t + 1.
    The previous page stays visible if the producer misses this retrace. -/
private def Ring.submit (q : Ring) (done : Retrace) (hold : Period .video) : Retrace × Ring :=
  let latch := later q.display done.next
  let previous := q.writer + 3
  (latch, ⟨q.writer + 1, q.free.set previous.val latch.next, done, latch + hold.toDuration⟩)

private def dwell (ticks : Nat) : Period .video := ⟨⟨max 1 ticks⟩, by change 0 < max 1 ticks; omega⟩

/-- The landing feeds the signed lateness into a moving average before
    clamping the dwell time. A missed swap increments the accumulator. -/
def landing (costs : Vector (Duration .video) n) : Array (Swap .landing) := Id.run do
  let mut q : Ring := { display := 16 }
  let mut average : Int := 1
  let mut cursor := 0
  let mut swaps := #[]
  for cost in costs.toArray do
    if h : cursor ≤ Route.landing.frames then
      let image : Image .landing := if zero : cursor = 0 then .pad
        else .pose ⟨cursor-1, by omega⟩
      let done := q.finish cost
      let missed := done.next.since q.display
      average := (average + missed.val + done.val - cursor + 1).tdiv 2
      let hold := dwell average.toNat
      let (latch,next) := q.submit done hold
      swaps := swaps.push (⟨q.writer,latch,image⟩ : Swap .landing)
      cursor := cursor + hold.val
      q := next
    else break
  return swaps

/-- The initial submission primes slot zero and advances the animation
    clock by two. Each subsequent advance rounds lateness up to a whole
    pose. An early draw can repeat a pose, a late one can skip poses. -/
def city (costs : Vector (Duration .video) n) : Array (Swap .city) := Id.run do
  let initial : Ring := { display := 1 }
  let mut q := (initial.submit 0 (dwell 1)).2
  let mut cursor := 0
  let mut swaps := #[]
  for cost in costs.toArray do
    if h : cursor < Route.city.frames then
      let target : Retrace := ⟨2*(cursor+1)⟩
      let done := q.finish cost
      let late := done.next.since target
      let (latch,next) := q.submit done (dwell late.val)
      swaps := swaps.push (⟨q.writer,latch,.pose ⟨cursor,h⟩⟩ : Swap .city)
      cursor := cursor + (late.val+1)/2
      q := next
    else break
  return swaps

/-- Each latch owns a half-open interval ending at the following latch.
    After the last swap the display keeps scanning the same page. -/
def scanout (ticks : Nat) (origin : Retrace) (initial : Image r) (swaps : Array (Swap r)) :
    Vector (Image r) ticks := Id.run do
  let mut out := Vector.replicate ticks initial
  let mut stop := ticks
  for swap in swaps.reverse do
    let start := (swap.latch.since origin).val
    for h : t in [start:min ticks stop] do
      have : t < min ticks stop := h.upper
      out := out.set t swap.image (by omega)
    stop := start
  return out

end Second.Flight.Schedule
