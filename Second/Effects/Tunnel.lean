import Second.Assets
import Second.Scene
import Second.Scanout
import Second.Display

namespace Second.Tunnel

open Scanout

abbrev stores := 71 * 64 * 2
abbrev Trail := Vector (Fin 65536) 64
abbrev History := Vector Trail 71

def initial : History := .replicate _ (.replicate _ 0)

private def palette : Palette := Vector.ofFn fun i =>
  let k := i.val
  if k == 255 then ⟨0, 63, 0⟩
  else if k < 64 || k > 192 then Display.mode13[i]
  else if blank : k ≤ 64 ∨ k = 68 ∨ k = 132 then .black
  else if bright : k < 128 then .gray ⟨128-k, by omega⟩
  else .gray ⟨(192-k)*3/5, by omega⟩

/-- The horizontal test happens before adding the row offset. When it
    fails, the unmodified column still becomes the next erase address.
    Clipped rows instead use a base just past the visible page. -/
inductive Destination where
  | clipped (column : Fin 65536)
  | plot (address : Fin 65536)

def project (p shift : Point) : Destination :=
  let x := (p.1 + shift.1).whole.toFin
  let y := (p.2 + shift.2).whole.toNat
  if h : x.val < 320 then .plot ⟨320 * min y 200 + x.val, by omega⟩
  else .clipped x

private def stroke (writer : Writer stores σ) (slot : Fin 71) (shape : Circle)
    (shift : Point) (ink : UInt8) (old : Trail) : StateM σ Trail :=
  Vector.ofFnM fun i => do
    let k := 2 * (64 * slot.val + i.val)
    writer.write ⟨k,by unfold stores; omega⟩ old[i].val 0
    match project shape[i] shift with
    | .clipped column => return column
    | .plot dst =>
      writer.write ⟨k+1,by unfold stores; omega⟩ dst.val ink
      return dst

/-- The retail loop visits depths 74 through 4. The last two rings
    still erase their old positions even when every point is clipped.
    Trail slots follow traversal order as the last rings leave. -/
def paint (writer : Writer stores σ) (g : Geometry) (t : Fin 1061) (history : History) :
    StateM σ History :=
  let eye := if t.val < 95 then (.ofWhole 0, .ofWhole 0) else g.centers.get ⟨t.val-95,by omega⟩
  let youngest := max 26 (t.val - 957)
  Vector.ofFnM fun slot => do
    let age := youngest + slot.val
    if outside : age > 96 ∨ age > t.val then return history[slot]
    else
      let born := t.val - age
      let (x, y) := g.centers.get ⟨born,by omega⟩
      let shape := g.circles.get ⟨age - 26,by omega⟩
      let ramp := if (born+1) % 16 < 8 then 64 else 128
      let ink := UInt8.ofNatLT (ramp + (10*(100-age) + 6)/13) (by
        unfold UInt8.size
        dsimp [ramp]
        split <;> omega)
      stroke writer slot shape (x - eye.1, y - eye.2) ink history[slot]

def scene (geometry : Geometry) (timing : Vector (Deadline stores) 1061) : Scene 1061 :=
  Scene.stateful (initial, (Vector.replicate _ 0 : Page)) fun t (history,page) =>
    let (next,pages) := (paint (scan timing[t]) geometry t history).run ⟨page,page⟩
    (⟨320,200,pages.visible,palette⟩, next, pages.memory)

end Second.Tunnel
