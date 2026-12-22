import AssetCompiler.Data
import AssetCompiler.Pattern

open Second Second.Audio

namespace AssetCompiler.Tracker

/-- The selected order list is a prefix of each module's own directory.
    Both files have 77 patterns, but different banks and table offsets. -/
structure Spec where
  bytes : Nat
  orders : Nat
  instruments : Nat
  slots : Nat
  speed : UInt8
  tempo : UInt8
  selected : slots ≤ orders
  directory : 96 + orders + 2*instruments + 2*77 ≤ bytes

def intro : Spec := ⟨391312, 80, 44, 78, 6, 125, by decide, by decide⟩
def main : Spec := ⟨600860, 100, 54, 99, 3, 130, by decide, by decide⟩

abbrev File (s : Spec) := Bytes s.bytes

/-- S3M pointers are measured in 16-byte paragraphs. -/
def instrumentOffset (s : Spec) (file : File s) (i : Fin s.instruments) :=
  have := s.directory
  file.word (96 + s.orders + 2*i.val) * 16

def patternOffset (s : Spec) (file : File s) (i : Fin 77) :=
  have := s.directory
  file.word (96 + s.orders + 2*s.instruments + 2*i.val) * 16

def order (s : Spec) (file : File s) (i : Fin s.slots) :=
  have := s.directory
  have := s.selected
  (file.get ⟨96 + i.val, by omega⟩).toNat

abbrev ValidOrders (s : Spec) (data : File s) :=
  ∀ i, order s data i ≠ 254 → order s data i ≠ 255 → order s data i < 77

abbrev ValidHeader (s : Spec) (data : File s) : Prop :=
  have := s.directory
  data.dword 44 = 0x4d524353 ∧ data.word 42 = 2 ∧
  data.get ⟨49, by omega⟩ = s.speed ∧ data.get ⟨50, by omega⟩ = s.tempo ∧
  data.word 32 = s.orders ∧ data.word 34 = s.instruments ∧ data.word 36 = 77 ∧
  ∀ i : Fin 8, (data.get ⟨64+i.val, by omega⟩).toNat = i.val/2 + 8*(i.val%2)

structure Layout (s : Spec) where
  data : File s
  header : ValidHeader s data
  orders : ValidOrders s data
  instruments : ∀ i, instrumentOffset s data i + 80 ≤ s.bytes
  patterns : ∀ i, patternOffset s data i + 1 < s.bytes

def Layout.instrument (layout : Layout s) (i : Fin s.instruments) : Bytes 80 :=
  layout.data.slice (instrumentOffset s layout.data i) 80 (layout.instruments i)

def Layout.size (layout : Layout s) (i : Fin 77) : Nat :=
  layout.data.word (patternOffset s layout.data i) (layout.patterns i)

namespace Instrument

def start (h : Bytes 80) := (h.word 14 + (h.get 13).toNat * 65536) * 16
def stop (h : Bytes 80) := if h.get 31 = 1 then h.dword 24 else h.dword 16

/-- Sample pointers, stored lengths and loop ends all refer to the same file.
    Empty instrument slots have no PCM fields to interpret. -/
abbrev Valid (size : Nat) (h : Bytes 80) :=
  h.get 0 ≠ 0 →
    (h.get 0 = 1 ∧ h.get 30 = 0 ∧ h.get 31 ≤ 1) ∧
    (start h + h.dword 16 ≤ size ∧ stop h ≤ h.dword 16) ∧
    (h.get 31 = 1 → h.dword 20 < stop h) ∧
    (h.get 28).toNat < 65 ∧ 0 < h.dword 32 ∧ 0 < stop h

def sample (file : Bytes size) (h : Bytes 80) (valid : Valid size h) : Option Sample :=
  if empty : h.get 0 = 0 then none else
    let ⟨_, extent, loopAt, volume, rate, length⟩ := valid empty
    let pcm := file.slice (start h) (stop h) (by omega)
    let repeatFrom := if loop : h.get 31 = 1 then some ⟨h.dword 20, loopAt loop⟩ else none
    some ⟨stop h, ⟨pcm, repeatFrom, ⟨_, volume⟩, ⟨_, rate⟩, length⟩⟩

end Instrument

structure Module (s : Spec) where
  layout : Layout s
  instruments : ∀ i, Instrument.Valid s.bytes (layout.instrument i)
  extents : ∀ i, 2 ≤ layout.size i ∧ patternOffset s layout.data i + layout.size i ≤ s.bytes

def Module.bank (m : Module s) : Bank s.instruments :=
  Vector.ofFn fun i => Instrument.sample m.layout.data (m.layout.instrument i) (m.instruments i)

def Module.pattern (m : Module s) (i : Fin 77) : Pattern :=
  let file := m.layout.data
  let src := file.slice (patternOffset s file i + 2) (m.layout.size i - 2)
    (by have := m.extents i; dsimp [file]; omega)
  unpack src.data

/-- Keep each pattern's absolute order. Separators (254) and end markers
    (255) occupy slots but have no pattern data. -/
def Module.blocks (m : Module s) : Array (Fin s.slots × Pattern) := Id.run do
  let mut out := #[]
  for h : i in [:s.slots] do
    let slot : Fin s.slots := ⟨i, h.upper⟩
    let id := order s m.layout.data slot
    if keep : id ≠ 254 ∧ id ≠ 255 then
      out := out.push (slot, m.pattern ⟨id, m.layout.orders slot keep.1 keep.2⟩)
  return out

structure Score (spec : Spec) where
  source : Module spec
  events : ∀ i : Fin source.blocks.size, source.blocks[i].2.Valid source.bank

/-- Resolve Bxx jumps at build time. The number of order visits bounds
    expansion of the loop in MUSIC0, including visits to separators. -/
private def Score.arrange (s : Score spec) (first : Fin spec.slots) (visits : Nat) :
    Option (Array Row) := do
  let bank := s.source.bank
  let blocks := s.source.blocks
  let mut rows := #[]
  let mut next := first.val
  for _ in [:visits] do
    if h : next < spec.slots then
      let slot : Fin spec.slots := ⟨next,h⟩
      next := next + 1
      if order spec s.source.layout.data slot == 254 then continue
      let i := blocks.findIdx (·.1 == slot)
      if valid : i < blocks.size then
        let (part, jump) := blocks[i].2.rows bank (s.events ⟨i,valid⟩)
        rows := rows ++ part
        next := jump.getD next
      else failure
    else failure
  return rows

def Score.chart (s : Score spec) (first visits n : Nat)
    (start : first < spec.slots := by decide)
    (valid : (s.arrange ⟨first,start⟩ visits).isSome := by native_decide)
    (count : ((s.arrange ⟨first,start⟩ visits).get valid).size = n := by native_decide) :
    Vector Row n :=
  ⟨(s.arrange ⟨first,start⟩ visits).get valid, count⟩

end AssetCompiler.Tracker
