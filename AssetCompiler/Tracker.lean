import AssetCompiler.Pattern

open Second Second.Audio

namespace AssetCompiler.Tracker

abbrev File := Bytes 600860

/-- S3M pointers are measured in 16-byte paragraphs. -/
def instrumentOffset (file : File) (i : Fin 54) := file.word (196 + 2*i.val) * 16
def patternOffset (file : File) (i : Fin 77) := file.word (304 + 2*i.val) * 16
def order (file : File) (i : Fin 32) := (file.get ⟨96 + i.val, by omega⟩).toNat

abbrev ValidOrders (data : File) := ∀ i, order data i ≠ 254 → order data i < 77

structure Layout where
  data : File
  header : data.dword 44 = 0x4d524353 ∧ data.word 42 = 2 ∧ data.get 49 = 3 ∧ data.get 50 = 130
  counts : data.word 32 = 100 ∧ data.word 34 = 54 ∧ data.word 36 = 77
  channels : ∀ i : Fin 8, (data.get ⟨64+i.val, by omega⟩).toNat = i.val/2 + 8*(i.val%2)
  orders : ValidOrders data
  instruments : ∀ i, instrumentOffset data i + 80 ≤ 600860
  patterns : ∀ i, patternOffset data i + 1 < 600860

def Layout.instrument (layout : Layout) (i : Fin 54) : Bytes 80 :=
  layout.data.slice (instrumentOffset layout.data i) 80 (layout.instruments i)

def Layout.size (layout : Layout) (i : Fin 77) : Nat :=
  layout.data.word (patternOffset layout.data i) (layout.patterns i)

/-- Resolve the cut's first 32 order slots. 254 is a separator. -/
def Layout.sequence (layout : Layout) : Array (Fin 77) := Id.run do
  let mut out := #[]
  for h : i in [:32] do
    let slot : Fin 32 := ⟨i, h.upper⟩
    if keep : order layout.data slot ≠ 254 then
      out := out.push ⟨order layout.data slot, layout.orders slot keep⟩
  return out

namespace Instrument

def start (h : Bytes 80) := (h.word 14 + (h.get 13).toNat * 65536) * 16
def stop (h : Bytes 80) := if h.get 31 = 1 then h.dword 24 else h.dword 16

/-- Sample pointers, stored lengths and loop ends all refer to the same file.
    Empty instrument slots have no PCM fields to interpret. -/
abbrev Valid (h : Bytes 80) :=
  h.get 0 ≠ 0 →
    (h.get 0 = 1 ∧ h.get 30 = 0 ∧ h.get 31 ≤ 1) ∧
    (start h + h.dword 16 ≤ 600860 ∧ stop h ≤ h.dword 16) ∧
    (h.get 31 = 1 → h.dword 20 < stop h) ∧
    (h.get 28).toNat < 65 ∧ 0 < h.dword 32 ∧ 0 < stop h

def sample (file : File) (h : Bytes 80) (valid : Valid h) : Option Sample :=
  if empty : h.get 0 = 0 then none else
    let ⟨_, extent, loopAt, volume, rate, length⟩ := valid empty
    let pcm := file.slice (start h) (stop h) (by omega)
    let repeatFrom := if loop : h.get 31 = 1 then some ⟨h.dword 20, loopAt loop⟩ else none
    some ⟨stop h, ⟨pcm, repeatFrom, ⟨_, volume⟩, ⟨_, rate⟩, length⟩⟩

end Instrument

structure Module where
  layout : Layout
  instruments : ∀ i, Instrument.Valid (layout.instrument i)
  extents : ∀ i, 2 ≤ layout.size i ∧ patternOffset layout.data i + layout.size i ≤ 600860

def Module.bank (m : Module) : Bank :=
  Vector.ofFn fun i => Instrument.sample m.layout.data (m.layout.instrument i) (m.instruments i)

def Module.pattern (m : Module) (i : Fin 77) : Pattern :=
  let file := m.layout.data
  let src := file.slice (patternOffset file i + 2) (m.layout.size i - 2)
    (by have := m.extents i; dsimp [file]; omega)
  unpack src.data

def Module.blocks (m : Module) : Array Pattern :=
  m.layout.sequence.map m.pattern

/-- Every event in the selected patterns is valid against this instrument bank. -/
structure Score where
  source : Module
  events : ∀ i : Fin source.blocks.size, source.blocks[i].Valid source.bank

def Score.rows (s : Score) : Array Row := Id.run do
  let bank := s.source.bank
  let blocks := s.source.blocks
  let mut rows := #[]
  for h : i in [:blocks.size] do
    rows := rows ++ blocks[i].rows bank (s.events ⟨i, h.upper⟩)
  return rows

def Score.song (s : Score) (count : s.rows.size = 1636) : Song 1636 :=
  ⟨⟨s.rows, count⟩, ⟨3, by decide⟩, ⟨130, by decide⟩⟩

end AssetCompiler.Tracker
