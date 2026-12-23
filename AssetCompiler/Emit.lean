import Std.Data.HashMap.Basic
import Second.Audio.Song
import Second.Effects.Logo

open Second Second.Audio

namespace AssetCompiler.Emit

-- Keep individual vector literals small enough for Lean's elaborator.
def vector (xs : Array String) : String :=
  let chunks := (List.range ((xs.size + 31) / 32)).map fun i =>
    "#v[" ++ String.intercalate "," (xs.extract (32*i) (32*i+32)).toList ++ "]"
  String.intercalate " ++ " chunks

def bytes (data : ByteArray) : String :=
  -- Keep common small values in ASCII. Move quotes, backslashes and control
  -- characters up by 256 to keep every byte a single unescaped scalar.
  let encode (s : String) (b : UInt8) :=
    let c := Char.ofNat (b.toNat + 32)
    s.push (if c == '"' || c == '\\' || c.val >= 127 then Char.ofNat (c.toNat + 256) else c)
  let encoded := data.data.foldl encode ""
  s!"bytes {data.size} \"{encoded}\""

def pixels (p : Pixels w h) : String :=
  s!"(pixels ({bytes ⟨p.toArray⟩}))"

-- Emit the bound proof explicitly. Numerals at a Fin type wrap modulo n.
def fin (x : Fin n) : String := s!"⟨{x.val}, by decide⟩"

def column (limit : Nat) (xs : Array Nat) : String :=
  let literal := xs.foldl (fun s i => s.push (Char.ofNat (0x10000+i))) ""
  s!"(column {xs.size} {limit} \"{literal}\")"

def signed (xs : Array Int) : String :=
  let encoded := xs.map fun x => if -524288 ≤ x then (x+524288).toNat else 1048576
  s!"(integers {xs.size} {column 1048576 encoded})"

def values (xs : Array (Fin n)) := column n (xs.map (·.val))

def u16 (xs : Array UInt16) := s!"(unsigned16 {column 65536 (xs.map (·.toNat))})"
def i16 (xs : Array UInt16) := s!"(signed16 {column 65536 (xs.map (·.toNat))})"

def palette (p : Palette) : String :=
  let v := p.toArray
  s!"(colors {values (v.map (·.r))} {values (v.map (·.g))} {values (v.map (·.b))})"

def rows (name : String) (data : Vector (Array α) n) : String := Id.run do
  let mut start := 0
  let mut terms := #[]
  for xs in data.toArray do
    let stop := start + xs.size
    terms := terms.push s!"row {name} {start} {stop}"
    start := stop
  return vector terms

def picture (name : String) (p : Logo.Picture) : String :=
  s!"def {name} : Logo.Picture := ⟨{pixels p.pixels}, {palette p.palette}⟩\n"

def bankedPicture (name : String) (p : Logo.Picture) : String :=
  s!"def {name} : Logo.BankedPicture := ⟨⟨{pixels p.pixels}, {palette p.palette}⟩, by native_decide⟩\n"

def platform (image : Bytes (320 * 200)) (colors : Palette) : String :=
  s!"def platform : Platform := ⟨pixels ({bytes image.data}), {palette colors}, by native_decide⟩\n"

private def key : Key → String
  | .hold => ".hold"
  | .cut => ".cut"
  | .play octave tone => s!".play {octave} {fin tone}"

private def effect : Effect → String
  | .none => ".none"
  | .breakRow => ".breakRow"
  | .jump order => s!".jump {order}"
  | .setSpeed speed => s!".setSpeed ⟨{speed.val}, by decide⟩"
  | .retrigger param => s!".retrigger {param.toNat}"
  | .arpeggio chord => s!".arpeggio {chord.toNat}"
  | .vibratoSlide amount => s!".vibratoSlide {amount}"
  | .delay n => s!".delay {n}"
  | .volumeSlide n => s!".volumeSlide {n}"
  | .pitchSlide up n => s!".pitchSlide {up} {n}"
  | .glide n => s!".glide {n}"
  | .vibrato n => s!".vibrato {n}"
  | .offset n => s!".offset {n}"

-- Share identical clips, cells and rows. Each reference in the generated score
-- is a Lean constant, so playback needs no table of fallible lookups.
private abbrev ClipKey := ByteArray × Option Nat × Nat × Nat

private structure Score where
  clips : Std.HashMap ClipKey String := {}
  terms : Std.HashMap String String := {}
  declarations : Array String := #[]

private def share (ty term : String) : StateM Score String := do
  let rhs := s!"{ty} := {term}"
  if let some name := (← get).terms[rhs]? then return name
  let name := s!"{ty.toLower}{(← get).terms.size}"
  modify fun s => { s with
    terms := s.terms.insert rhs name
    declarations := s.declarations.push s!"private def {name} : {rhs}\n" }
  return name

private def clip (s : Sample) : StateM Score String := do
  let c := s.snd
  let id := (c.pcm.data, c.repeatFrom.map (·.val), c.volume.val, c.c4Rate.val)
  if let some name := (← get).clips[id]? then return name
  let loopAt := c.repeatFrom.elim "none" fun i => s!"some {fin i}"
  let rate := s!"⟨{c.c4Rate.val}, by decide⟩"
  let name ← share "Sample"
    s!"⟨{s.fst}, ⟨{bytes c.pcm.data}, {loopAt}, {fin c.volume}, {rate}, by decide⟩⟩"
  modify fun st => { st with clips := st.clips.insert id name }
  return name

private def cell (c : Cell) : StateM Score String := do
  let instrument ← match c.sample with
    | none => pure "none"
    | some s => do pure s!"some {← clip s}"
  let volume := c.volume.elim "none" fun v => s!"some {fin v}"
  share "Cell" s!"⟨{key c.key}, {instrument}, {volume}, {effect c.effect}⟩"

private def row (r : Row) : StateM Score String := do
  share "Row" (vector (← r.toArray.mapM cell))

def song (s : Song n) : String :=
  let (rows, score) := (s.rows.toArray.mapM row).run {}
  let timing := s!"⟨{s.speed.val}, by decide⟩ ⟨{s.tempo.val}, by decide⟩ {s.ticks}"
  String.join score.declarations.toList ++
    s!"private def chart : Vector Row {n} := {vector rows}\n" ++
    s!"def song := Song.ofRows chart {timing} (by native_decide)\n"

end AssetCompiler.Emit
