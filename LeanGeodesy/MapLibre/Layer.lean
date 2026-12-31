import LeanGeodesy.MapLibre.Stream

/-!
# A layer of a MapLibre tile, from its bytes

A layer has a name, the size of its grid, and columns: first what each column is, then what it holds.
One column has the shapes, at most one has numbers of the features, and the others have properties.

* `readBody_of`: **a layer is read back from its bytes, whatever choices the writer made** for the coding
  of each stream, for strings with or without a dictionary or with one shared by several columns, for
  vertices as steps, with a dictionary, or with codes along the Z-order curve, and for the order of the
  columns and of the streams with shapes.
* `readTile_of`: **the same for a tile**, with layers of unknown formats between them.
* `Layer.Good`: what a layer has to satisfy; the reader refuses every other one.

`IsBody L w` says that the bytes `w` are one of the ways to write the layer `L`.  Version 1 of the
format is covered but for FastPFOR, FSST, triangles, and vertices stored without steps.
-/

namespace Geodesy.MapLibre

open Elevation (writeVarint)

/-! ### What a layer is -/

/-- The kinds of a column with one value for each feature. -/
inductive Kind
  | id32 | id64 | bool | int32 | uint32 | int64 | uint64 | float32 | float64 | text
deriving DecidableEq

/-- The number of the kind, when no value is missing. -/
def Kind.code : Kind → ℕ
  | .id32 => 0
  | .id64 => 2
  | .bool => 10
  | .int32 => 16
  | .uint32 => 18
  | .int64 => 20
  | .uint64 => 22
  | .float32 => 24
  | .float64 => 26
  | .text => 28

/-- The kind that a number means. -/
def Kind.ofCode : ℕ → Option Kind
  | 0 => some .id32
  | 2 => some .id64
  | 10 => some .bool
  | 16 => some .int32
  | 18 => some .uint32
  | 20 => some .int64
  | 22 => some .uint64
  | 24 => some .float32
  | 26 => some .float64
  | 28 => some .text
  | _ => none

/-- Is it a column with numbers of the features? -/
def Kind.isId (k : Kind) : Bool := k = .id32 || k = .id64

/-- The values that are there: bits, words of 32 or 64 bits, or strings. -/
inductive Values
  | bits (l : List Bool)
  | words32 (l : List (BitVec (8 * 4)))
  | words64 (l : List (BitVec (8 * 8)))
  | strings (l : List (List ℕ))
deriving DecidableEq

/-- How many. -/
def Values.length : Values → ℕ
  | .bits l => l.length
  | .words32 l => l.length
  | .words64 l => l.length
  | .strings l => l.length

/-- What a column is. -/
inductive Head
  | shapes
  | values (kind : Kind) (nullable : Bool) (name : List ℕ)
  | shared (name : List ℕ) (items : List (Bool × List ℕ))
deriving DecidableEq

/-- One of several columns of strings that share a dictionary: the end of its name, the bits that say
which strings are there when some may be missing, and the strings. -/
structure Item where
  name : List ℕ
  present : Option (List Bool)
  strings : List (List ℕ)
deriving DecidableEq

/-- A column: the shapes, or values with one bit for each feature when some may be missing, or several
columns of strings with one dictionary, whose names begin in the same way. -/
inductive Column
  | shapes (gs : List (Shape Vertex))
  | values (kind : Kind) (name : List ℕ) (present : Option (List Bool)) (data : Values)
  | shared (name : List ℕ) (items : List Item)

/-- What the column is. -/
def Column.head : Column → Head
  | .shapes _ => .shapes
  | .values k name p _ => .values k p.isSome name
  | .shared name its => .shared name (its.map fun i => (i.present.isSome, i.name))

/-- A layer. -/
structure Layer where
  name : List ℕ
  extent : ℕ
  columns : List Column

/-- The shapes of each column that has shapes. -/
def Layer.shapes (L : Layer) : List (List (Shape Vertex)) :=
  L.columns.filterMap fun c => match c with | .shapes gs => some gs | _ => none

/-- `m` values fit `n` features: one for each, or one for each bit that is set. -/
def FitsBits (n m : ℕ) : Option (List Bool) → Prop
  | none => m = n
  | some p => p.length = n ∧ p.count true = m

instance (n m : ℕ) (p : Option (List Bool)) : Decidable (FitsBits n m p) := by
  unfold FitsBits
  split <;> infer_instance

/-- The column has one value or one bit for each of `n` features, and as many values as bits set. -/
def Column.Fits (n : ℕ) : Column → Prop
  | .shapes gs => gs.length = n
  | .values _ _ p d => FitsBits n d.length p
  | .shared _ its => ∀ i ∈ its, FitsBits n i.strings.length i.present

instance (n : ℕ) (c : Column) : Decidable (c.Fits n) := by
  unfold Column.Fits
  split <;> infer_instance

/-- The names of the properties. -/
def Layer.names (L : Layer) : List (List ℕ) :=
  L.columns.flatMap fun c => match c with
    | .shapes _ => []
    | .values k n _ _ => if k.isId then [] else [n]
    | .shared n its => its.map fun i => n ++ i.name

/-- How many columns with numbers of the features. -/
def Layer.ids (L : Layer) : ℕ :=
  L.columns.countP fun c => match c with | .values k _ _ _ => k.isId | _ => false

/-- The bytes are text in UTF-8. -/
def isText (w : List ℕ) : Bool := (w.map UInt8.ofNat).toByteArray.validateUTF8

/-- All names and strings are text. -/
def Column.textual : Column → Bool
  | .shapes _ => true
  | .values _ n _ (.strings l) => isText n && l.all isText
  | .values _ n _ _ => isText n
  | .shared n its => isText n && its.all fun i => isText i.name && i.strings.all isText

/-- **What a layer has to satisfy**: names and strings that are text, a name, a grid,
one column of shapes, at most one of numbers of the features, no property twice, and
one value or bit in every column for each feature. -/
def Layer.Good (L : Layer) : Prop :=
  (isText L.name = true ∧ L.columns.all Column.textual = true) ∧ L.name ≠ [] ∧
    L.extent ≠ 0 ∧ L.shapes.length = 1 ∧ L.ids ≤ 1 ∧ L.names.Nodup ∧
      ∀ c ∈ L.columns, c.Fits (L.shapes.map List.length).sum

instance (L : Layer) : Decidable L.Good := by unfold Layer.Good; infer_instance

/-! ### What the columns are -/

/-- A string after its length. -/
def text (w : List ℕ) : List ℕ := writeVarint w.length ++ w

/-- Read a string. -/
def readText : Reader (List ℕ) := andThen readNum takeN

theorem gives_text (w : List ℕ) : Gives readText (text w) w := (gives_num _).andThen (gives_takeN w)

/-- The bytes that say what one of the columns with a shared dictionary is. -/
def itemHead (p : Bool × List ℕ) : List ℕ := [28 + p.1.toNat] ++ text p.2

/-- The bytes that say what a column is. -/
def Head.bytes : Head → List ℕ
  | .shapes => [4]
  | .values k nullable name => [k.code + nullable.toNat] ++ if k.isId then [] else text name
  | .shared name its => [30] ++ (text name ++ (writeVarint its.length ++ its.flatMap itemHead))

/-- Read what one of the columns with a shared dictionary is. -/
def readItemHead : Reader (Bool × List ℕ) := andThen byte fun c =>
  andThen (check (if c / 2 = 14 then some (c % 2 == 1) else none)) fun b =>
    andThen readText fun name => give (b, name)

theorem gives_itemHead (p : Bool × List ℕ) : Gives readItemHead (itemHead p) p := by
  obtain ⟨b, n⟩ := p
  refine (gives_byte _).andThen ?_
  have h : (if (28 + b.toNat) / 2 = 14 then some ((28 + b.toNat) % 2 == 1) else none) = some b := by
    cases b <;> rfl
  exact (gives_check h).first ((gives_text n).last (gives_give _))

/-- Read what a column is. -/
def readHead : Reader Head := andThen byte fun c =>
  if c = 4 then give .shapes
  else if c = 30 then andThen readText fun name => andThen readNum fun n =>
    andThen (times readItemHead n) fun its => give (.shared name its)
  else andThen (check (Kind.ofCode (c / 2 * 2))) fun k =>
    if k.isId then give (.values k (c % 2 == 1) []) else
      andThen readText fun name => give (.values k (c % 2 == 1) name)

theorem gives_head {h : Head} (hn : ∀ k b n, h = .values k b n → k.isId = true → n = []) :
    Gives readHead h.bytes h := by
  cases h with
  | shapes => exact (gives_byte 4).last (gives_give _)
  | shared n its =>
    refine (gives_byte 30).andThen ?_
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    refine (gives_text n).andThen ((gives_num its.length).andThen ?_)
    exact (gives_times fun p _ => gives_itemHead p).last (gives_give _)
  | values k b n =>
    refine (gives_byte _).andThen ?_
    have h4 : k.code + b.toNat ≠ 4 := by cases k <;> cases b <;> decide
    have h30 : k.code + b.toNat ≠ 30 := by cases k <;> cases b <;> decide
    have hc : Kind.ofCode ((k.code + b.toNat) / 2 * 2) = some k := by cases k <;> cases b <;> rfl
    have hb : ((k.code + b.toNat) % 2 == 1) = b := by cases k <;> cases b <;> rfl
    rw [ite_eq_right h4, ite_eq_right h30, hb]
    refine (gives_check hc).first ?_
    cases hi : k.isId with
    | true =>
      simp only [↓reduceIte]
      rw [hn k b n rfl hi]; exact gives_give _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (gives_text n).last (gives_give _)

/-! ### Strings -/

/-- The bytes of a block, cut into strings. -/
def cutStrings (lengths : List ℕ) (block : List ℕ) : Option (List (List ℕ)) :=
  (split lengths block).bind fun r => if r.2 = [] then some r.1 else none

theorem cutStrings_flatten (l : List (List ℕ)) : cutStrings (l.map List.length) l.flatten = some l := by
  have := split_flatten l []
  rw [List.append_nil] at this
  rw [cutStrings, this]; rfl

/-- **The streams hold these strings**: their lengths and their bytes, or the places of the strings in a
dictionary between the lengths and the bytes of the dictionary. -/
def IsStrings (l : List (List ℕ)) (ss : List Stream) : Prop :=
  (∃ s t, ss = [s, t] ∧ s.role = 0x30 ∧ t.role = 0x10 ∧ t.coding = 0 ∧ t.extra = [] ∧
    IsNats (l.map List.length) s ∧ t.payload = l.flatten) ∨
  ∃ (dict : List (List ℕ)) (codes : List ℕ) (s o t : Stream), ss = [s, o, t] ∧
    s.role = 0x36 ∧ o.role = 0x22 ∧ t.role = 0x11 ∧ t.coding = 0 ∧ t.extra = [] ∧
      IsNats (dict.map List.length) s ∧ IsNats codes o ∧ t.payload = dict.flatten ∧
        lookupAll dict codes = some l

/-- Read strings from two or three streams. -/
def readStrings : List Stream → Option (List (List ℕ))
  | [s, t] => if s.role = 0x30 ∧ t.role = 0x10 ∧ t.coding = 0 then
      (readNats s).bind fun ns => cutStrings ns t.payload else none
  | [s, o, t] => if s.role = 0x36 ∧ o.role = 0x22 ∧ t.role = 0x11 ∧ t.coding = 0 then
      (readNats s).bind fun ns => (cutStrings ns t.payload).bind fun dict =>
        (readNats o).bind fun codes => lookupAll dict codes else none
  | _ => none

theorem IsNats.extra {l : List ℕ} {s : Stream} (h : IsNats l s) :
    s.extra.length = extraCount false s.coding := by
  obtain ⟨ws, -, h⟩ := h; exact h.extra

theorem readStrings_of {l : List (List ℕ)} {ss : List Stream} (h : IsStrings l ss) :
    readStrings ss = some l ∧ (∀ s ∈ ss, s.extra.length = extraCount false s.coding) ∧
      (ss.length = 2 ∨ ss.length = 3) := by
  rcases h with ⟨s, t, rfl, h1, h2, h3, h4, h5, h6⟩ |
    ⟨dict, codes, s, o, t, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · refine ⟨?_, ?_, Or.inl rfl⟩
    · rw [readStrings, ite_eq_left ⟨h1, h2, h3⟩, readNats_of h5, Option.bind_some, h6, cutStrings_flatten]
    · simp [h5.extra, h3, h4, extraCount]
  · refine ⟨?_, ?_, Or.inr rfl⟩
    · rw [readStrings, ite_eq_left ⟨h1, h2, h3, h4⟩, readNats_of h6, Option.bind_some, h8,
        cutStrings_flatten, Option.bind_some, readNats_of h7, Option.bind_some, h9]
    · simp [h6.extra, h7.extra, h4, h5, extraCount]

/-! ### Values -/

/-- **The stream holds the values of a column** that is not of strings. -/
def IsData : Kind → Values → Stream → Prop
  | .bool, .bits l, s => IsBools l s
  | .int32, .words32 l, s => IsInts true l s
  | .id32, .words32 l, s | .uint32, .words32 l, s => IsInts false l s
  | .int64, .words64 l, s => IsInts true l s
  | .id64, .words64 l, s | .uint64, .words64 l, s => IsInts false l s
  | .float32, .words32 l, s => IsInts false l s ∧ s.coding = 0
  | .float64, .words64 l, s => IsInts false l s ∧ s.coding = 0
  | _, _, _ => False

/-- Read them. -/
def readData : Kind → Stream → Option Values
  | .bool, s => (readBools s).map .bits
  | .int32, s => (readInts 4 true s).map .words32
  | .id32, s | .uint32, s => (readInts 4 false s).map .words32
  | .int64, s => (readInts 8 true s).map .words64
  | .id64, s | .uint64, s => (readInts 8 false s).map .words64
  | .float32, s => if s.coding = 0 then (readInts 4 false s).map .words32 else none
  | .float64, s => if s.coding = 0 then (readInts 8 false s).map .words64 else none
  | .text, _ => none

theorem readData_of {k : Kind} {d : Values} {s : Stream} (h : IsData k d s) :
    readData k s = some d ∧ s.extra.length = extraCount (k = .bool) s.coding := by
  cases k <;> cases d <;> simp only [IsData] at h
  case bool.bits => exact ⟨by rw [readData, readBools_of h]; rfl, h.extra⟩
  case float32.words32 =>
    exact ⟨by rw [readData, ite_eq_left h.2, readInts_of (by decide) h.1]; rfl, h.1.extra⟩
  case float64.words64 =>
    exact ⟨by rw [readData, ite_eq_left h.2, readInts_of (by decide) h.1]; rfl, h.1.extra⟩
  all_goals exact ⟨by rw [readData, readInts_of (by decide) h]; rfl, h.extra⟩

/-- **The bytes of the bits** that say which values are there, when some may be missing. -/
def IsPresent : Option (List Bool) → List ℕ → Prop
  | none, w => w = []
  | some p, w => ∃ s, IsBools p s ∧ w = s.bytes

/-- Read them. -/
def readPresent (nullable : Bool) : Reader (Option (List Bool)) :=
  if nullable then andThen (readStream true) fun s => andThen (check (readBools s)) fun p => give (some p)
  else give none

theorem gives_present {p : Option (List Bool)} {w : List ℕ} (h : IsPresent p w) :
    Gives (readPresent p.isSome) w p := by
  cases p with
  | none => rw [show w = [] from h]; exact gives_give none
  | some p =>
    obtain ⟨s, h, rfl⟩ := h
    exact Gives.last (f := fun s => andThen (check (readBools s)) fun p => give (some p))
      (readStream_bytes h.extra)
      (Gives.last (f := fun p => give (some p)) (gives_check (readBools_of h)) (gives_give _))

/-! ### Columns with one dictionary -/

/-- **The bytes of one of the columns**: the places of its strings in the dictionary. -/
def IsItem (dict : List (List ℕ)) (i : Item) (w : List ℕ) : Prop :=
  ∃ (codes : List ℕ) (o : Stream) (v : List ℕ), o.role = 0x22 ∧ IsNats codes o ∧ IsPresent i.present v ∧
    lookupAll dict codes = some i.strings ∧ w = writeVarint (1 + i.present.isSome.toNat) ++ (v ++ o.bytes)

/-- Read one of the columns. -/
def readItem (dict : List (List ℕ)) (h : Bool × List ℕ) : Reader Item := andThen readNum fun n =>
  if n = 1 + h.1.toNat then andThen (readPresent h.1) fun p => andThen (readStream false) fun o =>
    andThen (check (if o.role = 0x22 then (readNats o).bind (lookupAll dict) else none)) fun l =>
      give ⟨h.2, p, l⟩
  else fun _ => none

theorem gives_item {dict : List (List ℕ)} {i : Item} {w : List ℕ} (h : IsItem dict i w) :
    Gives (readItem dict (i.present.isSome, i.name)) w i := by
  obtain ⟨codes, o, v, h1, h2, h3, h4, rfl⟩ := h
  refine (gives_num _).andThen ?_
  rw [ite_eq_left rfl]
  refine (gives_present h3).andThen ((readStream_bytes h2.extra).last
    (Gives.last (gives_check ?_) (gives_give _)))
  rw [ite_eq_left h1, readNats_of h2, Option.bind_some, h4]

/-- Read all of them. -/
def readItems (dict : List (List ℕ)) : List (Bool × List ℕ) → Reader (List Item)
  | [] => give []
  | h :: hs => andThen (readItem dict h) fun i => andThen (readItems dict hs) fun is => give (i :: is)

theorem gives_items {dict : List (List ℕ)} {its : List Item} {ws : List (List ℕ)}
    (h : List.Forall₂ (IsItem dict) its ws) :
    Gives (readItems dict (its.map fun i => (i.present.isSome, i.name))) ws.flatten its := by
  induction h with
  | nil => exact gives_give []
  | cons h _ ih => exact (gives_item h).andThen (ih.last (gives_give _))

/-- How many streams there are: two for the dictionary, and one or two for each column. -/
def streamsOf (hs : List (Bool × List ℕ)) : ℕ := 2 + (hs.map fun h => 1 + h.1.toNat).sum

/-- **The bytes of several columns with one dictionary**: the dictionary and then each column. -/
def IsShared (its : List Item) (w : List ℕ) : Prop :=
  ∃ (dict : List (List ℕ)) (s t : Stream) (ws : List (List ℕ)),
    s.role = 0x36 ∧ (t.role = 0x11 ∨ t.role = 0x12) ∧
    t.coding = 0 ∧ t.extra = [] ∧ IsNats (dict.map List.length) s ∧ t.payload = dict.flatten ∧
      List.Forall₂ (IsItem dict) its ws ∧
        w = writeVarint (streamsOf (its.map fun i => (i.present.isSome, i.name))) ++
          (s.bytes ++ (t.bytes ++ ws.flatten))

/-- Read them.  A number of streams that is one too large is accepted, as the format asks for: an old
writer had this error. -/
def readShared (hs : List (Bool × List ℕ)) : Reader (List Item) := andThen readNum fun n =>
  if n = streamsOf hs ∨ n = streamsOf hs + 1 then andThen (readStream false) fun s =>
    andThen (readStream false) fun t =>
      andThen (check (if s.role = 0x36 ∧ (t.role = 0x11 ∨ t.role = 0x12) ∧ t.coding = 0 then
        (readNats s).bind fun ns => cutStrings ns t.payload else none)) fun dict => readItems dict hs
  else fun _ => none

theorem gives_shared {its : List Item} {w : List ℕ} (h : IsShared its w) :
    Gives (readShared (its.map fun i => (i.present.isSome, i.name))) w its := by
  obtain ⟨dict, s, t, ws, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  refine (gives_num _).andThen ?_
  rw [ite_eq_left (Or.inl rfl)]
  refine (readStream_bytes h5.extra).andThen ((readStream_bytes (by simp [h3, h4, extraCount])).andThen
    (Gives.first (gives_check (a := dict) ?_) (gives_items h7)))
  rw [ite_eq_left ⟨h1, h2, h3⟩, readNats_of h5, Option.bind_some, h6, cutStrings_flatten]

/-! ### Shapes -/

/-- The stream with the given role. -/
def ofRole (ss : List Stream) (r : ℕ) : Option Stream := ss.find? fun s => s.role = r

/-- **The numbers of a role**; no stream means no numbers. -/
def IsRole (ss : List Stream) (r : ℕ) (l : List ℕ) : Prop :=
  (ofRole ss r = none ∧ l = []) ∨ ∃ s, ofRole ss r = some s ∧ IsNats l s

/-- Read them. -/
def readRole (ss : List Stream) (r : ℕ) : Option (List ℕ) :=
  match ofRole ss r with
  | none => some []
  | some s => readNats s

theorem readRole_of {ss : List Stream} {r : ℕ} {l : List ℕ} (h : IsRole ss r l) : readRole ss r = some l := by
  rcases h with ⟨h, rfl⟩ | ⟨s, h, h'⟩
  · rw [readRole, h]
  · rw [readRole, h]; exact readNats_of h'

/-- The stored vertices: steps, codes, or none. -/
def IsStored (ss : List Stream) (vs : List Vertex) : Prop :=
  (∃ s, ofRole ss 0x13 = some s ∧ ofRole ss 0x14 = none ∧ IsSteps vs s) ∨
  (∃ s, ofRole ss 0x13 = none ∧ ofRole ss 0x14 = some s ∧ IsCodes vs s) ∨
  (ofRole ss 0x13 = none ∧ ofRole ss 0x14 = none ∧ vs = [])

/-- Read them. -/
def readStored (ss : List Stream) : Option (List Vertex) :=
  match ofRole ss 0x13, ofRole ss 0x14 with
  | some s, none => readSteps s
  | none, some s => readCodes s
  | none, none => some []
  | _, _ => none

theorem readStored_of {ss : List Stream} {vs : List Vertex} (h : IsStored ss vs) :
    readStored ss = some vs := by
  rcases h with ⟨s, h1, h2, h⟩ | ⟨s, h1, h2, h⟩ | ⟨h1, h2, rfl⟩
  · rw [readStored, h1, h2]; exact readSteps_of h
  · rw [readStored, h1, h2]; exact readCodes_of h
  · rw [readStored, h1, h2]

/-- **The vertices**: as stored, or picked from them by their places; codes are always picked from. -/
def IsVertices (ss : List Stream) (vs : List Vertex) : Prop :=
  (ofRole ss 0x20 = none ∧ ofRole ss 0x14 = none ∧ IsStored ss vs) ∨
  ∃ (o : Stream) (dict : List Vertex) (places : List ℕ), ofRole ss 0x20 = some o ∧ IsNats places o ∧
    IsStored ss dict ∧ lookupAll dict places = some vs

/-- Read them. -/
def readPicked (ss : List Stream) : Option (List Vertex) :=
  (readStored ss).bind fun vs => match ofRole ss 0x20 with
    | none => if ofRole ss 0x14 = none then some vs else none
    | some o => (readNats o).bind fun places => lookupAll vs places

theorem readPicked_of {ss : List Stream} {vs : List Vertex} (h : IsVertices ss vs) :
    readPicked ss = some vs := by
  rcases h with ⟨h1, h2, h⟩ | ⟨o, dict, places, h1, h2, h, h3⟩
  · rw [readPicked, readStored_of h, Option.bind_some, h1]
    exact ite_eq_left h2
  · rw [readPicked, readStored_of h, Option.bind_some, h1]
    dsimp only
    rw [readNats_of h2, Option.bind_some, h3]

/-- The roles that a stream with shapes may have here. -/
def shapeRoles : List ℕ := [0x31, 0x32, 0x33, 0x13, 0x14, 0x20]

/-- **The bytes of a column of shapes**: the kinds first, and the other streams in any order. -/
def IsShapes (gs : List (Shape Vertex)) (w : List ℕ) : Prop :=
  (∀ g ∈ gs, g.Proper) ∧ ∃ (t : Stream) (ss : List Stream), IsNats (encode gs).1 t ∧
    (∀ s ∈ ss, s.extra.length = extraCount false s.coding ∧ s.role ∈ shapeRoles) ∧
      (ss.map Stream.role).Nodup ∧ IsRole ss 0x31 (encode gs).2.geometries ∧
        IsRole ss 0x32 (encode gs).2.parts ∧ IsRole ss 0x33 (encode gs).2.rings ∧
          IsVertices ss (encode gs).2.vertices ∧
            w = writeVarint (ss.length + 1) ++ (t.bytes ++ ss.flatMap Stream.bytes)

/-- The shapes in the streams. -/
def shapesOf (t : Stream) (ss : List Stream) : Option (List (Shape Vertex)) :=
  if (∀ s ∈ ss, s.role ∈ shapeRoles) ∧ (ss.map Stream.role).Nodup then
    (readNats t).bind fun ks => (readRole ss 0x31).bind fun g => (readRole ss 0x32).bind fun p =>
      (readRole ss 0x33).bind fun r => (readPicked ss).bind fun vs => decode (ks, ⟨g, p, r, vs⟩)
  else none

/-- Read a column of shapes. -/
def readShapeColumn : Reader (List (Shape Vertex)) := andThen readNum fun n =>
  if n = 0 then fun _ => none else andThen (readStream false) fun t =>
    andThen (times (readStream false) (n - 1)) fun ss => check (shapesOf t ss)

theorem gives_shapes {gs : List (Shape Vertex)} {w : List ℕ} (h : IsShapes gs w) :
    Gives readShapeColumn w gs := by
  obtain ⟨hp, t, ss, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  refine (gives_num _).andThen ?_
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  refine (readStream_bytes h1.extra).andThen
    ((gives_times fun s hs => readStream_bytes (h2 s hs).1).last (gives_check ?_))
  rw [shapesOf, ite_eq_left ⟨fun s hs => (h2 s hs).2, h3⟩, readNats_of h1, Option.bind_some, readRole_of h4,
    Option.bind_some, readRole_of h5, Option.bind_some, readRole_of h6, Option.bind_some, readPicked_of h7,
    Option.bind_some]
  exact decode_encode gs hp

/-! ### Columns -/

/-- **The bytes of what a column holds.** -/
def IsColumn : Column → List ℕ → Prop
  | .shapes gs, w => IsShapes gs w
  | .shared _ its, w => IsShared its w
  | .values .text _ p d, w => ∃ l ss v, d = .strings l ∧ IsStrings l ss ∧ IsPresent p v ∧
      w = writeVarint (ss.length + p.isSome.toNat) ++ (v ++ ss.flatMap Stream.bytes)
  | .values k _ p d, w => ∃ s v, IsData k d s ∧ IsPresent p v ∧ w = v ++ s.bytes

/-- Read what a column holds. -/
def readColumn : Head → Reader Column
  | .shapes => andThen readShapeColumn fun gs => give (.shapes gs)
  | .shared name hs => andThen (readShared hs) fun its => give (.shared name its)
  | .values .text nullable name => andThen readNum fun n => andThen (readPresent nullable) fun p =>
      if n = 2 + nullable.toNat ∨ n = 3 + nullable.toNat then
        andThen (times (readStream false) (n - nullable.toNat)) fun ss =>
          andThen (check (readStrings ss)) fun l => give (.values .text name p (.strings l))
      else fun _ => none
  | .values k nullable name => andThen (readPresent nullable) fun p =>
      andThen (readStream (k = .bool)) fun s => andThen (check (readData k s)) fun d =>
        give (.values k name p d)

theorem gives_column {c : Column} {w : List ℕ} (h : IsColumn c w) : Gives (readColumn c.head) w c := by
  cases c with
  | shapes gs => exact Gives.last (f := fun gs => give (Column.shapes gs)) (gives_shapes h) (gives_give _)
  | shared name its =>
    exact Gives.last (f := fun its => give (Column.shared name its)) (gives_shared h) (gives_give _)
  | values k name p d =>
    by_cases hk : k = .text
    · subst hk
      obtain ⟨l, ss, v, rfl, h1, h2, rfl⟩ := h
      obtain ⟨a, b, c⟩ := readStrings_of h1
      rw [Column.head, readColumn]
      refine (gives_num _).andThen ?_
      refine (gives_present h2).andThen ?_
      rw [ite_eq_left (by omega), Nat.add_sub_cancel]
      exact (gives_times fun s hs => readStream_bytes (b s hs)).last ((gives_check a).last (gives_give _))
    · have h' : ∃ s v, IsData k d s ∧ IsPresent p v ∧ w = v ++ s.bytes := by
        cases k <;> first | exact h | exact absurd rfl hk
      obtain ⟨s, v, h1, h2, rfl⟩ := h'
      obtain ⟨a, b⟩ := readData_of h1
      have key : Gives (andThen (readPresent p.isSome) fun p => andThen (readStream (k = .bool)) fun s =>
          andThen (check (readData k s)) fun d => give (Column.values k name p d)) (v ++ s.bytes)
          (.values k name p d) :=
        (gives_present h2).andThen ((readStream_bytes b).last ((gives_check a).last (gives_give _)))
      cases k <;> first | exact key | exact absurd rfl hk

/-- Read the columns one after the other. -/
def readColumns : List Head → Reader (List Column)
  | [] => give []
  | h :: hs => andThen (readColumn h) fun c => andThen (readColumns hs) fun cs => give (c :: cs)

theorem gives_columns {cs : List Column} {ws : List (List ℕ)} (h : List.Forall₂ IsColumn cs ws) :
    Gives (readColumns (cs.map Column.head)) ws.flatten cs := by
  induction h with
  | nil => exact gives_give []
  | cons h _ ih => exact (gives_column h).andThen (ih.last (gives_give _))

/-! ### The layer -/

/-- **The bytes `w` are one of the ways to write the layer `L`.** -/
def IsBody (L : Layer) (w : List ℕ) : Prop :=
  L.Good ∧ (∀ c ∈ L.columns, ∀ k b n, c.head = .values k b n → k.isId = true → n = []) ∧
    ∃ ws : List (List ℕ), List.Forall₂ IsColumn L.columns ws ∧
      w = text L.name ++ (writeVarint L.extent ++ (writeVarint L.columns.length ++
        ((L.columns.map Column.head).flatMap Head.bytes ++ ws.flatten)))

/-- Read a layer, without looking whether something is left. -/
def readLayer : Reader Layer := andThen readText fun name => andThen readNum fun extent =>
  andThen readNum fun n => andThen (times readHead n) fun hs => andThen (readColumns hs) fun cs =>
    give ⟨name, extent, cs⟩

/-- **Read a layer**: nothing may be left, and the layer has to be good. -/
def readBody (w : List ℕ) : Option Layer :=
  (readLayer w).bind fun r => if r.2 = [] ∧ r.1.Good then some r.1 else none

/-- **A layer is read back from its bytes, whatever choices the writer made.** -/
theorem readBody_of {L : Layer} {w : List ℕ} (h : IsBody L w) : readBody w = some L := by
  obtain ⟨hg, hid, ws, hc, rfl⟩ := h
  have hh : Gives (times readHead L.columns.length) ((L.columns.map Column.head).flatMap Head.bytes)
      (L.columns.map Column.head) := by
    have := gives_times (r := readHead) (f := Head.bytes) (l := L.columns.map Column.head) (by
      intro h hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      exact gives_head (hid c hc))
    rwa [List.length_map] at this
  have key : Gives readLayer _ L := (gives_text L.name).andThen ((gives_num L.extent).andThen
    ((gives_num L.columns.length).andThen (hh.andThen ((gives_columns hc).last (gives_give _)))))
  have := key []
  rw [List.append_nil] at this
  rw [readBody, this, Option.bind_some, ite_eq_left ⟨rfl, hg⟩]

/-- **So two different layers never have the same bytes.** -/
theorem IsBody.unique {L M : Layer} {w : List ℕ} (h : IsBody L w) (h' : IsBody M w) : L = M :=
  Option.some.inj ((readBody_of h).symm.trans (readBody_of h'))

/-! ### The tile -/

/-- Read a tile: the layers of version 1; other formats are skipped. -/
def readTile (w : List ℕ) : Option (List Layer) :=
  (readFrames (· == 1) w.length w).bind fun fs => fs.mapM fun f => readBody f.2

theorem frames_length (fs : List (ℕ × List ℕ)) : fs.length ≤ (fs.flatMap writeFrame).length := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.flatMap_cons, List.length_append, writeFrame, List.length_append, List.length_cons,
      List.length_cons]
    omega

/-- **A tile is read back**, with frames of other formats between its layers. -/
theorem readTile_of {Ls : List Layer} {fs : List (ℕ × List ℕ)}
    (h : List.Forall₂ (fun L f => IsBody L f.2) Ls (fs.filter fun f => f.1 == 1)) :
    readTile (fs.flatMap writeFrame) = some Ls := by
  rw [readTile, readFrames_writeFrames _ _ _ (frames_length fs), Option.bind_some]
  generalize fs.filter (fun f => f.1 == 1) = gs at h ⊢
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons, readBody_of h, ih]; rfl

end Geodesy.MapLibre
