import LeanGeodesy.MapLibre.Flow
import LeanGeodesy.MapLibre.Trees

/-!
# A layer of a MapLibre tile, version 2

Version 2 of the format is experimental.  A layer has a name, a grid, shapes, columns with one value for each
feature, nested values, and measures with one value for each vertex or triangle.

* `Two.readBody_of`: **a layer is read back from its bytes, whatever choices the writer made**: the layout of the
  shapes, the coding of each stream, counts that are written or left out, bits that several columns share.
* `Two.readTile_of`: **the same for a tile** with layers of version 1 and of version 2, and unknown ones.
* `Two.pieces_encode`: the runs of vertices that the guesses need follow from the lengths alone.
* `Two.Layer.Good`: what a layer has to satisfy; the reader refuses every other one.

`IsBody L w` says that the bytes `w` are one of the ways to write the layer `L`.  That a ring is wound the
    right way
is not asked, as the format allows.
-/

namespace Geodesy.MapLibre.Two

open Elevation (writeVarint)

/-! ### Values -/

/-- The kinds of a column with one value for each feature. -/
inductive Kind
  | id32 | id64 | bool | int8 | uint8 | int32 | uint32 | int64 | uint64 | float32 | float64 | text
deriving DecidableEq

/-- The number of the kind. -/
def Kind.code : Kind → ℕ
  | .id32 => 0
  | .id64 => 1
  | .bool => 2
  | .int8 => 3
  | .uint8 => 4
  | .int32 => 5
  | .uint32 => 6
  | .int64 => 7
  | .uint64 => 8
  | .float32 => 9
  | .float64 => 10
  | .text => 11

/-- The kind that a number means. -/
def Kind.ofCode : ℕ → Option Kind
  | 0 => some .id32
  | 1 => some .id64
  | 2 => some .bool
  | 3 => some .int8
  | 4 => some .uint8
  | 5 => some .int32
  | 6 => some .uint32
  | 7 => some .int64
  | 8 => some .uint64
  | 9 => some .float32
  | 10 => some .float64
  | 11 => some .text
  | _ => none

theorem Kind.ofCode_code (k : Kind) : Kind.ofCode k.code = some k := by cases k <;> rfl

theorem Kind.code_lt (k : Kind) : k.code < 12 := by cases k <;> decide

/-- Is it a column with numbers of the features? -/
def Kind.isId (k : Kind) : Bool := k.code < 2

/-- The values that are there: bits, words of 8, 32 or 64 bits, or strings. -/
inductive Values
  | bits (l : List Bool)
  | words8 (l : List (BitVec (8 * 1)))
  | words32 (l : List (BitVec (8 * 4)))
  | words64 (l : List (BitVec (8 * 8)))
  | strings (l : List (List ℕ))

/-- How many. -/
def Values.length : Values → ℕ
  | .bits l => l.length
  | .words8 l => l.length
  | .words32 l => l.length
  | .words64 l => l.length
  | .strings l => l.length

/-- All strings are text. -/
def Values.textual : Values → Bool
  | .strings l => l.all isText
  | _ => true

/-- **The bytes hold the values of a column.** -/
def IsValues (implied : Option ℕ) : Kind → Values → List ℕ → Prop
  | .bool, .bits l, w => IsBools implied l w
  | .int8, .words8 l, w => IsInts true 0 implied l w
  | .uint8, .words8 l, w => IsInts false 0 implied l w
  | .int32, .words32 l, w => IsInts true 0 implied l w
  | .id32, .words32 l, w | .uint32, .words32 l, w => IsInts false 0 implied l w
  | .int64, .words64 l, w => IsInts true 0 implied l w
  | .id64, .words64 l, w | .uint64, .words64 l, w => IsInts false 0 implied l w
  | .float32, .words32 l, w => IsFloats implied l w
  | .float64, .words64 l, w => IsFloats implied l w
  | .text, .strings l, w => IsStrings implied l w
  | _, _, _ => False

/-- Read whole numbers whose first byte says nothing more. -/
def readPlain (b : ℕ) (signed : Bool) (implied : Option ℕ) : Reader (List (BitVec (8 * b))) :=
  andThen (readInts b signed implied) fun r => check (if r.1 = 0 then some r.2 else none)

theorem gives_plain {b : ℕ} (hb : 0 < b) {signed : Bool} {implied : Option ℕ} {l : List (BitVec (8 * b))}
    {w : List ℕ} (h : IsInts signed 0 implied l w) : Gives (readPlain b signed implied) w l :=
  (gives_ints hb h).last (gives_check (ite_eq_left rfl))

/-- Read the values of a column. -/
def readValues (implied : Option ℕ) : Kind → Reader Values
  | .bool => andThen (readBools implied) fun l => give (Values.bits l)
  | .int8 => andThen (readPlain 1 true implied) fun l => give (Values.words8 l)
  | .uint8 => andThen (readPlain 1 false implied) fun l => give (Values.words8 l)
  | .int32 => andThen (readPlain 4 true implied) fun l => give (Values.words32 l)
  | .id32 | .uint32 => andThen (readPlain 4 false implied) fun l => give (Values.words32 l)
  | .int64 => andThen (readPlain 8 true implied) fun l => give (Values.words64 l)
  | .id64 | .uint64 => andThen (readPlain 8 false implied) fun l => give (Values.words64 l)
  | .float32 => andThen (readFloats 4 implied) fun l => give (Values.words32 l)
  | .float64 => andThen (readFloats 8 implied) fun l => give (Values.words64 l)
  | .text => andThen (readStrings implied) fun l => give (Values.strings l)

theorem gives_values {implied : Option ℕ} {k : Kind} {d : Values} {w : List ℕ} (h : IsValues implied k d w) :
    Gives (readValues implied k) w d := by
  cases k <;> cases d <;> simp only [IsValues] at h
  case bool.bits => exact Gives.last (f := fun l => give (Values.bits l)) (gives_bools h) (gives_give _)
  case int8.words8 | uint8.words8 =>
    exact Gives.last (f := fun l => give (Values.words8 l)) (gives_plain (by decide) h) (gives_give _)
  case float32.words32 =>
    exact Gives.last (f := fun l => give (Values.words32 l)) (gives_floats (by decide) h) (gives_give _)
  case float64.words64 =>
    exact Gives.last (f := fun l => give (Values.words64 l)) (gives_floats (by decide) h) (gives_give _)
  case text.strings => exact Gives.last (f := fun l => give (Values.strings l)) (gives_strings h) (gives_give _)
  case int32.words32 | id32.words32 | uint32.words32 =>
    exact Gives.last (f := fun l => give (Values.words32 l)) (gives_plain (by decide) h) (gives_give _)
  all_goals exact Gives.last (f := fun l => give (Values.words64 l)) (gives_plain (by decide) h) (gives_give _)

/-! ### Which values are there -/

/-- **How the bits that say which values are there are stored**: not at all, here in one of two codings, or as one
of the fields that columns share.  `c` is the number that tells this in the type of the column. -/
def IsPresence (shared : List (List Bool)) (c : ℕ) : Option (List Bool) → List ℕ → Prop
  | none, w => c = 0 ∧ w = []
  | some p, w => (∃ coded : Bool, c = 1 + coded.toNat ∧ IsField coded p w) ∨
      4 ≤ c ∧ c ≤ 10 ∧ shared[c - 4]? = some p ∧ w = []

/-- Read them for `n` features. -/
def readPresence (shared : List (List Bool)) (n c : ℕ) : Reader (Option (List Bool)) :=
  if c = 0 then give none else if c = 1 then andThen (readField false n) fun p => give (some p)
  else if c = 2 then andThen (readField true n) fun p => give (some p)
  else check (if 4 ≤ c ∧ c ≤ 10 then (shared[c - 4]?).map some else none)

theorem gives_presence {shared : List (List Bool)} {n c : ℕ} {p : Option (List Bool)} {w : List ℕ}
    (h : IsPresence shared c p w) (hn : ∀ l ∈ p, l.length = n) : Gives (readPresence shared n c) w p := by
  cases p with
  | none => obtain ⟨rfl, rfl⟩ := h; exact gives_give none
  | some p =>
    obtain rfl := hn p rfl
    obtain ⟨coded, rfl, h⟩ | ⟨h1, h2, h3, rfl⟩ := h
    · cases coded
      · exact Gives.last (f := fun p => give (some p)) (gives_field h) (gives_give _)
      · exact Gives.last (f := fun p => give (some p)) (gives_field h) (gives_give _)
    · rw [readPresence, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact gives_check (by rw [ite_eq_left ⟨h1, h2⟩, h3]; rfl)

theorem IsPresence.lt {shared : List (List Bool)} {c : ℕ} {p : Option (List Bool)} {w : List ℕ}
    (h : IsPresence shared c p w) : c < 11 := by
  cases p with
  | none => rw [h.1]; decide
  | some p =>
    obtain ⟨coded, rfl, -⟩ | ⟨-, h, -⟩ := h
    · cases coded <;> decide
    · omega

/-- How many of `n` values are there. -/
def countOf (n : ℕ) (p : Option (List Bool)) : ℕ := p.elim n (·.count true)

/-! ### Nested values -/

mutual

/-- A nested value for each of several rows, cut into columns: single values; values with fields; lists, given by
their lengths and all entries; and maps, given by their lengths, all keys and all values.  Each may be missing in
some rows. -/
inductive Tree
  | leaf (present : Option (List Bool)) (kind : Kind) (data : Values)
  | fields (present : Option (List Bool)) (fs : Fields)
  | list (present : Option (List Bool)) (lengths : List ℕ) (entry : Tree)
  | map (present : Option (List Bool)) (lengths : List ℕ) (keys : List (List ℕ)) (value : Tree)

/-- Fields with names. -/
inductive Fields
  | nil
  | cons (name : List ℕ) (value : Tree) (rest : Fields)

end

/-- Which rows have a value. -/
def Tree.present : Tree → Option (List Bool)
  | .leaf p _ _ | .fields p _ | .list p _ _ | .map p _ _ _ => p

/-- What the type of a node says besides that. -/
def Tree.code : Tree → ℕ
  | .leaf _ k _ => k.code
  | .fields _ _ => 12
  | .list _ _ _ => 13
  | .map _ _ _ _ => 14

/-- The byte with the type of a node. -/
def Tree.tag (t : Tree) : ℕ := 16 * t.present.isSome.toNat + t.code

/-- The names of fields. -/
def Fields.names : Fields → List (List ℕ)
  | .nil => []
  | .cons n _ fs => n :: fs.names

mutual

/-- What a nested value has to satisfy when it is asked for in `n` rows. -/
def Tree.Fits (n : ℕ) : Tree → Prop
  | .leaf p k d => FitsBits n d.length p ∧ k.isId = false ∧ d.textual = true
  | .fields p fs => FitsBits n (countOf n p) p ∧ fs.names ≠ [] ∧ fs.names.Nodup ∧ fs.Fits (countOf n p)
  | .list p ns t => FitsBits n ns.length p ∧ t.Fits ns.sum
  | .map p ns ks t => FitsBits n ns.length p ∧ ks.length = ns.sum ∧ ks.all isText = true ∧ t.Fits ns.sum

/-- The same for all fields. -/
def Fields.Fits (n : ℕ) : Fields → Prop
  | .nil => True
  | .cons a t fs => isText a = true ∧ t.Fits n ∧ fs.Fits n

end

mutual

/-- It can be checked. -/
def Tree.decFits (n : ℕ) : (t : Tree) → Decidable (t.Fits n)
  | .leaf p k d => by unfold Tree.Fits; infer_instance
  | .fields p fs => by
    have := fs.decFits (countOf n p)
    unfold Tree.Fits; infer_instance
  | .list p ns t => by
    have := t.decFits ns.sum
    unfold Tree.Fits; infer_instance
  | .map p ns ks t => by
    have := t.decFits ns.sum
    unfold Tree.Fits; infer_instance

/-- The same for all fields. -/
def Fields.decFits (n : ℕ) : (fs : Fields) → Decidable (fs.Fits n)
  | .nil => by unfold Fields.Fits; infer_instance
  | .cons a t fs => by
    have := t.decFits n
    have := fs.decFits n
    unfold Fields.Fits; infer_instance

end

instance (n : ℕ) (t : Tree) : Decidable (t.Fits n) := t.decFits n

mutual

/-- How deep a value is. -/
def Tree.depth : Tree → ℕ
  | .leaf _ _ _ => 1
  | .fields _ fs => fs.depth + 1
  | .list _ _ t => t.depth + 1
  | .map _ _ _ t => t.depth + 1

/-- The largest depth. -/
def Fields.depth : Fields → ℕ
  | .nil => 0
  | .cons _ t fs => max t.depth fs.depth

end

/-- The bits in a node, where a count that nothing implies must be written. -/
def IsOwn (implied : Option ℕ) : Option (List Bool) → List ℕ → Prop
  | none, w => w = []
  | some p, w => IsBools implied p w

/-- Read them. -/
def readOwn (implied : Option ℕ) (c : ℕ) : Reader (Option (List Bool)) :=
  if c = 0 then give none else if c = 1 then andThen (readBools implied) fun p => give (some p) else fun _ => none

theorem gives_own {implied : Option ℕ} {p : Option (List Bool)} {w : List ℕ} (h : IsOwn implied p w) :
    Gives (readOwn implied p.isSome.toNat) w p := by
  cases p with
  | none => rw [show w = [] from h]; exact gives_give none
  | some p => exact Gives.last (f := fun p => give (some p)) (gives_bools h) (gives_give _)

/-- The count that a node passes on. -/
def pass (implied : Option ℕ) (p : Option (List Bool)) : Option ℕ := implied.map fun n => countOf n p

mutual

/-- **The bytes after the type and the name of a node.**  `implied` is the number of rows if it is known; below a
list or a map it is not. -/
def Tree.Is (implied : Option ℕ) : Tree → List ℕ → Prop
  | .leaf p k d, w => ∃ v x, IsOwn implied p v ∧ IsValues (pass implied p) k d x ∧ w = v ++ x
  | .fields p fs, w => ∃ v x, IsOwn implied p v ∧ fs.Are (pass implied p) x ∧
      w = v ++ (writeVarint fs.names.length ++ x)
  | .list p ns t, w => ∃ v x y, IsOwn none p v ∧ IsNats 0 none ns x ∧ t.Is none y ∧ w = v ++ (x ++ ([t.tag] ++ y))
  | .map p ns ks t, w => ∃ v x z y, IsOwn none p v ∧ IsNats 0 none ns x ∧ IsStrings none ks z ∧ t.Is none y ∧
      w = v ++ (x ++ (z ++ ([t.tag] ++ y)))

/-- The bytes of all fields. -/
def Fields.Are (implied : Option ℕ) : Fields → List ℕ → Prop
  | .nil, w => w = []
  | .cons a t fs, w => ∃ x y, t.Is implied x ∧ fs.Are implied y ∧ w = [t.tag] ++ (text a ++ (x ++ y))

end

/-- Read fields with a reader for what follows a type. -/
def readFields (r : ℕ → Reader Tree) : ℕ → Reader Fields
  | 0 => give .nil
  | n + 1 => andThen byte fun c => andThen readText fun a => andThen (r c) fun t =>
      andThen (readFields r n) fun fs => give (.cons a t fs)

/-- Read what follows a type.  The first number bounds the depth. -/
def readTree : ℕ → Option ℕ → ℕ → Reader Tree
  | 0, _, _ => fun _ => none
  | d + 1, implied, c =>
    if c % 16 = 12 then andThen (readOwn implied (c / 16)) fun p => andThen readNum fun n =>
      andThen (readFields (readTree d (pass implied p)) n) fun fs => give (.fields p fs)
    else if c % 16 = 13 then andThen (readOwn none (c / 16)) fun p => andThen (readNats 0 none) fun ns =>
      andThen byte fun e => andThen (readTree d none e) fun t => give (.list p ns t)
    else if c % 16 = 14 then andThen (readOwn none (c / 16)) fun p => andThen (readNats 0 none) fun ns =>
      andThen (readStrings none) fun ks => andThen byte fun e => andThen (readTree d none e) fun t =>
        give (.map p ns ks t)
    else andThen (check (Kind.ofCode (c % 16))) fun k => andThen (readOwn implied (c / 16)) fun p =>
      andThen (readValues (pass implied p) k) fun x => give (.leaf p k x)

theorem Tree.code_lt (t : Tree) : t.code < 16 := by
  cases t with
  | leaf p k d => exact k.code_lt.trans (by decide)
  | _ => simp [Tree.code]

theorem Tree.tag_mod (t : Tree) : t.tag % 16 = t.code := by have := t.code_lt; rw [Tree.tag]; omega

theorem Tree.tag_div (t : Tree) : t.tag / 16 = t.present.isSome.toNat := by
  have := t.code_lt; rw [Tree.tag]; omega

mutual

/-- **A nested value is read back.** -/
theorem Tree.gives {implied : Option ℕ} (d : ℕ) : (t : Tree) → (w : List ℕ) → t.depth ≤ d → t.Is implied w →
    Gives (readTree d implied t.tag) w t
  | .leaf p k x, w, hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by rw [Tree.depth] at hd; omega⟩
    rw [Tree.Is] at h
    obtain ⟨v, y, h1, h2, rfl⟩ := h
    have hk := k.code_lt
    rw [readTree, Tree.tag_mod, Tree.tag_div, Tree.code, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact Gives.first (gives_check k.ofCode_code) ((gives_own h1).andThen ((gives_values h2).last (gives_give _)))
  | .fields p fs, w, hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by rw [Tree.depth] at hd; omega⟩
    rw [Tree.Is] at h
    obtain ⟨v, x, h1, h2, rfl⟩ := h
    rw [Tree.depth] at hd
    rw [readTree, Tree.tag_mod, Tree.tag_div, Tree.code, ite_eq_left rfl]
    exact (gives_own h1).andThen ((gives_num _).andThen ((fs.gives d x (by omega) h2).last (gives_give _)))
  | .list p ns t, w, hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by rw [Tree.depth] at hd; omega⟩
    rw [Tree.Is] at h
    obtain ⟨v, x, y, h1, h2, h3, rfl⟩ := h
    rw [Tree.depth] at hd
    rw [readTree, Tree.tag_mod, Tree.tag_div, Tree.code, ite_eq_right (by decide), ite_eq_left rfl]
    exact (gives_own h1).andThen ((gives_nats h2).andThen ((gives_byte _).andThen
      ((t.gives d y (by omega) h3).last (gives_give _))))
  | .map p ns ks t, w, hd, h => by
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by rw [Tree.depth] at hd; omega⟩
    rw [Tree.Is] at h
    obtain ⟨v, x, z, y, h1, h2, h3, h4, rfl⟩ := h
    rw [Tree.depth] at hd
    rw [readTree, Tree.tag_mod, Tree.tag_div, Tree.code, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
    exact (gives_own h1).andThen ((gives_nats h2).andThen ((gives_strings h3).andThen ((gives_byte _).andThen
      ((t.gives d y (by omega) h4).last (gives_give _)))))

/-- So are fields. -/
theorem Fields.gives {implied : Option ℕ} (d : ℕ) : (fs : Fields) → (w : List ℕ) → fs.depth ≤ d →
    fs.Are implied w → Gives (readFields (readTree d implied) fs.names.length) w fs
  | .nil, w, _, h => by rw [Fields.Are] at h; subst h; exact gives_give _
  | .cons a t fs, w, hd, h => by
    rw [Fields.Are] at h
    obtain ⟨x, y, h1, h2, rfl⟩ := h
    rw [Fields.depth] at hd
    rw [Fields.names, List.length_cons, readFields]
    exact (gives_byte _).andThen ((gives_text a).andThen ((t.gives d x (by omega) h1).andThen
      ((fs.gives d y (by omega) h2).last (gives_give _))))

end

/-! ### Columns -/

/-- A column: values with one bit for each feature when some may be missing, several columns of strings with one
dictionary, or a nested value. -/
inductive Column
  | values (kind : Kind) (name : List ℕ) (present : Option (List Bool)) (data : Values)
  | shared (name : List ℕ) (items : List Item)
  | nested (name : List ℕ) (present : Option (List Bool)) (value : Tree)

/-- **The bytes of one of the columns with a shared dictionary.** -/
def IsItem (shared : List (List Bool)) (n : ℕ) (dict : List (List ℕ)) (i : Item) (w : List ℕ) : Prop :=
  ∃ (c : ℕ) (codes v x : List ℕ), IsPresence shared c i.present v ∧ (∀ l ∈ i.present, l.length = n) ∧
    IsNats 1 (some (countOf n i.present)) codes x ∧ lookupAll dict codes = some i.strings ∧
      w = [16 * c + 11] ++ (text i.name ++ (v ++ x))

/-- Read one. -/
def readItem (shared : List (List Bool)) (n : ℕ) (dict : List (List ℕ)) : Reader Item := andThen byte fun c =>
  if c % 16 = 11 then andThen readText fun a => andThen (readPresence shared n (c / 16)) fun p =>
    andThen (readNats 1 (some (countOf n p))) fun codes => andThen (check (lookupAll dict codes)) fun l =>
      give ⟨a, p, l⟩
  else fun _ => none

theorem gives_item {shared : List (List Bool)} {n : ℕ} {dict : List (List ℕ)} {i : Item} {w : List ℕ}
    (h : IsItem shared n dict i w) : Gives (readItem shared n dict) w i := by
  obtain ⟨c, codes, v, x, h1, h2, h3, h4, rfl⟩ := h
  refine (gives_byte _).andThen ?_
  rw [ite_eq_left (by omega), show (16 * c + 11) / 16 = c by omega]
  exact (gives_text _).andThen ((gives_presence h1 h2).andThen ((gives_nats h3).last
    ((gives_check h4).last (gives_give _))))

/-- Things one after the other, each with its own bytes. -/
theorem gives_times' {α : Type*} {r : Reader α} {P : α → List ℕ → Prop} (H : ∀ a w, P a w → Gives r w a)
    {l : List α} {ws : List (List ℕ)} (h : List.Forall₂ P l ws) : Gives (times r l.length) ws.flatten l := by
  induction h with
  | nil => exact gives_give []
  | cons h _ ih => exact (H _ _ h).andThen (ih.last (gives_give _))

/-- **The bytes of a column**, with its type and its name. -/
def IsColumn (shared : List (List Bool)) (n : ℕ) : Column → List ℕ → Prop
  | .values k a p d, w => ∃ (c : ℕ) (v x : List ℕ), IsPresence shared c p v ∧ (∀ l ∈ p, l.length = n) ∧
      (k.isId = true → a = []) ∧ IsValues (some (countOf n p)) k d x ∧
        w = [16 * c + k.code] ++ ((if k.isId then [] else text a) ++ (v ++ x))
  | .shared a its, w => ∃ (symbols : Bool) (dict : List (List ℕ)) (x : List ℕ) (ws : List (List ℕ)),
      IsDict symbols 0 none (fun _ => none) dict x ∧ List.Forall₂ (IsItem shared n dict) its ws ∧
        w = [16 * symbols.toNat + 15] ++ (text a ++ (writeVarint its.length ++ (x ++ ws.flatten)))
  | .nested a p t, w => ∃ (c : ℕ) (v x : List ℕ), IsPresence shared c p v ∧ (∀ l ∈ p, l.length = n) ∧
      t.present = none ∧ 12 ≤ t.code ∧ t.depth ≤ 8 ∧ t.Is (some (countOf n p)) x ∧
        w = [16 * c + t.code] ++ (text a ++ (v ++ x))

/-- Read a column. -/
def readColumn (shared : List (List Bool)) (n : ℕ) : Reader Column := andThen byte fun c =>
  if c % 16 = 15 then (if c / 16 < 2 then andThen readText fun a => andThen readNum fun m =>
    andThen (readDict (c / 16 == 1) 0 none fun _ => none) fun dict =>
      andThen (times (readItem shared n dict) m) fun its => give (.shared a its) else fun _ => none)
  else if 12 ≤ c % 16 then andThen readText fun a => andThen (readPresence shared n (c / 16)) fun p =>
    andThen (readTree 8 (some (countOf n p)) (c % 16)) fun t => give (.nested a p t)
  else andThen (check (Kind.ofCode (c % 16))) fun k => andThen (if k.isId then give [] else readText) fun a =>
    andThen (readPresence shared n (c / 16)) fun p => andThen (readValues (some (countOf n p)) k) fun d =>
      give (.values k a p d)

theorem gives_name (b : Bool) {a : List ℕ} (h : b = true → a = []) :
    Gives (if b then give [] else readText) (if b then [] else text a) a := by
  cases b
  · exact gives_text a
  · rw [h rfl]; exact gives_give []

theorem gives_column {shared : List (List Bool)} {n : ℕ} {c : Column} {w : List ℕ} (h : IsColumn shared n c w) :
    Gives (readColumn shared n) w c := by
  cases c with
  | values k a p d =>
    obtain ⟨c, v, x, h1, h2, h3, h4, rfl⟩ := h
    have hk := k.code_lt
    refine (gives_byte _).andThen ?_
    rw [show (16 * c + k.code) % 16 = k.code by omega, show (16 * c + k.code) / 16 = c by omega,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Gives.first (gives_check k.ofCode_code) ((gives_name _ h3).andThen ((gives_presence h1 h2).andThen
      ((gives_values h4).last (gives_give _))))
  | shared a its =>
    obtain ⟨symbols, dict, x, ws, h1, h2, rfl⟩ := h
    refine (gives_byte _).andThen ?_
    have h3 : ((16 * symbols.toNat + 15) / 16 == 1) = symbols := by cases symbols <;> rfl
    rw [ite_eq_left (by omega), ite_eq_left (by cases symbols <;> decide), h3]
    exact (gives_text _).andThen ((gives_num _).andThen ((gives_dict h1).andThen
      ((gives_times' (fun _ _ => gives_item) h2).last (gives_give _))))
  | nested a p t =>
    obtain ⟨c, v, x, h1, h2, h3, h4, h5, h6, rfl⟩ := h
    have hk := t.code_lt
    have h7 : t.code ≠ 15 := by
      cases t with
      | leaf p k d => have := k.code_lt; rw [Tree.code]; omega
      | _ => simp [Tree.code]
    refine (gives_byte _).andThen ?_
    rw [show (16 * c + t.code) % 16 = t.code by omega, show (16 * c + t.code) / 16 = c by omega,
      ite_eq_right h7, ite_eq_left h4]
    have h8 : t.tag = t.code := by rw [Tree.tag, h3]; simp
    exact (gives_text _).andThen ((gives_presence h1 h2).andThen
      ((h8 ▸ t.gives 8 x h5 h6).last (gives_give _)))

/-- A measure: a value for each vertex, or for each triangle, of the features that have it. -/
structure Measure where
  triangles : Bool
  kind : Kind
  name : List ℕ
  present : Option (List Bool)
  data : Values

/-- **The bytes of a measure.**  Its count is always written. -/
def IsMeasure (shared : List (List Bool)) (n : ℕ) (solid : Bool) (m : Measure) (w : List ℕ) : Prop :=
  ∃ (c : ℕ) (v x : List ℕ), IsPresence shared c m.present v ∧ (∀ l ∈ m.present, l.length = n) ∧
    m.kind.isId = false ∧ (solid = false → m.triangles = false) ∧ IsValues none m.kind m.data x ∧
      w = [16 * c + m.kind.code] ++ ((if solid then [m.triangles.toNat] else []) ++ (text m.name ++ (v ++ x)))

/-- Read a measure. -/
def readMeasure (shared : List (List Bool)) (n : ℕ) (solid : Bool) : Reader Measure := andThen byte fun c =>
  andThen (check ((Kind.ofCode (c % 16)).bind fun k => if k.isId then none else some k)) fun k =>
    andThen (if solid then andThen byte fun s => check (if s < 2 then some (s == 1) else none) else give false)
      fun s => andThen readText fun a => andThen (readPresence shared n (c / 16)) fun p =>
        andThen (readValues none k) fun d => give ⟨s, k, a, p, d⟩

theorem gives_measure {shared : List (List Bool)} {n : ℕ} {solid : Bool} {m : Measure} {w : List ℕ}
    (h : IsMeasure shared n solid m w) : Gives (readMeasure shared n solid) w m := by
  obtain ⟨c, v, x, h1, h2, h3, h4, h5, rfl⟩ := h
  have hk := m.kind.code_lt
  refine (gives_byte _).andThen (Gives.first (gives_check (a := m.kind) ?_) ?_)
  · rw [show (16 * c + m.kind.code) % 16 = m.kind.code by omega, m.kind.ofCode_code, Option.bind_some, h3]; rfl
  · refine Gives.andThen (a := m.triangles) ?_ ((gives_text _).andThen (Gives.andThen (a := m.present) ?_
      ((gives_values h5).last (gives_give _))))
    · cases solid
      · rw [h4 rfl]; exact gives_give false
      · rw [ite_eq_left rfl]
        refine Gives.last (gives_byte _) ?_
        cases m.triangles <;> exact gives_give _
    · rw [show (16 * c + m.kind.code) / 16 = c by omega]; exact gives_presence h1 h2

/-! ### Shapes -/

/-- What a layer shows: shapes, with their triangles or not; areas of which only the triangles are kept; or
triangles in space, each feature with its own vertices.  A place counts from the first vertex of the layer. -/
inductive Geometry
  | shapes (gs : List (Shape Place)) (mesh : Option Mesh)
  | areas (kinds : List ℕ) (vertices : List Place) (mesh : Mesh)
  | solids (gs : List (List Place)) (mesh : Mesh)

/-- How many features. -/
def Geometry.count : Geometry → ℕ
  | .shapes gs _ => gs.length
  | .areas ks _ _ => ks.length
  | .solids gs _ => gs.length

/-- The vertices of a shape. -/
def Shape.vertices {V : Type*} : Shape V → List V
  | .point v => [v]
  | .line l => l
  | .polygon rs => rs.flatten
  | .points l => l
  | .lines ls => ls.flatten
  | .polygons ps => ps.flatten.flatten

/-- How many vertices, or triangles, each feature has. -/
def Geometry.sizes (triangles : Bool) : Geometry → List ℕ
  | .shapes gs _ => gs.map fun g => (Shape.vertices g).length
  | .areas _ _ ts => ts.map List.length
  | .solids gs ts => if triangles then ts.map List.length else gs.map List.length

/-- All corners satisfy `P`. -/
def Corners (P : ℕ → Prop) (l : List (ℕ × ℕ × ℕ)) : Prop := ∀ t ∈ l, P t.1 ∧ P t.2.1 ∧ P t.2.2

instance (P : ℕ → Prop) [DecidablePred P] (l : List (ℕ × ℕ × ℕ)) : Decidable (Corners P l) := by
  unfold Corners; infer_instance

/-- From the vertex `i` on, each feature has `n` vertices and only names these. -/
def Within : ℕ → List ℕ → Mesh → Prop
  | _, [], [] => True
  | i, n :: ns, l :: ts => Corners (fun a => i ≤ a ∧ a < i + n) l ∧ Within (i + n) ns ts
  | _, _, _ => False

/-- It can be checked. -/
def decWithin : (i : ℕ) → (ns : List ℕ) → (ts : Mesh) → Decidable (Within i ns ts)
  | _, [], [] => isTrue trivial
  | i, n :: ns, l :: ts => by
    have := decWithin (i + n) ns ts
    unfold Within; infer_instance
  | _, [], _ :: _ => isFalse id
  | _, _ :: _, [] => isFalse id

instance (i : ℕ) (ns : List ℕ) (ts : Mesh) : Decidable (Within i ns ts) := decWithin i ns ts

/-- **What the shapes have to satisfy.**  Every shape with areas has a list of triangles, or none has; every corner
is a vertex, and in space a vertex of the same feature. -/
def Geometry.Good : Geometry → Prop
  | .shapes _ none => True
  | .shapes gs (some ts) => ts.length = (gs.filterMap Shape.corners).length ∧
      Corners (· < (gs.map fun g => (Shape.vertices g).length).sum) ts.flatten
  | .areas ks vs ts => ts.length = ks.length ∧ (∀ k ∈ ks, k = 2 ∨ k = 5) ∧ Corners (· < vs.length) ts.flatten
  | .solids gs ts => Within 0 (gs.map List.length) ts

instance (g : Geometry) : Decidable g.Good := by
  unfold Geometry.Good
  split <;> infer_instance

/-- Which lengths a layout has: of collections, of parts and of rings. -/
def lengthsOf (layout : ℕ) : Bool × Bool × Bool :=
  if layout = 13 then (true, true, true) else if layout = 14 then (true, false, false)
  else (layout / 2 == 1 || layout / 2 == 3 || layout / 2 == 5, layout / 4 == 1 || layout / 4 == 2, layout /
      4 == 2)

/-- The kind of a shape needs these lengths.  A collection may do without the lengths of its parts when it has none. -/
def Needs (o : Bool × Bool × Bool) (k : ℕ) : Prop :=
  (3 ≤ k → o.1 = true) ∧ (k = 1 → o.2.1 = true) ∧ (k = 2 → o.2.2 = true)

instance (o : Bool × Bool × Bool) (k : ℕ) : Decidable (Needs o k) := by unfold Needs; infer_instance

/-- **The bytes of the kinds**: one number for all, or a stream.  `c` is the number in the header. -/
def IsKinds (n c : ℕ) (ks w : List ℕ) : Prop :=
  (1 ≤ c ∧ ks = List.replicate n (c - 1) ∧ w = []) ∨ c = 0 ∧ ks.length = n ∧ IsNats 0 (some n) ks w

/-- Read them. -/
def readKinds (n c : ℕ) : Reader (List ℕ) :=
  if c = 0 then andThen (readNats 0 (some n)) fun ks => check (if ks.length = n then some ks else none)
  else give (List.replicate n (c - 1))

theorem gives_kinds {n c : ℕ} {ks w : List ℕ} (h : IsKinds n c ks w) : Gives (readKinds n c) w ks := by
  obtain ⟨h, rfl, rfl⟩ | ⟨rfl, h1, h2⟩ := h
  · rw [readKinds, ite_eq_right (by omega)]; exact gives_give _
  · rw [readKinds, ite_eq_left rfl]
    exact Gives.last (f := fun ks => check (if ks.length = n then some ks else none)) (gives_nats h2)
      (gives_check (ite_eq_left h1))

/-- Lengths that the layout may leave out. -/
def IsSome (n : ℕ) (b : Bool) (l w : List ℕ) : Prop := if b then IsNats 0 (some n) l w else l = [] ∧ w = []

/-- Read them. -/
def readSome (n : ℕ) (b : Bool) : Reader (List ℕ) := if b then readNats 0 (some n) else give []

theorem gives_some {n : ℕ} {b : Bool} {l w : List ℕ} (h : IsSome n b l w) : Gives (readSome n b) w l := by
  cases b
  · obtain ⟨rfl, rfl⟩ := (h : _ ∧ _); exact gives_give []
  · exact gives_nats h

/-- The runs of vertices of a shape. -/
def pieces {V : Type*} : Shape V → List Piece
  | .point _ => [.points 1]
  | .line l => [.line l.length]
  | .polygon rs => rs.map fun r => .ring r.length
  | .points l => [.points l.length]
  | .lines ls => ls.map fun l => .line l.length
  | .polygons ps => ps.flatten.map fun r => .ring r.length

/-- The runs of `n` vertices, from the lengths alone.  A number that is larger than the lengths allow is refused
before any run is formed. -/
def piecesOf (ks g p r : List ℕ) (n : ℕ) : Option (List Piece) :=
  if n ≤ ks.length + g.sum + p.sum + r.sum then
    (decode (ks, ⟨g, p, r, List.replicate n ()⟩)).map fun gs => gs.flatMap pieces else none

/-- There are not more vertices than the lengths and the points say. -/
theorem vertices_le {V : Type*} (gs : List (Shape V)) : (encode gs).2.vertices.length ≤
    (encode gs).1.length + (encode gs).2.geometries.sum + (encode gs).2.parts.sum + (encode gs).2.rings.sum := by
  rw [encode]
  dsimp only
  generalize hasPolygon _ = poly
  induction gs with
  | nil => simp [Columns.empty]
  | cons g gs ih =>
    have h : (g.columns poly).vertices.length ≤ 1 + (g.columns poly).geometries.sum + (g.columns poly).parts.sum +
        (g.columns poly).rings.sum := by
      cases g <;> cases poly <;> simp [Shape.columns, lineLengths, List.length_flatten]
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Columns.add, List.length_append,
      List.sum_append] at ih ⊢
    omega

theorem pieces_map {V W : Type*} (f : V → W) (g : Shape V) : pieces (g.map f) = pieces g := by
  cases g <;> simp [pieces, Shape.map, ← List.map_flatten, Function.comp_def]

/-- **The lengths tell the runs**, before any vertex is known. -/
theorem pieces_encode {V : Type*} {gs : List (Shape V)} (h : ∀ g ∈ gs, g.Proper) :
    piecesOf (encode gs).1 (encode gs).2.geometries (encode gs).2.parts (encode gs).2.rings
      (encode gs).2.vertices.length = some (gs.flatMap pieces) := by
  have h1 := decode_map (fun _ => ()) (decode_encode gs h)
  rw [Columns.map, List.map_const'] at h1
  rw [piecesOf, ite_eq_left (vertices_le gs), h1, Option.map_some, List.flatMap_map]
  simp only [pieces_map]

/-- A vertex on the ground plane. -/
def flatten (v : Vertex) : Place := (v.1, v.2, 0)

/-- **The bytes of the vertices**: guessed, or picked from a dictionary of codes along the Z-order curve. -/
def IsPoints (n : ℕ) (dict : Bool) (ps : ℕ → Option (List Piece)) (axis : Option ℕ) (vs : List Place)
    (w : List ℕ) : Prop :=
  if dict then ∃ (ds : List Vertex) (os x y : List ℕ) (us : List Vertex), IsMorton (some n) ds x ∧
    IsNats 0 (some n) os y ∧ lookupAll ds os = some us ∧ axis = none ∧ vs = us.map flatten ∧ w = x ++ y
  else IsVertices (some n) ps axis vs w

/-- Read them. -/
def readPoints (n : ℕ) (dict : Bool) (ps : ℕ → Option (List Piece)) : Reader (Option ℕ × List Place) :=
  if dict then andThen (readMorton (some n)) fun ds => andThen (readNats 0 (some n)) fun os =>
    check ((lookupAll ds os).map fun us => (none, us.map flatten)) else readVertices (some n) ps

theorem gives_points {n : ℕ} {dict : Bool} {ps : ℕ → Option (List Piece)} {axis : Option ℕ} {vs : List Place}
    {w : List ℕ} (h : IsPoints n dict ps axis vs w) : Gives (readPoints n dict ps) w (axis, vs) := by
  cases dict
  · exact gives_vertices h
  · obtain ⟨ds, os, x, y, us, h1, h2, h3, rfl, rfl, rfl⟩ := (h : ∃ ds : List Vertex, _)
    rw [readPoints, ite_eq_left rfl]
    refine (gives_morton h1).andThen ((gives_nats h2).last (gives_check ?_))
    rw [h3]; rfl

/-- **The bytes of the triangles**: how many each feature has, and trees, which may go across features. -/
def IsTriangles (n : ℕ) (ts : Mesh) (w : List ℕ) : Prop :=
  ∃ (fs : List (Rooted ℕ)) (x y z : List ℕ), fs.flatMap Rooted.triangles = ts.flatten ∧
    IsNats 0 (some n) (ts.map List.length) x ∧ IsNats 0 (some n) (fs.flatMap fun t => t.tree.symbols) y ∧
      IsNats 0 (some n) (fs.flatMap Rooted.cycle) z ∧ w = x ++ (y ++ z)

/-- Read them. -/
def readTriangles (n : ℕ) : Reader Mesh := andThen (readNats 0 (some n)) fun ns =>
  andThen (readNats 0 (some n)) fun ss => andThen (readNats 0 (some n)) fun cs =>
    check ((readForest ss cs).bind fun fs => cutAll ns (fs.flatMap Rooted.triangles))
where
  /-- Cut a list into pieces of these lengths, with nothing left. -/
  cutAll (ns : List ℕ) (l : List (ℕ × ℕ × ℕ)) : Option Mesh :=
    (split ns l).bind fun r => if r.2 = [] then some r.1 else none

theorem gives_triangles {n : ℕ} {ts : Mesh} {w : List ℕ} (h : IsTriangles n ts w) :
    Gives (readTriangles n) w ts := by
  obtain ⟨fs, x, y, z, h1, h2, h3, h4, rfl⟩ := h
  refine (gives_nats h2).andThen ((gives_nats h3).andThen ((gives_nats h4).last (gives_check ?_)))
  have h5 := split_flatten ts []
  rw [List.append_nil] at h5
  rw [readForest_of, Option.bind_some, h1, readTriangles.cutAll, h5]; rfl

/-- In space each feature is one run of vertices; `k` is how many there are. -/
def solidPieces (ns : List ℕ) (k : ℕ) : Option (List Piece) := if ns.sum = k then some (ns.map .points) else none

/-- **The bytes of the shapes** in a layout, when the header says `c` about the kinds. -/
def IsGeometry (n c layout : ℕ) (axis : Option ℕ) : Geometry → List ℕ → Prop
  | .shapes gs m, w => (∀ g ∈ gs, g.Proper) ∧ (∀ g ∈ gs, Needs (lengthsOf layout) g.kind) ∧ c < 7 ∧
      (if m.isSome then layout = 13 else layout < 12) ∧
      ∃ x₀ x₁ x₂ x₃ x₄ x₅ : List ℕ, IsKinds n c (encode gs).1 x₀ ∧
        IsSome n (lengthsOf layout).1 (encode gs).2.geometries x₁ ∧
        IsSome n (lengthsOf layout).2.1 (encode gs).2.parts x₂ ∧
        IsSome n (lengthsOf layout).2.2 (encode gs).2.rings x₃ ∧ (match m with
          | none => x₄ = []
          | some ts => IsTriangles n ts x₄) ∧
        IsPoints n (layout < 12 && layout % 2 == 1) (piecesOf (encode gs).1 (encode gs).2.geometries
          (encode gs).2.parts (encode gs).2.rings) axis (encode gs).2.vertices x₅ ∧
        w = x₀ ++ (x₁ ++ (x₂ ++ (x₃ ++ (x₄ ++ x₅))))
  | .areas ks vs ts, w => layout = 12 ∧ c < 7 ∧ ∃ x₀ x₁ x₂ : List ℕ, IsKinds n c ks x₀ ∧ IsTriangles n ts x₁ ∧
      IsVertices (some n) (fun k => some [.points k]) axis vs x₂ ∧ w = x₀ ++ (x₁ ++ x₂)
  | .solids gs ts, w => layout = 14 ∧ c = 7 ∧ axis.isSome = true ∧ ∃ x₀ x₁ x₂ : List ℕ,
      IsNats 0 (some n) (gs.map List.length) x₀ ∧ IsTriangles n ts x₁ ∧
        IsVertices (some n) (solidPieces (gs.map List.length)) axis gs.flatten x₂ ∧
          w = x₀ ++ (x₁ ++ x₂)

/-- Read them. -/
def readGeometry (n c layout : ℕ) : Reader (Option ℕ × Geometry) :=
  if layout = 14 then
    if c = 7 then andThen (readNats 0 (some n)) fun ns => andThen (readTriangles n) fun ts =>
      andThen (readVertices (some n) (solidPieces ns)) fun v =>
        check ((split ns v.2).bind fun r => if v.1.isSome = true ∧ r.2 = [] then some (v.1, .solids r.1 ts)
            else none)
    else fun _ => none
  else if 7 ≤ c then fun _ => none
  else if layout = 12 then andThen (readKinds n c) fun ks => andThen (readTriangles n) fun ts =>
    andThen (readVertices (some n) fun k => some [.points k]) fun v => give (v.1, .areas ks v.2 ts)
  else if 14 < layout then fun _ => none
  else andThen (readKinds n c) fun ks => andThen (readSome n (lengthsOf layout).1) fun g =>
    andThen (readSome n (lengthsOf layout).2.1) fun p => andThen (readSome n (lengthsOf layout).2.2) fun r =>
      andThen (if layout = 13 then andThen (readTriangles n) fun ts => give (some ts) else give none) fun m =>
        andThen (readPoints n (layout < 12 && layout % 2 == 1) (piecesOf ks g p r)) fun v =>
          check (if ∀ k ∈ ks, Needs (lengthsOf layout) k then
            (decode (ks, ⟨g, p, r, v.2⟩)).map fun gs => (v.1, .shapes gs m) else none)

/-- **The shapes are read back.** -/
theorem gives_geometry {n c layout : ℕ} {axis : Option ℕ} {g : Geometry} {w : List ℕ}
    (h : IsGeometry n c layout axis g w) : Gives (readGeometry n c layout) w (axis, g) := by
  cases g with
  | shapes gs m =>
    obtain ⟨h1, h2, h3, h4, x₀, x₁, x₂, x₃, x₄, x₅, a₀, a₁, a₂, a₃, a₄, a₅, rfl⟩ := h
    have h5 : layout ≠ 14 ∧ layout ≠ 12 ∧ ¬ 14 < layout := by split at h4 <;> omega
    rw [readGeometry, ite_eq_right h5.1, ite_eq_right (by omega), ite_eq_right h5.2.1, ite_eq_right h5.2.2]
    refine (gives_kinds a₀).andThen ((gives_some a₁).andThen ((gives_some a₂).andThen ((gives_some a₃).andThen
      (Gives.andThen (a := m) ?_ ((gives_points a₅).last (gives_check ?_))))))
    · cases m with
      | none =>
        rw [ite_eq_right (by simp at h4; omega), show x₄ = [] from a₄]; exact gives_give none
      | some ts =>
        rw [ite_eq_left (by simpa using h4)]
        exact Gives.last (f := fun ts => give (some ts)) (gives_triangles a₄) (gives_give _)
    · have h6 : ∀ k ∈ (encode gs).1, Needs (lengthsOf layout) k := by
        intro k hk
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
        exact h2 g hg
      rw [ite_eq_left h6]
      exact congrArg (Option.map _) (decode_encode gs h1)
  | areas ks vs ts =>
    obtain ⟨rfl, h1, x₀, x₁, x₂, a₀, a₁, a₂, rfl⟩ := h
    rw [readGeometry, ite_eq_right (by decide), ite_eq_right (by omega), ite_eq_left rfl]
    exact (gives_kinds a₀).andThen ((gives_triangles a₁).andThen ((gives_vertices a₂).last (gives_give _)))
  | solids gs ts =>
    obtain ⟨rfl, rfl, h1, x₀, x₁, x₂, a₀, a₁, a₂, rfl⟩ := h
    rw [readGeometry, ite_eq_left rfl, ite_eq_left rfl]
    refine (gives_nats a₀).andThen ((gives_triangles a₁).andThen (Gives.last (gives_vertices a₂)
        (gives_check ?_)))
    have h5 := split_flatten gs []
    rw [List.append_nil] at h5
    dsimp only
    rw [h5, Option.bind_some, ite_eq_left ⟨h1, rfl⟩]

/-! ### The layer -/

/-- A layer.  Its grid has `2 ^ (grid + 6)` steps; `axis` tells what the heights mean, if there are any. -/
structure Layer where
  name : List ℕ
  grid : ℕ
  axis : Option ℕ
  geometry : Geometry
  columns : List Column
  measures : List Measure

/-- The names in a layer. -/
def Layer.names (L : Layer) : List (List ℕ) :=
  (L.columns.flatMap fun c => match c with
    | .values k a _ _ => if k.isId then [] else [a]
    | .shared a its => its.map fun i => a ++ i.name
    | .nested a _ _ => [a]) ++ L.measures.map Measure.name

/-- How many columns with numbers of the features. -/
def Layer.ids (L : Layer) : ℕ :=
  L.columns.countP fun c => match c with | .values k _ _ _ => k.isId | _ => false

/-- The column has the right number of values for `n` features, and its names and strings are text. -/
def Column.Fits (n : ℕ) : Column → Prop
  | .values _ a p d => FitsBits n d.length p ∧ isText a = true ∧ d.textual = true
  | .shared a its => isText a = true ∧
      ∀ i ∈ its, FitsBits n i.strings.length i.present ∧ isText i.name = true ∧ i.strings.all isText = true
  | .nested a p t => FitsBits n (countOf n p) p ∧ isText a = true ∧ t.Fits (countOf n p)

instance (n : ℕ) (c : Column) : Decidable (c.Fits n) := by
  unfold Column.Fits
  split <;> infer_instance

/-- The sizes of the features that have a value. -/
def sumOf (sizes : List ℕ) : Option (List Bool) → ℕ
  | none => sizes.sum
  | some p => ((sizes.zip p).map fun q => if q.2 then q.1 else 0).sum

/-- The measure has a value for each vertex, or triangle, of the features that have it. -/
def Measure.Fits (g : Geometry) (m : Measure) : Prop :=
  m.data.length = sumOf (g.sizes m.triangles) m.present ∧ isText m.name = true ∧ m.data.textual = true

instance (g : Geometry) (m : Measure) : Decidable (m.Fits g) := by unfold Measure.Fits; infer_instance

/-- **What a layer has to satisfy.** -/
def Layer.Good (L : Layer) : Prop :=
  (isText L.name = true ∧ L.name ≠ []) ∧ L.geometry.Good ∧ L.ids ≤ 1 ∧ L.names.Nodup ∧
    (∀ c ∈ L.columns, c.Fits L.geometry.count) ∧ ∀ m ∈ L.measures, m.Fits L.geometry

instance (L : Layer) : Decidable L.Good := by unfold Layer.Good; infer_instance

/-- The bytes of the fields that columns share; `flag` says that each names its coding. -/
def IsShared (flag : Bool) (p : List Bool) (w : List ℕ) : Prop :=
  ∃ (coded : Bool) (v : List ℕ), (flag = false → coded = false) ∧ IsField coded p v ∧
    w = (if flag then [16 * coded.toNat] else []) ++ v

/-- Read one for `n` features. -/
def readShared (flag : Bool) (n : ℕ) : Reader (List Bool) :=
  andThen (if flag then andThen byte fun c => check (if c = 0 then some false else if c = 16 then some true
      else none)
    else give false) fun coded => readField coded n

theorem gives_shared {flag : Bool} {p : List Bool} {w : List ℕ} (h : IsShared flag p w) :
    Gives (readShared flag p.length) w p := by
  obtain ⟨coded, v, h1, h2, rfl⟩ := h
  refine Gives.andThen (a := coded) ?_ (gives_field h2)
  cases flag
  · rw [h1 rfl]; exact gives_give false
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    refine Gives.last (gives_byte _) ?_
    cases coded <;> exact gives_give _

/-- The two counts in one number: the columns at even bits, the measures at odd ones. -/
def IsCounts (a b : ℕ) (w : List ℕ) : Prop :=
  if b = 0 then w = writeVarint a else a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ w = writeVarint (Tiles.morton 32 a b)

/-- Read them. -/
def readCounts (both : Bool) : Reader (ℕ × ℕ) := andThen readNum fun n =>
  if both then check (if (Tiles.mortonDecode 32 n).2 = 0 then none else some (Tiles.mortonDecode 32 n))
      else give (n, 0)

theorem gives_counts {a b : ℕ} {w : List ℕ} (h : IsCounts a b w) : Gives (readCounts (b ≠ 0)) w (a, b) := by
  rw [IsCounts] at h
  split at h
  · rename_i hb
    subst hb h
    exact (gives_num _).last (gives_give _)
  · rename_i hb
    obtain ⟨h1, h2, rfl⟩ := h
    refine (gives_num _).last ?_
    rw [ite_eq_left (by simpa using hb), Tiles.mortonDecode_morton 32 a b h1 h2]
    exact gives_check (ite_eq_right hb)

/-- **The bytes `w` are one of the ways to write the layer `L`.**  `c` tells the kinds, `flag` whether shared bits
name their coding, and `shared` are these bits; some may be of no use. -/
def IsBody (L : Layer) (w : List ℕ) : Prop :=
  L.Good ∧ ∃ (c layout : ℕ) (flag : Bool) (shared : List (List Bool)) (xs : List (List ℕ)) (g : List ℕ)
    (k : List ℕ) (cs ms : List (List ℕ)), (L.grid < 16 ∧ c < 8 ∧ layout < 16 ∧ L.geometry.count < 2 ^ 31) ∧
      (L.measures ≠ [] → layout ≠ 0 ∧ layout ≠ 1 ∧ layout ≠ 12) ∧
      (shared.length < 8 ∧ (flag = true → shared ≠ []) ∧ ∀ p ∈ shared, p.length = L.geometry.count) ∧
      List.Forall₂ (IsShared flag) shared xs ∧ IsGeometry L.geometry.count c layout L.axis L.geometry g ∧
      IsCounts L.columns.length L.measures.length k ∧
      List.Forall₂ (IsColumn shared L.geometry.count) L.columns cs ∧
      List.Forall₂ (IsMeasure shared L.geometry.count (layout == 14)) L.measures ms ∧
      w = text L.name ++ ([L.grid + 16 * c + 128 * (decide (L.measures.length ≠ 0)).toNat] ++
        (writeVarint L.geometry.count ++ ([layout + 16 * shared.length + 128 * flag.toNat] ++
          (xs.flatten ++ (g ++ (k ++ (cs.flatten ++ ms.flatten)))))))

/-- Read a layer, without looking whether something is left. -/
def readLayer : Reader Layer := andThen readText fun name => andThen byte fun h => andThen readNum fun n =>
  andThen byte fun l => if n < 2 ^ 31 ∧ h < 256 ∧ l < 256 ∧ ¬ (l / 128 = 1 ∧ l / 16 % 8 = 0) ∧
      ¬ (h / 128 = 1 ∧ (l % 16 = 0 ∨ l % 16 = 1 ∨ l % 16 = 12)) then
    andThen (times (readShared (l / 128 == 1) n) (l / 16 % 8)) fun shared =>
      andThen (readGeometry n (h / 16 % 8) (l % 16)) fun g => andThen (readCounts (h / 128 == 1)) fun k =>
        andThen (times (readColumn shared n) k.1) fun cs =>
          andThen (times (readMeasure shared n (l % 16 == 14)) k.2) fun ms =>
            check (if g.2.count = n then some ⟨name, h % 16, g.1, g.2, cs, ms⟩ else none)
  else fun _ => none

/-- **Read a layer**: nothing may be left, and the layer has to be good. -/
def readBody (w : List ℕ) : Option Layer :=
  (readLayer w).bind fun r => if r.2 = [] ∧ r.1.Good then some r.1 else none

/-- **A layer is read back from its bytes, whatever choices the writer made.** -/
theorem readBody_of {L : Layer} {w : List ℕ} (h : IsBody L w) : readBody w = some L := by
  obtain ⟨hg, c, layout, flag, shared, xs, g, k, cs, ms, ⟨h1, h2, h3, h0⟩, h4, ⟨h5, h6, h7⟩, h8, h9, h10,
      h11, h12,
    hw⟩ := h
  have key : Gives readLayer w L := by
    rw [hw]
    refine (gives_text L.name).andThen ((gives_byte _).andThen ((gives_num L.geometry.count).andThen
      ((gives_byte _).andThen ?_)))
    have e1 : ∀ b : Bool, b.toNat < 2 := fun b => by cases b <;> decide
    have e2 := e1 (decide (L.measures.length ≠ 0))
    have e3 := e1 flag
    have e4 : ∀ b : Bool, (b.toNat == 1) = b := fun b => by cases b <;> rfl
    have a1 : (L.grid + 16 * c + 128 * (decide (L.measures.length ≠ 0)).toNat) / 128 =
      (decide (L.measures.length ≠ 0)).toNat := by omega
    have a2 : (L.grid + 16 * c + 128 * (decide (L.measures.length ≠ 0)).toNat) / 16 % 8 = c := by omega
    have a3 : (L.grid + 16 * c + 128 * (decide (L.measures.length ≠ 0)).toNat) % 16 = L.grid := by omega
    have b1 : (layout + 16 * shared.length + 128 * flag.toNat) / 128 = flag.toNat := by omega
    have b2 : (layout + 16 * shared.length + 128 * flag.toNat) / 16 % 8 = shared.length := by omega
    have b3 : (layout + 16 * shared.length + 128 * flag.toNat) % 16 = layout := by omega
    have c1 : ¬ (flag.toNat = 1 ∧ shared.length = 0) := by
      rintro ⟨h13, h14⟩
      refine h6 ?_ (List.eq_nil_of_length_eq_zero h14)
      cases flag <;> simp_all
    have c2 : ¬ ((decide (L.measures.length ≠ 0)).toNat = 1 ∧ (layout = 0 ∨ layout = 1 ∨ layout = 12)) := by
      rintro ⟨h13, h14⟩
      have h15 : L.measures ≠ [] := by
        rintro h15
        rw [h15] at h13; simp at h13
      have := h4 h15
      omega
    rw [a1, a2, a3, b1, b2, b3, e4, e4, ite_eq_left ⟨h0, by omega, by omega, c1, c2⟩]
    refine (gives_times' (P := fun p w => IsShared flag p w ∧ p.length = L.geometry.count) ?_ ?_).andThen
        ((gives_geometry h9).andThen ((gives_counts h10).andThen ((gives_times' (fun _ _ => gives_column)
            h11).andThen
          ((gives_times' (fun _ _ => gives_measure) h12).last (gives_check (ite_eq_left rfl))))))
    · rintro p v ⟨h13, h14⟩
      rw [← h14]; exact gives_shared h13
    · clear h9 h10 h11 h12 h5 h6 b1 b2 b3 c1 hw
      induction h8 with
      | nil => exact .nil
      | cons h _ ih => exact .cons ⟨h, h7 _ List.mem_cons_self⟩ (ih fun p hp => h7 p (List.mem_cons_of_mem _ hp))
  have := key []
  rw [List.append_nil] at this
  rw [readBody, this, Option.bind_some, ite_eq_left ⟨rfl, hg⟩]

/-- **So two different layers never have the same bytes.** -/
theorem IsBody.unique {L M : Layer} {w : List ℕ} (h : IsBody L w) (h' : IsBody M w) : L = M :=
  Option.some.inj ((readBody_of h).symm.trans (readBody_of h'))

/-! ### The tile -/

/-- The names of the layers of version 2. -/
def newNames (Ls : List (MapLibre.Layer ⊕ Layer)) : List (List ℕ) :=
  Ls.filterMap fun L => match L with | .inl _ => none | .inr L => some L.name

/-- Read a layer of either version. -/
def readEither (f : ℕ × List ℕ) : Option (MapLibre.Layer ⊕ Layer) :=
  if f.1 = 1 then (MapLibre.readBody f.2).map .inl else (readBody f.2).map .inr

/-- Read a tile: layers of version 1 and 2; other formats are skipped. -/
def readTile (w : List ℕ) : Option (List (MapLibre.Layer ⊕ Layer)) :=
  (readFrames (fun t => t == 1 || t == 2) w.length w).bind fun fs => (fs.mapM readEither).bind fun Ls =>
    if (newNames Ls).Nodup then some Ls else none

/-- The bytes of a layer of either version, with the number of the version. -/
def IsEither : MapLibre.Layer ⊕ Layer → ℕ × List ℕ → Prop
  | .inl L, f => f.1 = 1 ∧ MapLibre.IsBody L f.2
  | .inr L, f => f.1 = 2 ∧ IsBody L f.2

/-- **A tile is read back**, with both versions side by side and frames of other formats between. -/
theorem readTile_of {Ls : List (MapLibre.Layer ⊕ Layer)} {fs : List (ℕ × List ℕ)}
    (h : List.Forall₂ IsEither Ls (fs.filter fun f => f.1 == 1 || f.1 == 2)) (hn : (newNames Ls).Nodup) :
    readTile (fs.flatMap writeFrame) = some Ls := by
  rw [readTile, readFrames_writeFrames _ _ _ (frames_length fs), Option.bind_some]
  generalize fs.filter (fun f => f.1 == 1 || f.1 == 2) = gs at h ⊢
  have key : gs.mapM readEither = some Ls := by
    clear hn
    induction h with
    | nil => rfl
    | @cons L f _ _ h _ ih =>
      have h1 : readEither f = some L := by
        cases L with
        | inl L => rw [readEither, ite_eq_left h.1, MapLibre.readBody_of h.2]; rfl
        | inr L => rw [readEither, ite_eq_right (by rw [h.1]; decide), readBody_of h.2]; rfl
      rw [List.mapM_cons, h1, ih]; rfl
  rw [key, Option.bind_some, ite_eq_left hn]

end Geodesy.MapLibre.Two
