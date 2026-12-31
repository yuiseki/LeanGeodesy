import LeanGeodesy.MapLibre.Words
import LeanGeodesy.MapLibre.Text
import LeanGeodesy.Tiles.Morton

/-!
# The streams of a MapLibre tile, from their bytes

A stream is a header and a payload.  The header says what the stream is for, how its numbers are
coded, how many there are and how many bytes follow.  A writer may choose the coding of each stream.

* `readStream_bytes`: the header and the payload are read back, and exactly their bytes are used.
* `readInts_of`: **a stream of whole numbers is read back, whatever coding was chosen**: plain,
  differences, runs or both; as variable-length numbers or as words of fixed width.
* `readBools_of`: the same for bits, whatever runs were chosen.
* `readSteps_of`, `readCodes_of`: the same for vertices, as steps or as codes along the Z-order curve.

The numbers in a header are whole numbers without a bound here; a program that keeps them in 32 bits
needs them below `2^32`.  FastPFOR is not covered.
-/

namespace Geodesy.MapLibre

open Elevation (writeVarint)

variable {α β : Type*}

/-! ### Readers -/

/-- A reader takes some bytes and returns what follows. -/
abbrev Reader (α : Type*) := List ℕ → Option (α × List ℕ)

/-- The reader gives `a` on the bytes `w`, whatever follows them. -/
def Gives (r : Reader α) (w : List ℕ) (a : α) : Prop := ∀ m, r (w ++ m) = some (a, m)

/-- Read nothing. -/
def give (a : α) : Reader α := fun l => some (a, l)

/-- Read one thing and go on. -/
def andThen (r : Reader α) (f : α → Reader β) : Reader β := fun l => (r l).bind fun p => f p.1 p.2

/-- Go on only when there is a value. -/
def check (o : Option α) : Reader α := fun l => o.map fun a => (a, l)

theorem gives_give (a : α) : Gives (give a) [] a := fun _ => rfl

theorem gives_check {o : Option α} {a : α} (h : o = some a) : Gives (check o) [] a := fun _ => by
  rw [check, h]; rfl

theorem Gives.andThen {r : Reader α} {f : α → Reader β} {w v : List ℕ} {a : α} {b : β} (h : Gives r w a)
    (h' : Gives (f a) v b) : Gives (andThen r f) (w ++ v) b := fun m => by
  rw [MapLibre.andThen, List.append_assoc, h, Option.bind_some, h']

/-- The last step reads nothing more. -/
theorem Gives.last {r : Reader α} {f : α → Reader β} {w : List ℕ} {a : α} {b : β} (h : Gives r w a)
    (h' : Gives (f a) [] b) : Gives (MapLibre.andThen r f) w b := by
  have := h.andThen h'
  rwa [List.append_nil] at this

/-- The first step reads nothing. -/
theorem Gives.first {r : Reader α} {f : α → Reader β} {v : List ℕ} {a : α} {b : β} (h : Gives r [] a)
    (h' : Gives (f a) v b) : Gives (MapLibre.andThen r f) v b := h.andThen h'

/-- One byte. -/
def byte : Reader ℕ
  | [] => none
  | b :: l => some (b, l)

theorem gives_byte (b : ℕ) : Gives byte [b] b := fun _ => rfl

theorem gives_num (n : ℕ) : Gives readNum (writeVarint n) n := fun m => readNum_writeVarint n m

theorem gives_takeN (w : List ℕ) : Gives (takeN w.length) w w := fun m => takeN_append w m

/-- The same reader `n` times. -/
def times (r : Reader α) : ℕ → Reader (List α)
  | 0 => give []
  | n + 1 => andThen r fun a => andThen (times r n) fun l => give (a :: l)

theorem gives_times {r : Reader α} {f : α → List ℕ} {l : List α} (h : ∀ a ∈ l, Gives r (f a) a) :
    Gives (times r l.length) (l.flatMap f) l := by
  induction l with
  | nil => exact gives_give []
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    exact h1.andThen ((ih h2).last (gives_give _))

/-- Read until nothing is left; `fuel` bounds the number of steps. -/
def untilEnd (r : Reader α) : ℕ → List ℕ → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: l => (r (b :: l)).bind fun p => (untilEnd r fuel p.2).map (p.1 :: ·)

theorem untilEnd_flatMap {r : Reader α} {f : α → List ℕ} (l : List α) (h : ∀ a ∈ l, Gives r (f a) a)
    (h0 : ∀ a ∈ l, f a ≠ []) (fuel : ℕ) (hf : (l.flatMap f).length ≤ fuel) :
    untilEnd r fuel (l.flatMap f) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 h0
    have hp := List.length_pos_iff.2 h3
    rw [List.flatMap_cons, List.length_append] at hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have e := h1 (l.flatMap f)
    rw [List.flatMap_cons]
    generalize hw : f a ++ l.flatMap f = w at e ⊢
    cases w with
    | nil => exact absurd (List.append_eq_nil_iff.1 hw).1 h3
    | cons b w => rw [untilEnd, e, Option.bind_some, ih h2 h4 fuel (by omega)]; rfl

/-! ### Header and payload -/

/-- A stream: what it is for, how it is coded, how many values, more numbers, and the bytes. -/
structure Stream where
  role : ℕ
  coding : ℕ
  count : ℕ
  extra : List ℕ
  payload : List ℕ
deriving DecidableEq

/-- How many more numbers the header has: two for runs, but not in a stream of bits, and two for codes
along the Z-order curve. -/
def extraCount (bits : Bool) (coding : ℕ) : ℕ :=
  if coding / 32 = 4 then 2 else if (coding / 32 = 3 ∨ coding / 4 % 8 = 3) ∧ bits = false then 2 else 0

/-- The bytes of a stream. -/
def Stream.bytes (s : Stream) : List ℕ :=
  [s.role] ++ ([s.coding] ++ (writeVarint s.count ++ (writeVarint s.payload.length ++
    (s.extra.flatMap writeVarint ++ s.payload))))

/-- Read a stream. -/
def readStream (bits : Bool) : Reader Stream :=
  andThen byte fun role => andThen byte fun coding => andThen readNum fun count =>
    andThen readNum fun size => andThen (times readNum (extraCount bits coding)) fun extra =>
      andThen (takeN size) fun payload => give ⟨role, coding, count, extra, payload⟩

/-- **A stream is read back.** -/
theorem readStream_bytes {bits : Bool} {s : Stream} (h : s.extra.length = extraCount bits s.coding) :
    Gives (readStream bits) s.bytes s :=
  (gives_byte _).andThen ((gives_byte _).andThen ((gives_num _).andThen ((gives_num _).andThen
    ((h ▸ gives_times fun a _ => gives_num a).andThen ((gives_takeN _).last (gives_give _))))))

/-! ### Words in bytes -/

/-- The lowest byte first. -/
def lowFirst : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 256 :: lowFirst k (n / 256)

/-- Back again. -/
def ofLowFirst : List ℕ → ℕ
  | [] => 0
  | b :: l => b + 256 * ofLowFirst l

theorem lowFirst_length (k n : ℕ) : (lowFirst k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [lowFirst, List.length_cons, ih]

theorem ofLowFirst_lowFirst {k n : ℕ} (h : n < 256 ^ k) : ofLowFirst (lowFirst k n) = n := by
  induction k generalizing n with
  | zero => simp at h; simp [lowFirst, ofLowFirst, h]
  | succ k ih =>
    rw [lowFirst, ofLowFirst, ih (Nat.div_lt_of_lt_mul (by rw [pow_succ] at h; linarith))]
    omega

/-- Words of fixed width, or variable-length numbers. -/
inductive Layout
  | fixed
  | varint
deriving DecidableEq

variable {b : ℕ}

/-- The bytes of a word of `b` bytes. -/
def wordBytes (y : Layout) (v : BitVec (8 * b)) : List ℕ :=
  match y with
  | .fixed => lowFirst b v.toNat
  | .varint => writeVarint v.toNat

/-- Read a word of `b` bytes; a larger number is refused. -/
def readWord (b : ℕ) (y : Layout) : Reader (BitVec (8 * b)) :=
  match y with
  | .fixed => andThen (takeN b) fun w => give (BitVec.ofNat _ (ofLowFirst w))
  | .varint => andThen readNum fun n => check (if n < 2 ^ (8 * b) then some (BitVec.ofNat _ n) else none)

theorem gives_word (y : Layout) (v : BitVec (8 * b)) : Gives (readWord b y) (wordBytes y v) v := by
  cases y with
  | fixed =>
    have h := gives_takeN (lowFirst b v.toNat)
    rw [lowFirst_length] at h
    refine Gives.last (f := fun w => give (BitVec.ofNat _ (ofLowFirst w))) h ?_
    rw [ofLowFirst_lowFirst (by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact v.isLt), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact gives_give v
  | varint =>
    refine Gives.last (f := fun n => check (if n < 2 ^ (8 * b) then some (BitVec.ofNat _ n) else none))
      (gives_num v.toNat) (gives_check ?_)
    rw [ite_eq_left v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wordBytes_ne_nil (hb : 0 < b) (y : Layout) (v : BitVec (8 * b)) : wordBytes y v ≠ [] := by
  cases y with
  | fixed => exact fun h => by have := lowFirst_length b v.toNat; rw [show lowFirst b v.toNat = [] from h] at this; simp at this; omega
  | varint => exact fun h => by have := (strict_writeVarint v.toNat).1; rw [show writeVarint v.toNat = [] from h] at this; exact this

/-! ### Whole numbers -/

/-- The number of a way and a layout. -/
def codingOf (way : Way) (y : Layout) : ℕ :=
  (match way with | .plain => 0 | .delta => 32 | .rle => 96 | .deltaRle => 44) +
    match y with | .fixed => 0 | .varint => 2

/-- Which way and layout a number means. -/
def ofCoding : ℕ → Option (Way × Layout)
  | 0 => some (.plain, .fixed)
  | 2 => some (.plain, .varint)
  | 32 => some (.delta, .fixed)
  | 34 => some (.delta, .varint)
  | 96 => some (.rle, .fixed)
  | 98 => some (.rle, .varint)
  | 44 => some (.deltaRle, .fixed)
  | 46 => some (.deltaRle, .varint)
  | _ => none

theorem ofCoding_codingOf (way : Way) (y : Layout) : ofCoding (codingOf way y) = some (way, y) := by
  cases way <;> cases y <;> rfl

/-- A stream of whole numbers, coded in the way chosen.  With runs the first count is `count`: the tiles
of the project have the number of words there, the text of the format says the number of values, and a
reader does not need it. -/
def intStream (role count : ℕ) (way : Way) (y : Layout) (signed : Bool) (l : List (BitVec (8 * b))) :
    Stream :=
  let t := write way signed l
  ⟨role, codingOf way y, if way.runs then count else t.2.1, if way.runs then [t.1, t.2.1] else [], t.2.2.flatMap (wordBytes y)⟩

/-- **The stream holds these numbers**, in some way. -/
def IsInts (signed : Bool) (l : List (BitVec (8 * b))) (s : Stream) : Prop :=
  l.length < 2 ^ (8 * b) ∧ ∃ way y, s = intStream s.role s.count way y signed l

/-- Read the numbers of a stream. -/
def readInts (b : ℕ) (signed : Bool) (s : Stream) : Option (List (BitVec (8 * b))) :=
  (ofCoding s.coding).bind fun c => (untilEnd (readWord b c.2) s.payload.length s.payload).bind fun ws =>
    if c.1.runs then match s.extra with
      | [k, n] => read c.1 signed (k, n, ws)
      | _ => none
    else read c.1 signed (0, s.count, ws)

theorem IsInts.extra {signed : Bool} {l : List (BitVec (8 * b))} {s : Stream} (h : IsInts signed l s) :
    s.extra.length = extraCount false s.coding := by
  obtain ⟨-, way, y, h⟩ := h
  rw [h]
  cases way <;> cases y <;> simp [intStream, codingOf, extraCount, Way.runs]

/-- **Whole numbers are read back, whatever coding was chosen.** -/
theorem readInts_of (hb : 0 < b) {signed : Bool} {l : List (BitVec (8 * b))} {s : Stream}
    (h : IsInts signed l s) : readInts b signed s = some l := by
  obtain ⟨hl, way, y, h⟩ := h
  rw [h, readInts, intStream]
  dsimp only
  rw [ofCoding_codingOf, Option.bind_some, untilEnd_flatMap _ (fun a _ => gives_word y a)
    (fun a _ => wordBytes_ne_nil hb y a) _ le_rfl, Option.bind_some]
  have := read_write way signed l hl
  cases way <;> simpa [Way.runs, write] using this

/-- Lengths, places and kinds: numbers of 32 bits without a sign. -/
def IsNats (l : List ℕ) (s : Stream) : Prop :=
  ∃ ws : List (BitVec (8 * 4)), ws.map BitVec.toNat = l ∧ IsInts false ws s

/-- Read them. -/
def readNats (s : Stream) : Option (List ℕ) := (readInts 4 false s).map (List.map BitVec.toNat)

theorem readNats_of {l : List ℕ} {s : Stream} (h : IsNats l s) : readNats s = some l := by
  obtain ⟨ws, rfl, h⟩ := h
  rw [readNats, readInts_of (by decide) h]; rfl

/-! ### Bits -/

/-- Eight bits in a byte. -/
def pack (l : List Bool) : List ℕ :=
  if _h : l = [] then [] else ofBits (l.take 8) :: pack (l.drop 8)
termination_by l.length
decreasing_by have := List.length_pos_iff.2 _h; simp; omega

theorem toBits_eq (l : List Bool) (k : ℕ) :
    toBits (l.length + k) (ofBits l) = l ++ List.replicate k false := by
  induction l with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.length_nil, Nat.zero_add, List.nil_append, ofBits] at ih ⊢
      rw [toBits, List.replicate_succ, Nat.zero_div, ih]; rfl
  | cons a l ih =>
    rw [List.length_cons, Nat.add_right_comm, ofBits, toBits]
    have h1 : (a.toNat + 2 * ofBits l) / 2 = ofBits l := by cases a <;> simp; omega
    have h2 : ((a.toNat + 2 * ofBits l) % 2 == 1) = a := by cases a <;> simp
    rw [h1, h2, ih, List.cons_append]

/-- **The bits come back**, and then only `false`. -/
theorem unpack_pack (l : List Bool) : ∃ k, (pack l).flatMap (toBits 8) = l ++ List.replicate k false := by
  induction l using pack.induct with
  | case1 => exact ⟨0, by rw [pack]; simp⟩
  | case2 l h ih =>
    obtain ⟨k, hk⟩ := ih
    rw [pack, dite_eq_right h, List.flatMap_cons, hk]
    by_cases h8 : 8 ≤ l.length
    · refine ⟨k, ?_⟩
      have := toBits_eq (l.take 8) 0
      rw [List.length_take, Nat.min_eq_left h8, List.replicate_zero, List.append_nil] at this
      rw [this, ← List.append_assoc, List.take_append_drop]
    · refine ⟨8 - l.length + k, ?_⟩
      have := toBits_eq l (8 - l.length)
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), this, List.nil_append,
        List.append_assoc, List.replicate_append_replicate]

/-- **The stream holds these bits**, in runs chosen in some way. -/
def IsBools (l : List Bool) (s : Stream) : Prop :=
  ∃ rs : List Run, (∀ r ∈ rs, r.Fits) ∧ rs.flatMap Run.bytes = pack l ∧
    s = ⟨s.role, 96, l.length, [], rs.flatMap Run.stored⟩

/-- Read the bits of a stream. -/
def readBools (s : Stream) : Option (List Bool) :=
  if s.coding = 96 then (readBytes s.payload.length s.payload).bind fun bs =>
    if bs.length = (s.count + 7) / 8 then some ((bs.flatMap (toBits 8)).take s.count) else none
  else none

theorem pack_length (l : List Bool) : (pack l).length = (l.length + 7) / 8 := by
  induction l using pack.induct with
  | case1 => rw [pack]; simp
  | case2 l h ih =>
    have := List.length_pos_iff.2 h
    rw [pack, dite_eq_right h, List.length_cons, ih, List.length_drop]; omega

theorem Run.length_stored (rs : List Run) : rs.length ≤ (rs.flatMap Run.stored).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ r.stored.length := by cases r <;> simp [Run.stored]
    omega

/-- **Bits are read back, whatever runs were chosen.** -/
theorem readBools_of {l : List Bool} {s : Stream} (h : IsBools l s) : readBools s = some l := by
  obtain ⟨rs, h1, h2, h3⟩ := h
  obtain ⟨k, hk⟩ := unpack_pack l
  rw [h3, readBools]
  dsimp only
  rw [ite_eq_left rfl, readBytes_writeRuns rs h1 _ (Run.length_stored rs), Option.bind_some, h2, pack_length,
    ite_eq_left rfl, hk, List.take_left' rfl]

theorem IsBools.extra {l : List Bool} {s : Stream} (h : IsBools l s) :
    s.extra.length = extraCount true s.coding := by
  obtain ⟨rs, -, -, h⟩ := h
  rw [h]; simp [extraCount]

/-! ### Vertices -/

/-- A vertex: two numbers of 32 bits. -/
abbrev Vertex := BitVec (8 * 4) × BitVec (8 * 4)

/-- **The stream holds these vertices** as steps from one to the next. -/
def IsSteps (vs : List Vertex) (s : Stream) : Prop :=
  ∃ y : Layout, s = ⟨s.role, 64 + (match y with | .fixed => 0 | .varint => 2), 2 * vs.length, [],
    (writeVertices vs).flatMap (wordBytes y)⟩

/-- Read them. -/
def readSteps (s : Stream) : Option (List Vertex) :=
  (if s.coding = 64 then some .fixed else if s.coding = 66 then some .varint else none).bind fun y =>
    (untilEnd (readWord 4 y) s.payload.length s.payload).bind fun ws =>
      if ws.length = s.count then readVertices ws else none

theorem writeVertices_length {w : ℕ} (l : List (BitVec w × BitVec w)) :
    (writeVertices l).length = 2 * l.length := by
  rw [writeVertices, List.length_map, ← delta_length 0 l]
  generalize delta 0 l = m
  induction m with
  | nil => rfl
  | cons p m ih => rw [interleave, List.length_cons, List.length_cons, ih, List.length_cons]; ring

theorem readSteps_of {vs : List Vertex} {s : Stream} (h : IsSteps vs s) : readSteps s = some vs := by
  obtain ⟨y, h⟩ := h
  have hu := untilEnd_flatMap (writeVertices vs) (fun a _ => gives_word y a)
    (fun a _ => wordBytes_ne_nil (by decide) y a) _ le_rfl
  rw [h, readSteps]
  cases y <;> simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Option.bind_some, hu,
    writeVertices_length, readVertices_writeVertices]

/-- The code of a vertex along the Z-order curve, after both numbers are shifted. -/
def zCode (bits : ℕ) (shift : BitVec (8 * 4)) (v : Vertex) : BitVec (8 * 4) :=
  BitVec.ofNat _ (Tiles.morton bits (v.1 + shift).toNat (v.2 + shift).toNat)

/-- And back. -/
def ofZCode (bits : ℕ) (shift c : BitVec (8 * 4)) : Vertex :=
  let p := Tiles.mortonDecode bits c.toNat
  (BitVec.ofNat _ p.1 - shift, BitVec.ofNat _ p.2 - shift)

/-- **A vertex comes back from its code**, when at most `16` bits are used for each number and both fit. -/
theorem ofZCode_zCode {bits : ℕ} (hb : bits ≤ 16) {shift : BitVec (8 * 4)} {v : Vertex}
    (h1 : (v.1 + shift).toNat < 2 ^ bits) (h2 : (v.2 + shift).toNat < 2 ^ bits) :
    ofZCode bits shift (zCode bits shift v) = v := by
  have h3 : Tiles.morton bits (v.1 + shift).toNat (v.2 + shift).toNat < 2 ^ (8 * 4) := by
    have h := (Tiles.mortonEquiv bits (⟨_, h1⟩, ⟨_, h2⟩)).isLt
    rw [Tiles.mortonEquiv_val] at h
    exact h.trans_le ((Nat.pow_le_pow_right (by decide) hb).trans (by norm_num))
  rw [ofZCode, zCode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3, Tiles.mortonDecode_morton bits _ _ h1 h2]
  ext1 <;> simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, add_sub_cancel_right]

/-- **The stream holds these vertices** as codes along the Z-order curve, each as the difference from
the one before. -/
def IsCodes (vs : List Vertex) (s : Stream) : Prop :=
  ∃ (y : Layout) (bits : ℕ) (shift : BitVec (8 * 4)), (bits ≤ 16 ∧ shift.toNat < 2 ^ 31) ∧
    (∀ v ∈ vs, (v.1 + shift).toNat < 2 ^ bits ∧ (v.2 + shift).toNat < 2 ^ bits) ∧
      s = ⟨s.role, 132 + (match y with | .fixed => 0 | .varint => 2), vs.length, [bits, shift.toNat],
        (delta 0 (vs.map (zCode bits shift))).flatMap (wordBytes y)⟩

/-- Read them. -/
def readCodes (s : Stream) : Option (List Vertex) :=
  (if s.coding = 132 then some .fixed else if s.coding = 134 then some .varint else none).bind fun y =>
    match s.extra with
    | [bits, shift] => (untilEnd (readWord 4 y) s.payload.length s.payload).bind fun ws =>
        if ws.length = s.count ∧ bits ≤ 16 ∧ shift < 2 ^ 31 then
          some ((undelta 0 ws).map (ofZCode bits (BitVec.ofNat _ shift))) else none
    | _ => none

theorem readCodes_of {vs : List Vertex} {s : Stream} (h : IsCodes vs s) : readCodes s = some vs := by
  obtain ⟨y, bits, shift, ⟨hb, hs⟩, hv, h⟩ := h
  have hu := untilEnd_flatMap (delta 0 (vs.map (zCode bits shift))) (fun a _ => gives_word y a)
    (fun a _ => wordBytes_ne_nil (by decide) y a) _ le_rfl
  have hm : (vs.map (zCode bits shift)).map (ofZCode bits shift) = vs := by
    rw [List.map_map]
    exact (List.map_congr_left fun v h => ofZCode_zCode hb (hv v h).1 (hv v h).2).trans (List.map_id vs)
  rw [h, readCodes]
  cases y <;> simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Option.bind_some, hu, delta_length,
    List.length_map, hb, hs, and_self, undelta_delta, BitVec.ofNat_toNat, BitVec.setWidth_eq, hm]

theorem IsSteps.extra {vs : List Vertex} {s : Stream} (h : IsSteps vs s) :
    s.extra.length = extraCount false s.coding := by
  obtain ⟨y, h⟩ := h
  rw [h]; cases y <;> simp [extraCount]

theorem IsCodes.extra {vs : List Vertex} {s : Stream} (h : IsCodes vs s) :
    s.extra.length = extraCount false s.coding := by
  obtain ⟨y, bits, shift, -, -, h⟩ := h
  rw [h]; cases y <;> simp [extraCount]

end Geodesy.MapLibre
