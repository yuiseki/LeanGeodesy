import LeanGeodesy.MapLibre.Blocks
import LeanGeodesy.Tiles.Morton

/-!
# The streams of a MapLibre tile, from their bytes

A stream is a header and a payload.  The header says what the stream is for, how its numbers are
coded, how many there are and how many bytes follow.  A writer may choose the coding of each stream.

* `readStream_bytes`: the header and the payload are read back, and exactly their bytes are used.
* `readInts_of`: **a stream of whole numbers is read back, whatever coding was chosen**: plain,
  differences, runs or both; as variable-length numbers, as words of fixed width, or in blocks
  (FastPFOR).
* `readBools_of`: the same for bits, as they are or in runs.
* `readSteps_of`, `readCodes_of`: the same for vertices, as steps or as codes along the Z-order curve.

The numbers in a header are whole numbers without a bound here; a program that keeps them in 32 bits
needs them below `2^32`.
-/

namespace Geodesy.MapLibre

open Elevation (writeVarint)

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

/-- Each word on its own: in a fixed number of bytes, or as a variable-length number. -/
inductive Each
  | fixed
  | varint
deriving DecidableEq

/-- How words are laid out in bytes: each on its own, or in blocks (FastPFOR). -/
inductive Layout
  | each (y : Each)
  | blocks
deriving DecidableEq

variable {b : ℕ}

/-- The bytes of a word of `b` bytes. -/
def wordBytes (y : Each) (v : BitVec (8 * b)) : List ℕ :=
  match y with
  | .fixed => lowFirst b v.toNat
  | .varint => writeVarint v.toNat

/-- Read a word of `b` bytes; a larger number is refused. -/
def readWord (b : ℕ) (y : Each) : Reader (BitVec (8 * b)) :=
  match y with
  | .fixed => andThen (takeN b) fun w => give (BitVec.ofNat _ (ofLowFirst w))
  | .varint => andThen readNum fun n => check (if n < 2 ^ (8 * b) then some (BitVec.ofNat _ n) else none)

theorem gives_word (y : Each) (v : BitVec (8 * b)) : Gives (readWord b y) (wordBytes y v) v := by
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

theorem wordBytes_ne_nil (hb : 0 < b) (y : Each) (v : BitVec (8 * b)) : wordBytes y v ≠ [] := by
  cases y with
  | fixed =>
    exact fun h => by
      have := lowFirst_length b v.toNat; rw [show lowFirst b v.toNat = [] from h] at this; simp at this; omega
  | varint =>
    exact fun h => by
      have := (strict_writeVarint v.toNat).1; rw [show writeVarint v.toNat = [] from h] at this; exact this

/-- **The bytes hold these words.**  Blocks are for words of 32 bits only. -/
def IsWords : Layout → List (BitVec (8 * b)) → List ℕ → Prop
  | .each y, ws, w => w = ws.flatMap (wordBytes y)
  | .blocks, ws, w => b = 4 ∧ IsPacked formOne (ws.map BitVec.toNat) w

/-- Read them. -/
def readWords (b : ℕ) : Layout → List ℕ → Option (List (BitVec (8 * b)))
  | .each y, w => untilEnd (readWord b y) w.length w
  | .blocks, w => if b = 4 then (readPacked formOne w).bind fun l =>
      l.mapM fun n => if n < 2 ^ (8 * b) then some (BitVec.ofNat _ n) else none else none

theorem mapM_toNat {w : ℕ} (ws : List (BitVec w)) :
    ((ws.map BitVec.toNat).mapM fun n => if n < 2 ^ w then some (BitVec.ofNat w n) else none) = some ws := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    rw [List.map_cons, List.mapM_cons, ih, ite_eq_left v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

/-- **The words are read back.** -/
theorem readWords_of (hb : 0 < b) {y : Layout} {ws : List (BitVec (8 * b))} {w : List ℕ}
    (h : IsWords y ws w) : readWords b y w = some ws := by
  cases y with
  | each y =>
    rw [show w = ws.flatMap (wordBytes y) from h]
    exact untilEnd_flatMap _ (fun a _ => gives_word y a) (fun a _ => wordBytes_ne_nil hb y a) _ le_rfl
  | blocks =>
    obtain ⟨h4, h⟩ := h
    rw [readWords, ite_eq_left h4, readPacked_of formOne_good h, Option.bind_some, mapM_toNat]

/-- The lowest two bits of a coding. -/
def Layout.code : Layout → ℕ
  | .each .fixed => 0
  | .blocks => 1
  | .each .varint => 2

/-- The layout that they mean. -/
def Layout.ofCode : ℕ → Option Layout
  | 0 => some (.each .fixed)
  | 1 => some .blocks
  | 2 => some (.each .varint)
  | _ => none

theorem Layout.ofCode_code (y : Layout) : Layout.ofCode y.code = some y := by
  rcases y with (_ | _) | _ <;> rfl

theorem Layout.code_lt (y : Layout) : y.code < 4 := by rcases y with (_ | _) | _ <;> decide

/-! ### Whole numbers -/

/-- The number of a way. -/
def Way.code : Way → ℕ
  | .plain => 0
  | .delta => 8
  | .rle => 24
  | .deltaRle => 11

/-- The way that a number means. -/
def Way.ofCode : ℕ → Option Way
  | 0 => some .plain
  | 8 => some .delta
  | 24 => some .rle
  | 11 => some .deltaRle
  | _ => none

theorem Way.ofCode_code (way : Way) : Way.ofCode way.code = some way := by cases way <;> rfl

/-- A stream of whole numbers, coded in the way chosen, with the bytes `w`.  With runs the first count is
`count`: the tiles of the project have the number of words there, the text of the format says the number
of values, and a reader does not need it. -/
def intStream (role count : ℕ) (way : Way) (y : Layout) (signed : Bool) (l : List (BitVec (8 * b)))
    (w : List ℕ) : Stream :=
  let t := write way signed l
  ⟨role, 4 * way.code + y.code, if way.runs then count else t.2.1, if way.runs then [t.1, t.2.1] else [], w⟩

/-- **The stream holds these numbers**, in some way. -/
def IsInts (signed : Bool) (l : List (BitVec (8 * b))) (s : Stream) : Prop :=
  l.length < 2 ^ (8 * b) ∧ ∃ way y w, IsWords y (write way signed l).2.2 w ∧
    s = intStream s.role s.count way y signed l w

/-- Read the numbers of a stream. -/
def readInts (b : ℕ) (signed : Bool) (s : Stream) : Option (List (BitVec (8 * b))) :=
  (Way.ofCode (s.coding / 4)).bind fun way => (Layout.ofCode (s.coding % 4)).bind fun y =>
    (readWords b y s.payload).bind fun ws =>
      if way.runs then match s.extra with
        | [k, n] => read way signed (k, n, ws)
        | _ => none
      else read way signed (0, s.count, ws)

theorem IsInts.extra {signed : Bool} {l : List (BitVec (8 * b))} {s : Stream} (h : IsInts signed l s) :
    s.extra.length = extraCount false s.coding := by
  obtain ⟨-, way, y, w, -, h⟩ := h
  rw [h]
  cases way <;> rcases y with (_ | _) | _ <;> simp [intStream, Way.code, Layout.code, extraCount, Way.runs]

/-- The two parts of a coding. -/
theorem coding_parts (k : ℕ) (y : Layout) : (4 * k + y.code) / 4 = k ∧ (4 * k + y.code) % 4 = y.code := by
  have := y.code_lt
  omega

/-- **Whole numbers are read back, whatever coding was chosen.** -/
theorem readInts_of (hb : 0 < b) {signed : Bool} {l : List (BitVec (8 * b))} {s : Stream}
    (h : IsInts signed l s) : readInts b signed s = some l := by
  obtain ⟨hl, way, y, w, hw, h⟩ := h
  rw [h, readInts, intStream]
  dsimp only
  rw [(coding_parts _ _).1, (coding_parts _ _).2, Way.ofCode_code, Option.bind_some, Layout.ofCode_code,
    Option.bind_some, readWords_of hb hw, Option.bind_some]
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

/-- **The bytes hold these bits**, eight in each; the bits that are left in the last byte do not matter. -/
def HoldsBits (l : List Bool) (bs : List ℕ) : Prop :=
  bs.length = (l.length + 7) / 8 ∧ (bs.flatMap (toBits 8)).take l.length = l

/-- **The stream holds these bits**: the bytes as they are, or in runs chosen in some way. -/
def IsBools (l : List Bool) (s : Stream) : Prop :=
  (HoldsBits l s.payload ∧ s = ⟨s.role, 0, l.length, [], s.payload⟩) ∨
  ∃ rs : List Run, (∀ r ∈ rs, r.Fits) ∧ HoldsBits l (rs.flatMap Run.bytes) ∧
    s = ⟨s.role, 96, l.length, [], rs.flatMap Run.stored⟩

/-- Read the bits of a stream. -/
def readBools (s : Stream) : Option (List Bool) :=
  (if s.coding = 0 then some s.payload else
    if s.coding = 96 then readBytes s.payload.length s.payload else none).bind fun bs =>
      if bs.length = (s.count + 7) / 8 then some ((bs.flatMap (toBits 8)).take s.count) else none

theorem pack_length (l : List Bool) : (pack l).length = (l.length + 7) / 8 := by
  induction l using pack.induct with
  | case1 => rw [pack]; simp
  | case2 l h ih =>
    have := List.length_pos_iff.2 h
    rw [pack, dite_eq_right h, List.length_cons, ih, List.length_drop]; omega

/-- Zeros may fill the last byte. -/
theorem holdsBits_pack (l : List Bool) : HoldsBits l (pack l) := by
  obtain ⟨k, hk⟩ := unpack_pack l
  exact ⟨pack_length l, by rw [hk, List.take_left' rfl]⟩

theorem Run.length_stored (rs : List Run) : rs.length ≤ (rs.flatMap Run.stored).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ r.stored.length := by cases r <;> simp [Run.stored]
    omega

/-- **Bits are read back, whatever runs were chosen.** -/
theorem readBools_of {l : List Bool} {s : Stream} (h : IsBools l s) : readBools s = some l := by
  rcases h with ⟨h1, h2⟩ | ⟨rs, h1, h2, h3⟩
  · rw [h2, readBools]
    dsimp only
    rw [ite_eq_left rfl, Option.bind_some, ite_eq_left h1.1, h1.2]
  · rw [h3, readBools]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left rfl, readBytes_writeRuns rs h1 _ (Run.length_stored rs),
      Option.bind_some, ite_eq_left h2.1, h2.2]

theorem IsBools.extra {l : List Bool} {s : Stream} (h : IsBools l s) :
    s.extra.length = extraCount true s.coding := by
  rcases h with ⟨-, h⟩ | ⟨rs, -, -, h⟩ <;> rw [h] <;> simp [extraCount]

/-! ### Vertices -/

/-- A vertex: two numbers of 32 bits. -/
abbrev Vertex := BitVec (8 * 4) × BitVec (8 * 4)

/-- The words of vertices that are stored as they are. -/
def plainVertices (vs : List Vertex) : List (BitVec (8 * 4)) := (interleave vs).map zigzag

/-- **The stream holds these vertices** as they are, or as steps from one to the next. -/
def IsSteps (vs : List Vertex) (s : Stream) : Prop :=
  ∃ (y : Layout) (w : List ℕ),
    (IsWords y (plainVertices vs) w ∧ s = ⟨s.role, 4 * 0 + y.code, 2 * vs.length, [], w⟩) ∨
    (IsWords y (writeVertices vs) w ∧ s = ⟨s.role, 4 * 16 + y.code, 2 * vs.length, [], w⟩)

/-- Read them. -/
def readSteps (s : Stream) : Option (List Vertex) :=
  (Layout.ofCode (s.coding % 4)).bind fun y => (readWords 4 y s.payload).bind fun ws =>
    if ws.length = s.count then
      if s.coding / 4 = 0 then pairs (ws.map unzigzag) else
        if s.coding / 4 = 16 then readVertices ws else none
    else none

theorem interleave_length {α : Type*} (m : List (α × α)) : (interleave m).length = 2 * m.length := by
  induction m with
  | nil => rfl
  | cons p m ih => rw [interleave, List.length_cons, List.length_cons, ih, List.length_cons]; ring

theorem writeVertices_length {w : ℕ} (l : List (BitVec w × BitVec w)) :
    (writeVertices l).length = 2 * l.length := by
  rw [writeVertices, List.length_map, interleave_length, delta_length]

theorem readSteps_of {vs : List Vertex} {s : Stream} (h : IsSteps vs s) : readSteps s = some vs := by
  obtain ⟨y, w, ⟨hw, h⟩ | ⟨hw, h⟩⟩ := h
  · rw [h, readSteps]
    dsimp only
    rw [(coding_parts _ _).1, (coding_parts _ _).2, Layout.ofCode_code, Option.bind_some,
      readWords_of (by decide) hw, Option.bind_some,
      ite_eq_left (by rw [plainVertices, List.length_map, interleave_length]), ite_eq_left rfl, plainVertices,
      List.map_map, show (unzigzag ∘ zigzag : BitVec (8 * 4) → _) = id from funext unzigzag_zigzag, List.map_id,
      pairs_interleave]
  · rw [h, readSteps]
    dsimp only
    rw [(coding_parts _ _).1, (coding_parts _ _).2, Layout.ofCode_code, Option.bind_some,
      readWords_of (by decide) hw, Option.bind_some, ite_eq_left (writeVertices_length vs),
      ite_eq_right (by decide), ite_eq_left rfl, readVertices_writeVertices]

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
  ∃ (y : Layout) (w : List ℕ) (bits : ℕ) (shift : BitVec (8 * 4)), (bits ≤ 16 ∧ shift.toNat < 2 ^ 31) ∧
    (∀ v ∈ vs, (v.1 + shift).toNat < 2 ^ bits ∧ (v.2 + shift).toNat < 2 ^ bits) ∧
      IsWords y (delta 0 (vs.map (zCode bits shift))) w ∧
        s = ⟨s.role, 4 * 33 + y.code, vs.length, [bits, shift.toNat], w⟩

/-- Read them. -/
def readCodes (s : Stream) : Option (List Vertex) :=
  if s.coding / 4 = 33 then (Layout.ofCode (s.coding % 4)).bind fun y => match s.extra with
    | [bits, shift] => (readWords 4 y s.payload).bind fun ws =>
        if ws.length = s.count ∧ bits ≤ 16 ∧ shift < 2 ^ 31 then
          some ((undelta 0 ws).map (ofZCode bits (BitVec.ofNat _ shift))) else none
    | _ => none
  else none

theorem readCodes_of {vs : List Vertex} {s : Stream} (h : IsCodes vs s) : readCodes s = some vs := by
  obtain ⟨y, w, bits, shift, ⟨hb, hs⟩, hv, hw, h⟩ := h
  have hm : (vs.map (zCode bits shift)).map (ofZCode bits shift) = vs := by
    rw [List.map_map]
    exact (List.map_congr_left fun v h => ofZCode_zCode hb (hv v h).1 (hv v h).2).trans (List.map_id vs)
  rw [h, readCodes]
  dsimp only
  rw [(coding_parts _ _).1, (coding_parts _ _).2, ite_eq_left rfl, Layout.ofCode_code, Option.bind_some,
    readWords_of (by decide) hw, Option.bind_some,
    ite_eq_left ⟨by rw [delta_length, List.length_map], hb, hs⟩, undelta_delta, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, hm]

theorem IsSteps.extra {vs : List Vertex} {s : Stream} (h : IsSteps vs s) :
    s.extra.length = extraCount false s.coding := by
  obtain ⟨y, w, ⟨-, h⟩ | ⟨-, h⟩⟩ := h <;> rw [h] <;> rcases y with (_ | _) | _ <;>
    simp [extraCount, Layout.code]

theorem IsCodes.extra {vs : List Vertex} {s : Stream} (h : IsCodes vs s) :
    s.extra.length = extraCount false s.coding := by
  obtain ⟨y, w, bits, shift, -, -, -, h⟩ := h
  rw [h]; rcases y with (_ | _) | _ <;> simp [extraCount, Layout.code]

end Geodesy.MapLibre
