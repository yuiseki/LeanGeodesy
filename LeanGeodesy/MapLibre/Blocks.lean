import LeanGeodesy.MapLibre.Reader

/-!
# FastPFOR as MapLibre Tile uses it

Numbers are stored in blocks, of 256 in version 1 and of 128 in version 2; a `Form` says what differs.  A block
keeps the lowest bits of each number, at a width that suits most of them; the bits above it, for the few numbers
that need more, are stored apart.  At most 65536 numbers form a page, which shares the lists of these higher bits.
Less than one block is left at the end and is stored in groups of seven bits.

* `readPacked_of`: **the numbers are read back, whatever width and exceptions were chosen for each block.**
* `pack_append`: packing a block at once is the same as packing it 32 numbers at a time.
* `isPacked_exists`: every list of such numbers can be stored.
-/

namespace Geodesy.MapLibre

/-! ### Numbers in another base -/

/-- The lowest `n` digits of `N` in base `B`, the lowest first. -/
def digitsOf (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, N => N % B :: digitsOf B n (N / B)

/-- The number with these digits. -/
def ofDigitsOf (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: l => d + B * ofDigitsOf B l

theorem digitsOf_length (B n N : ℕ) : (digitsOf B n N).length = n := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih => rw [digitsOf, List.length_cons, ih]

theorem digitsOf_lt {B : ℕ} (hB : 0 < B) (n N : ℕ) : ∀ d ∈ digitsOf B n N, d < B := by
  induction n generalizing N with
  | zero => simp [digitsOf]
  | succ n ih =>
    rw [digitsOf, List.forall_mem_cons]
    exact ⟨Nat.mod_lt _ hB, ih _⟩

theorem ofDigitsOf_digitsOf {B n N : ℕ} (h : N < B ^ n) : ofDigitsOf B (digitsOf B n N) = N := by
  induction n generalizing N with
  | zero => simp at h; simp [digitsOf, ofDigitsOf, h]
  | succ n ih =>
    rw [digitsOf, ofDigitsOf, ih (Nat.div_lt_of_lt_mul (by rw [pow_succ] at h; linarith))]
    exact Nat.mod_add_div N B

theorem digitsOf_ofDigitsOf {B : ℕ} {l : List ℕ} (h : ∀ d ∈ l, d < B) :
    digitsOf B l.length (ofDigitsOf B l) = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rw [List.length_cons, digitsOf, ofDigitsOf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, Nat.zero_add, ih h2]

theorem ofDigitsOf_lt {B : ℕ} {l : List ℕ} (h : ∀ d ∈ l, d < B) : ofDigitsOf B l < B ^ l.length := by
  induction l with
  | nil => simp [ofDigitsOf]
  | cons d l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    have := ih h2
    rw [ofDigitsOf, List.length_cons, pow_succ]
    nlinarith

theorem ofDigitsOf_append (B : ℕ) (a b : List ℕ) :
    ofDigitsOf B (a ++ b) = ofDigitsOf B a + B ^ a.length * ofDigitsOf B b := by
  induction a with
  | nil => simp [ofDigitsOf]
  | cons d a ih => rw [List.cons_append, ofDigitsOf, ih, ofDigitsOf, List.length_cons, pow_succ]; ring

/-- Zeros at the end change nothing. -/
theorem ofDigitsOf_zeros (B k : ℕ) (l : List ℕ) :
    ofDigitsOf B (l ++ List.replicate k 0) = ofDigitsOf B l := by
  have : ofDigitsOf B (List.replicate k 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, ofDigitsOf, ih, Nat.mul_zero]
  rw [ofDigitsOf_append, this, Nat.mul_zero, Nat.add_zero]

/-! ### Packed numbers -/

/-- How many words `n` numbers of `k` bits take. -/
def packedSize (k n : ℕ) : ℕ := (n * k + 31) / 32

/-- Pack numbers of `k` bits into words of 32 bits, the lowest bits first. -/
def packBits (k : ℕ) (l : List ℕ) : List ℕ :=
  digitsOf (2 ^ 32) (packedSize k l.length) (ofDigitsOf (2 ^ k) l)

/-- Take `n` numbers of `k` bits out of their words. -/
def unpackBits (k n : ℕ) (ws : List ℕ) : List ℕ := digitsOf (2 ^ k) n (ofDigitsOf (2 ^ 32) ws)

theorem packBits_length (k : ℕ) (l : List ℕ) : (packBits k l).length = packedSize k l.length :=
  digitsOf_length _ _ _

theorem packBits_lt (k : ℕ) (l : List ℕ) : ∀ w ∈ packBits k l, w < 2 ^ 32 :=
  digitsOf_lt (Nat.two_pow_pos 32) _ _

/-- **Packed numbers come back.** -/
theorem unpackBits_packBits {k : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a < 2 ^ k) :
    unpackBits k l.length (packBits k l) = l := by
  rw [unpackBits, packBits, ofDigitsOf_digitsOf, digitsOf_ofDigitsOf h]
  refine (ofDigitsOf_lt h).trans_le ?_
  rw [← pow_mul, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  rw [packedSize, Nat.mul_comm k]; omega

/-- **Packing in groups that fill whole words is the same as packing at once.** -/
theorem pack_append {k m : ℕ} {a : List ℕ} (b : List ℕ) (h : ∀ x ∈ a, x < 2 ^ k)
    (hm : a.length * k = 32 * m) : packBits k (a ++ b) = packBits k a ++ packBits k b := by
  have h1 : packedSize k a.length = m := by rw [packedSize, hm]; omega
  have h2 : packedSize k (a ++ b).length = m + packedSize k b.length := by
    rw [packedSize, packedSize, List.length_append, Nat.add_mul, hm]; omega
  have h3 : (2 ^ k) ^ a.length = (2 ^ 32) ^ m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k, hm]
  have key : ∀ (m n x y : ℕ), x < (2 ^ 32) ^ m →
      digitsOf (2 ^ 32) (m + n) (x + (2 ^ 32) ^ m * y) =
        digitsOf (2 ^ 32) m x ++ digitsOf (2 ^ 32) n y := by
    intro m n
    induction m with
    | zero => intro x y hx; simp at hx; simp [digitsOf, hx]
    | succ m ih =>
      intro x y hx
      rw [Nat.add_right_comm, digitsOf, digitsOf, List.cons_append]
      have e : (2 ^ 32) ^ (m + 1) * y = 2 ^ 32 * ((2 ^ 32) ^ m * y) := by rw [pow_succ]; ring
      rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide), ih]
      exact Nat.div_lt_of_lt_mul (by rw [pow_succ] at hx; linarith)
  rw [packBits, h2, ofDigitsOf_append, h3, key _ _ _ _ (h3 ▸ ofDigitsOf_lt h), packBits, packBits, h1]

/-! ### Bytes in words -/

/-- Four bytes in a word, the first one lowest, with zeros at the end. -/
def bytesToWords (l : List ℕ) : List ℕ :=
  if _h : l = [] then [] else ofDigitsOf 256 (l.take 4) :: bytesToWords (l.drop 4)
termination_by l.length
decreasing_by have := List.length_pos_iff.2 _h; simp; omega

/-- The bytes of the words. -/
def wordsToBytes (ws : List ℕ) : List ℕ := ws.flatMap (digitsOf 256 4)

theorem bytesToWords_length (l : List ℕ) : (bytesToWords l).length = (l.length + 3) / 4 := by
  induction l using bytesToWords.induct with
  | case1 => rw [bytesToWords]; simp
  | case2 l h ih =>
    have := List.length_pos_iff.2 h
    rw [bytesToWords, dite_eq_right h, List.length_cons, ih, List.length_drop]; omega

/-- **The bytes come back**, and then only zeros. -/
theorem wordsToBytes_bytesToWords {l : List ℕ} (h : ∀ b ∈ l, b < 256) :
    ∃ k, wordsToBytes (bytesToWords l) = l ++ List.replicate k 0 := by
  induction l using bytesToWords.induct with
  | case1 => exact ⟨0, by rw [bytesToWords]; simp [wordsToBytes]⟩
  | case2 l h0 ih =>
    obtain ⟨k, hk⟩ := ih fun b hb => h b (List.mem_of_mem_drop hb)
    rw [bytesToWords, dite_eq_right h0, wordsToBytes, List.flatMap_cons, ← wordsToBytes, hk]
    by_cases h4 : 4 ≤ l.length
    · refine ⟨k, ?_⟩
      have := digitsOf_ofDigitsOf (B := 256) (l := l.take 4) fun b hb => h b (List.mem_of_mem_take hb)
      rw [List.length_take, Nat.min_eq_left h4] at this
      rw [this, ← List.append_assoc, List.take_append_drop]
    · refine ⟨4 - l.length + k, ?_⟩
      have := digitsOf_ofDigitsOf (B := 256) (l := l ++ List.replicate (4 - l.length) 0) (by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact h b hb
        · rw [List.eq_of_mem_replicate hb]; decide)
      rw [ofDigitsOf_zeros, List.length_append, List.length_replicate, Nat.add_sub_cancel' (by omega)] at this
      rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), this, List.nil_append,
        List.append_assoc, List.replicate_append_replicate]

/-! ### The numbers at the end -/

/-- Seven bits in each byte; the highest bit marks the last one. -/
def writeLast (n : ℕ) : List ℕ := if n < 128 then [n + 128] else n % 128 :: writeLast (n / 128)
termination_by n
decreasing_by omega

/-- Read them to the end; `m` is the worth of the next byte and `a` what was read of the number. -/
def readLast (m a : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: l => if 128 ≤ b then (a + m * (b - 128)) :: readLast 1 0 l else readLast (m * 128) (a + m * b) l

theorem readLast_writeLast (n m a : ℕ) (l : List ℕ) :
    readLast m a (writeLast n ++ l) = (a + m * n) :: readLast 1 0 l := by
  induction n using writeLast.induct generalizing m a with
  | case1 n h => rw [writeLast, ite_eq_left h]; simp [readLast]
  | case2 n h ih =>
    rw [writeLast, ite_eq_right h, List.cons_append, readLast, ite_eq_right (by omega), ih]
    congr 1
    rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

theorem readLast_zeros (k m a : ℕ) : readLast m a (List.replicate k 0) = [] := by
  induction k generalizing m a with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, readLast, ite_eq_right (by decide), ih]

theorem writeLast_lt (n : ℕ) : ∀ b ∈ writeLast n, b < 256 := by
  induction n using writeLast.induct with
  | case1 n h => rw [writeLast, ite_eq_left h]; simp; omega
  | case2 n h ih => rw [writeLast, ite_eq_right h, List.forall_mem_cons]; exact ⟨by omega, ih⟩

/-- **The numbers at the end come back**, whatever zeros fill the last word. -/
theorem readLast_of (l : List ℕ) : readLast 1 0 (wordsToBytes (bytesToWords (l.flatMap writeLast))) = l := by
  obtain ⟨k, hk⟩ := wordsToBytes_bytesToWords (l := l.flatMap writeLast) fun b hb => by
    obtain ⟨n, -, hb⟩ := List.mem_flatMap.1 hb
    exact writeLast_lt n b hb
  rw [hk]
  clear hk
  induction l with
  | nil => exact readLast_zeros _ _ _
  | cons n l ih =>
    rw [List.flatMap_cons, List.append_assoc, readLast_writeLast, ih, Nat.zero_add, Nat.one_mul]

/-! ### Forms -/

/-- What the two versions of the format do differently: how many numbers a block has, how many blocks a page has,
how many words mark the lists (32 numbers of bits each), how a block and a list are packed, and the order of
the bytes in a word. -/
structure Form where
  size : ℕ
  page : ℕ
  maps : ℕ
  pack : ℕ → List ℕ → List ℕ
  unpack : ℕ → List ℕ → List ℕ
  packMore : ℕ → List ℕ → List ℕ
  unpackMore : ℕ → ℕ → List ℕ → List ℕ
  order : List ℕ → List ℕ

/-- How many bits a number may have. -/
def Form.wide (F : Form) : ℕ := 32 * F.maps

/-- What is needed of a form. -/
structure Form.Good (F : Form) : Prop where
  size_pos : 0 < F.size
  size_le : F.size ≤ 256
  page_size : F.page * F.size = 65536
  maps_pos : 0 < F.maps
  maps_le : F.maps ≤ 2
  pack_length : ∀ k l, k ≤ F.wide → l.length = F.size → (F.pack k l).length = F.size * k / 32
  pack_lt : ∀ k l, ∀ w ∈ F.pack k l, w < 2 ^ 32
  unpack_pack : ∀ k l, k ≤ F.wide → l.length = F.size → (∀ a ∈ l, a < 2 ^ k) → F.unpack k (F.pack k l) = l
  more_length : ∀ k l, k ≤ F.wide → (F.packMore k l).length = packedSize k l.length
  more_lt : ∀ k l, ∀ w ∈ F.packMore k l, w < 2 ^ 32
  unpack_more : ∀ k l, k ≤ F.wide → (∀ a ∈ l, a < 2 ^ k) → F.unpackMore k l.length (F.packMore k l) = l
  order_order : ∀ l, F.order (F.order l) = l
  order_length : ∀ l, (F.order l).length = l.length

theorem Form.Good.page_pos {F : Form} (hF : F.Good) : 0 < F.page := by
  have := hF.page_size
  rcases Nat.eq_zero_or_pos F.page with h | h
  · rw [h, Nat.zero_mul] at this; omega
  · exact h

theorem Form.Good.wide_le {F : Form} (hF : F.Good) : F.wide ≤ 64 := by
  have := hF.maps_le; rw [Form.wide]; omega

/-- Version 1: blocks of 256 numbers of 32 bits, packed one after the other, and the highest byte first. -/
def formOne : Form where
  size := 256
  page := 256
  maps := 1
  pack := packBits
  unpack k := unpackBits k 256
  packMore := packBits
  unpackMore := unpackBits
  order := List.reverse

theorem formOne_good : formOne.Good where
  size_pos := by decide
  size_le := le_rfl
  page_size := rfl
  maps_pos := by decide
  maps_le := by decide
  pack_length k l _ h := by
    change (packBits k l).length = 256 * k / 32
    rw [packBits_length, h]; change (256 * k + 31) / 32 = _; omega
  pack_lt := packBits_lt
  unpack_pack k l _ h h' := by
    have := unpackBits_packBits h'
    rwa [h] at this
  more_length k l _ := packBits_length k l
  more_lt := packBits_lt
  unpack_more _ _ _ h := unpackBits_packBits h
  order_order := List.reverse_reverse
  order_length _ := List.length_reverse

variable {F : Form}

/-! ### Blocks -/

/-- A block of numbers with the choices of the writer: the width of the lowest bits, and the places
of the numbers that need more, up to `high` bits more. -/
structure Block where
  width : ℕ
  high : ℕ
  places : List ℕ
  values : List ℕ

/-- **The choices suit the numbers.**  When one more bit is enough, it is not stored, as it can only be
one. -/
structure Block.Good (F : Form) (b : Block) : Prop where
  size : b.values.length = F.size
  width_le : b.width ≤ F.wide
  high_le : b.places ≠ [] → 1 ≤ b.high ∧ b.width + b.high ≤ F.wide
  nodup : b.places.Nodup
  few : b.places.length < F.size
  places_lt : ∀ p ∈ b.places, p < F.size
  low : ∀ i < F.size, i ∉ b.places → b.values.getD i 0 < 2 ^ b.width
  above : ∀ p ∈ b.places, b.values.getD p 0 / 2 ^ b.width < 2 ^ b.high
  one : ∀ p ∈ b.places, b.high = 1 → b.values.getD p 0 / 2 ^ b.width = 1

/-- The bits above the width, for the numbers that need them. -/
def Block.highs (b : Block) : List ℕ := b.places.map fun p => b.values.getD p 0 / 2 ^ b.width

/-- The words with the lowest bits. -/
def Block.lows (F : Form) (b : Block) : List ℕ := F.pack b.width (b.values.map (· % 2 ^ b.width))

/-- The bytes that describe the block. -/
def Block.about (b : Block) : List ℕ :=
  [b.width] ++ ([b.places.length] ++ if b.places = [] then [] else [b.width + b.high] ++ b.places)

/-- What a reader learns from them. -/
def Block.head (b : Block) : ℕ × ℕ × List ℕ := (b.width, if b.places = [] then 0 else b.high, b.places)

/-- Read the bytes that describe a block. -/
def readAbout (F : Form) : Reader (ℕ × ℕ × List ℕ) := andThen byte fun w => andThen byte fun n =>
  if w ≤ F.wide then
    if n = 0 then give (w, 0, []) else andThen byte fun m => andThen (takeN n) fun ps =>
      check (if w < m ∧ m ≤ F.wide ∧ ps.Nodup ∧ ∀ p ∈ ps, p < F.size then some (w, m - w, ps) else none)
  else fun _ => none

theorem gives_about {b : Block} (h : b.Good F) : Gives (readAbout F) b.about b.head := by
  refine (gives_byte _).andThen ((gives_byte _).andThen ?_)
  rw [ite_eq_left h.width_le, Block.head]
  by_cases h0 : b.places = []
  · rw [ite_eq_left (by rw [h0]; rfl), ite_eq_left h0, ite_eq_left h0, h0]; exact gives_give _
  · obtain ⟨h1, h2⟩ := h.high_le h0
    rw [ite_eq_right (fun e => h0 (List.length_eq_zero_iff.1 e)), ite_eq_right h0, ite_eq_right h0]
    refine (gives_byte _).andThen ((gives_takeN _).last (gives_check ?_))
    rw [ite_eq_left ⟨by omega, h2, h.nodup, h.places_lt⟩, Nat.add_sub_cancel_left]

/-- Add the higher bits at their places. -/
def patch (size w : ℕ) (l : List ℕ) (e : List (ℕ × ℕ)) : List ℕ :=
  (List.range size).map fun i => l.getD i 0 + 2 ^ w * (e.lookup i).getD 0

theorem lookup_zip_map (ps : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (ps.zip (ps.map f)).lookup i = if i ∈ ps then some (f i) else none := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons, ih]
    by_cases h : i = p
    · subst h; simp
    · rw [beq_eq_false_iff_ne.2 h]; simp [h]

theorem patch_block {b : Block} (h : b.Good F) :
    patch F.size b.width (b.values.map (· % 2 ^ b.width)) (b.places.zip b.highs) = b.values := by
  refine List.ext_getElem (by simp [patch, h.size]) fun i h1 h2 => ?_
  have h3 : i < F.size := by rw [← h.size]; exact h2
  have e : b.values.getD i 0 = b.values[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  simp only [patch, Block.highs, List.getElem_map, List.getElem_range, lookup_zip_map]
  have e' : (b.values.map (· % 2 ^ b.width)).getD i 0 = b.values[i] % 2 ^ b.width := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]; simp
  rw [e']
  by_cases hi : i ∈ b.places
  · rw [ite_eq_left hi, Option.getD_some, e, Nat.mod_add_div]
  · have := h.low i h3 hi
    rw [e] at this
    rw [ite_eq_right hi, Option.getD_none, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt this]

/-! ### Pages -/

/-- The higher bits of all blocks of a page that need `i + 1` bits more; one bit more is not stored. -/
def arrayOf (bs : List Block) (i : ℕ) : List ℕ :=
  bs.flatMap fun b => if b.places ≠ [] ∧ b.high = i + 1 ∧ i ≠ 0 then b.highs else []

/-- Decode the blocks of a page one after the other; `H` holds the higher bits that are left. -/
def decodeBlocks (F : Form) : List (ℕ × ℕ × List ℕ) → List ℕ → (ℕ → List ℕ) → Option (List ℕ)
  | [], ws, _ => if ws = [] then some [] else none
  | (w, h, ps) :: hs, ws, H => (takeN (F.size * w / 32) ws).bind fun r =>
    (if h = 0 then some ([], H) else if h = 1 then some (ps.map fun _ => 1, H) else
      (takeN ps.length (H (h - 1))).map fun q => (q.1, Function.update H (h - 1) q.2)).bind fun q =>
        (decodeBlocks F hs r.2 q.2).map (patch F.size w (F.unpack w r.1) (ps.zip q.1) ++ ·)

theorem Block.Good.lows_length (hF : F.Good) {b : Block} (h : b.Good F) :
    (b.lows F).length = F.size * b.width / 32 :=
  hF.pack_length _ _ h.width_le (by rw [List.length_map, h.size])

theorem Block.Good.unpack (hF : F.Good) {b : Block} (h : b.Good F) :
    F.unpack b.width (b.lows F) = b.values.map (· % 2 ^ b.width) :=
  hF.unpack_pack _ _ h.width_le (by rw [List.length_map, h.size]) fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem decodeBlocks_of (hF : F.Good) (bs : List Block) (hb : ∀ b ∈ bs, b.Good F) :
    decodeBlocks F (bs.map Block.head) (bs.flatMap (Block.lows F)) (arrayOf bs) = some (bs.flatMap
        Block.values) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h, h'⟩ := List.forall_mem_cons.1 hb
    have ih := ih h'
    have ht : takeN (F.size * b.width / 32) ((b.lows F) ++ bs.flatMap (Block.lows F)) = some ((b.lows F),
        bs.flatMap (Block.lows F)) := by
      rw [← h.lows_length hF]; exact takeN_append _ _
    have key : (if b.head.2.1 = 0 then some ([], arrayOf (b :: bs)) else
        if b.head.2.1 = 1 then some (b.places.map fun _ => 1, arrayOf (b :: bs)) else
          (takeN b.places.length (arrayOf (b :: bs) (b.head.2.1 - 1))).map fun q =>
            (q.1, Function.update (arrayOf (b :: bs)) (b.head.2.1 - 1) q.2)) = some (b.highs, arrayOf bs) := by
      have hc : ∀ i, arrayOf (b :: bs) i =
          (if b.places ≠ [] ∧ b.high = i + 1 ∧ i ≠ 0 then b.highs else []) ++ arrayOf bs i := fun i => by
        rw [arrayOf, List.flatMap_cons]; rfl
      by_cases h0 : b.places = []
      · rw [ite_eq_left (by simp [Block.head, h0])]
        have : arrayOf (b :: bs) = arrayOf bs := funext fun i => by rw [hc, ite_eq_right (by simp [h0])]; rfl
        rw [this, Block.highs, h0]; rfl
      · obtain ⟨h1, h2⟩ := h.high_le h0
        have e : b.head.2.1 = b.high := by simp [Block.head, h0]
        rw [e, ite_eq_right (by omega)]
        by_cases h3 : b.high = 1
        · have : arrayOf (b :: bs) = arrayOf bs := funext fun i => by
            rw [hc, ite_eq_right (by rintro ⟨-, h4, h5⟩; omega)]; rfl
          rw [ite_eq_left h3, this, Block.highs]
          exact congrArg some (Prod.ext (List.map_congr_left fun p hp => (h.one p hp h3).symm) rfl)
        · rw [ite_eq_right h3, hc, ite_eq_left ⟨h0, by omega, by omega⟩]
          have hl : b.places.length = b.highs.length := by rw [Block.highs, List.length_map]
          rw [hl, takeN_append, Option.map_some]
          refine congrArg some (Prod.ext rfl (funext fun i => ?_))
          dsimp only
          by_cases hi : i = b.high - 1
          · rw [hi, Function.update_self]
          · rw [Function.update_of_ne hi, hc, ite_eq_right (by rintro ⟨-, h4, -⟩; omega)]; rfl
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
    change ((takeN (F.size * b.width / 32) _).bind _) = _
    rw [ht, Option.bind_some]
    refine (congrArg (fun o => Option.bind o _) key).trans ?_
    rw [Option.bind_some]
    dsimp only
    rw [ih, h.unpack hF, Option.map_some, patch_block h]

/-- The lists of higher bits: how many, and their words; empty lists are left out. -/
def writeArrays (F : Form) : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | i, a :: as => (if a = [] then [] else [a.length] ++ F.packMore (i + 1) a) ++ writeArrays F (i + 1) as

/-- Read them; a bit says whether each is there. -/
def readArrays (F : Form) : ℕ → List Bool → Reader (List (List ℕ))
  | _, [] => give []
  | i, t :: ts => andThen (if t then andThen byte fun n => if n ≤ 65536 then
      andThen (takeN (packedSize (i + 1) n)) fun w => give (F.unpackMore (i + 1) n w) else fun _ => none
      else give []) fun a => andThen (readArrays F (i + 1) ts) fun as => give (a :: as)

theorem gives_arrays (hF : F.Good) (as : List (List ℕ)) (i : ℕ) (hi : i + as.length ≤ F.wide)
    (h : ∀ j a, as[j]? = some a → a.length ≤ 65536 ∧ ∀ x ∈ a, x < 2 ^ (i + j + 1)) :
    Gives (readArrays F i (as.map fun a => decide (a ≠ []))) (writeArrays F i as) as := by
  induction as generalizing i with
  | nil => exact gives_give []
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := h 0 a rfl
    rw [List.length_cons] at hi
    have ih := ih (i + 1) (by omega) fun j b hj => by
      have := h (j + 1) b hj
      rwa [show i + (j + 1) + 1 = i + 1 + j + 1 by omega] at this
    rw [writeArrays, List.map_cons, readArrays]
    refine Gives.andThen (a := a) ?_ (ih.last (gives_give _))
    by_cases h0 : a = []
    · rw [ite_eq_right (by simp [h0]), ite_eq_left h0, h0]; exact gives_give _
    · rw [ite_eq_left (by simp [h0]), ite_eq_right h0]
      refine (gives_byte _).andThen ?_
      rw [ite_eq_left h1]
      have ht := gives_takeN (F.packMore (i + 1) a)
      rw [hF.more_length _ _ (by omega)] at ht
      refine Gives.last (f := fun w => give (F.unpackMore (i + 1) a.length w)) ht ?_
      rw [hF.unpack_more _ _ (by omega) h2]; exact gives_give a

/-- The lists of a page. -/
def arraysOf (F : Form) (bs : List Block) : List (List ℕ) := (List.range F.wide).map (arrayOf bs)

/-- The words of a page: the lowest bits, the bytes that describe the blocks, and the higher bits. -/
def writePage (F : Form) (bs : List Block) : List ℕ :=
  [(bs.flatMap (Block.lows F)).length + 1] ++ (bs.flatMap (Block.lows F) ++
    ([(bs.flatMap Block.about).length] ++ (bytesToWords (bs.flatMap Block.about) ++
      (digitsOf (2 ^ 32) F.maps (ofBits ((arraysOf F bs).map fun a => decide (a ≠ []))) ++ writeArrays F 0
          (arraysOf F bs)))))

/-- Read a page of `n` blocks. -/
def readPage (F : Form) (n : ℕ) : Reader (List ℕ) := andThen byte fun o =>
  if o = 0 then fun _ => none else andThen (takeN (o - 1)) fun ws => andThen byte fun z =>
    andThen (takeN ((z + 3) / 4)) fun ms => andThen (takeN F.maps) fun t => andThen (readArrays F 0 (toBits
        F.wide (ofDigitsOf (2 ^ 32) t))) fun as =>
      check ((times (readAbout F) n ((wordsToBytes ms).take z)).bind fun r =>
        if r.2 = [] then decodeBlocks F r.1 ws fun i => as.getD i [] else none)

theorem length_flatMap_le {α : Type*} {f : α → List ℕ} {l : List α} {c : ℕ} (h : ∀ a ∈ l, (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    have := ih h2
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]; omega

theorem arrayOf_fits (hF : F.Good) {bs : List Block} (hb : ∀ b ∈ bs, b.Good F) (hn : bs.length ≤ F.page) (i : ℕ) :
    (arrayOf bs i).length ≤ 65536 ∧ ∀ x ∈ arrayOf bs i, x < 2 ^ (i + 1) := by
  constructor
  · refine (length_flatMap_le (c := F.size) fun b h => ?_).trans
      ((Nat.mul_le_mul_right _ hn).trans hF.page_size.le)
    have := (hb b h).few
    split
    · rw [Block.highs, List.length_map]; omega
    · simp
  · intro x hx
    obtain ⟨b, h, hx⟩ := List.mem_flatMap.1 hx
    split at hx
    · rename_i hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact hc.2.1 ▸ (hb b h).above p hp
    · simp at hx

theorem about_lt (hF : F.Good) {b : Block} (h : b.Good F) : ∀ x ∈ b.about, x < 256 := by
  have h1 := h.width_le
  have h2 := h.few
  have h3 := hF.wide_le
  have h4 := hF.size_le
  rw [Block.about]
  intro x hx
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · omega
  · omega
  · split at hx
    · simp at hx
    · rename_i h0
      have := h.high_le h0
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact (h.places_lt x hx).trans_le h4

theorem gives_page (hF : F.Good) {bs : List Block} (hb : ∀ b ∈ bs, b.Good F) (hn : bs.length ≤ F.page) :
    Gives (readPage F bs.length) (writePage F bs) (bs.flatMap Block.values) := by
  have hm : ∀ x ∈ bs.flatMap Block.about, x < 256 := fun x hx => by
    obtain ⟨b, h, hx⟩ := List.mem_flatMap.1 hx
    exact about_lt hF (hb b h) x hx
  refine (gives_byte _).andThen ?_
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  refine (gives_takeN _).andThen ((gives_byte _).andThen ?_)
  rw [← bytesToWords_length]
  have hl : ((arraysOf F bs).map fun a => decide (a ≠ [])).length = F.wide := by simp [arraysOf]
  have hbits : toBits F.wide (ofBits ((arraysOf F bs).map fun a => decide (a ≠ []))) =
      (arraysOf F bs).map fun a => decide (a ≠ []) := by
    have := toBits_eq ((arraysOf F bs).map fun a => decide (a ≠ [])) 0
    rwa [hl, List.replicate_zero, List.append_nil] at this
  have hd := ofDigitsOf_digitsOf (B := 2 ^ 32) (n := F.maps) (N := ofBits ((arraysOf F bs).map fun a =>
      decide (a ≠ [])))
    (by have := ofBits_lt ((arraysOf F bs).map fun a => decide (a ≠ [])); rwa [hl, Form.wide, pow_mul] at this)
  have ht := gives_takeN (digitsOf (2 ^ 32) F.maps (ofBits ((arraysOf F bs).map fun a => decide (a ≠ []))))
  rw [digitsOf_length] at ht
  refine (gives_takeN _).andThen (ht.andThen ?_)
  rw [hd, hbits]
  refine (gives_arrays hF _ 0 (by simp [arraysOf]) fun j a hj => ?_).last (gives_check ?_)
  · rw [arraysOf, List.getElem?_map] at hj
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    rw [List.getElem_range, Nat.zero_add]
    exact arrayOf_fits hF hb hn j
  · obtain ⟨k, hk⟩ := wordsToBytes_bytesToWords hm
    have ht : times (readAbout F) bs.length (bs.flatMap Block.about) = some (bs.map Block.head, []) := by
      clear hl hbits hd ht hk hm hn
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        obtain ⟨h, h'⟩ := List.forall_mem_cons.1 hb
        rw [List.length_cons, times, List.flatMap_cons, andThen, gives_about h, Option.bind_some, andThen, ih h']
        rfl
    rw [hk, List.take_left' rfl, ht, Option.bind_some, ite_eq_left rfl]
    have hA : (fun i => (arraysOf F bs).getD i []) = arrayOf bs := by
      funext i
      rw [List.getD_eq_getElem?_getD, arraysOf, List.getElem?_map]
      by_cases hi : i < F.wide
      · rw [List.getElem?_range hi]; rfl
      · rw [List.getElem?_eq_none (by simpa using hi)]
        symm
        refine List.flatMap_eq_nil_iff.2 fun b h => ite_eq_right ?_
        rintro ⟨h0, h1, -⟩
        have := (hb b h).high_le h0
        omega
    rw [hA]
    exact decodeBlocks_of hF bs hb

/-- The pages, all full but for the last. -/
def writePages (F : Form) (bs : List Block) : List ℕ :=
  if _h : bs = [] ∨ F.page = 0 then [] else writePage F (bs.take F.page) ++ writePages F (bs.drop F.page)
termination_by bs.length
decreasing_by obtain ⟨h1, h2⟩ := not_or.1 _h; have := List.length_pos_iff.2 h1; simp; omega

/-- Read pages with `n` blocks in all. -/
def readPages (F : Form) : ℕ → ℕ → Reader (List ℕ)
  | 0, n => if n = 0 then give [] else fun _ => none
  | fuel + 1, n => if n = 0 then give [] else andThen (readPage F (min F.page n)) fun a =>
    andThen (readPages F fuel (n - F.page)) fun l => give (a ++ l)

theorem gives_pages (hF : F.Good) (fuel : ℕ) (bs : List Block) (hb : ∀ b ∈ bs, b.Good F) (hf : bs.length ≤ fuel) :
    Gives (readPages F fuel bs.length) (writePages F bs) (bs.flatMap Block.values) := by
  induction fuel generalizing bs with
  | zero =>
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    rw [writePages, dite_eq_left (Or.inl rfl)]; exact gives_give []
  | succ fuel ih =>
    rw [writePages]
    by_cases h0 : bs = []
    · subst h0; rw [dite_eq_left (Or.inl rfl)]; exact gives_give []
    · have hp := List.length_pos_iff.2 h0
      have hq := hF.page_pos
      rw [dite_eq_right (by simp only [h0, false_or]; omega), readPages, ite_eq_right (by omega), ←
          List.length_take, ← List.length_drop]
      have h1 := gives_page hF (bs := bs.take F.page) (fun b h => hb b (List.mem_of_mem_take h)) (by simp)
      have h2 := ih (bs.drop F.page) (fun b h => hb b (List.mem_of_mem_drop h)) (by simp; omega)
      have e : bs.flatMap Block.values =
          (bs.take F.page).flatMap Block.values ++ (bs.drop F.page).flatMap Block.values := by
        rw [← List.flatMap_append, List.take_append_drop]
      rw [e]
      refine h1.andThen ?_
      exact h2.last (gives_give _)

/-! ### The whole payload -/

/-- The bytes of a word. -/
def Form.wordBytes (F : Form) (w : ℕ) : List ℕ := F.order (digitsOf 256 4 w)

/-- Read such a word. -/
def Form.readWord (F : Form) : Reader ℕ := andThen (takeN 4) fun l => give (ofDigitsOf 256 (F.order l))

theorem gives_wordOf (hF : F.Good) {w : ℕ} (h : w < 2 ^ 32) : Gives F.readWord (F.wordBytes w) w := by
  have ht := gives_takeN (F.wordBytes w)
  rw [Form.wordBytes, hF.order_length, digitsOf_length] at ht
  refine Gives.last (f := fun l => give (ofDigitsOf 256 (F.order l))) ht ?_
  rw [hF.order_order, ofDigitsOf_digitsOf (by simpa using h)]
  exact gives_give w

/-- The words: how many numbers are in blocks, the pages, and the numbers at the end. -/
def writePacked (F : Form) (bs : List Block) (last : List ℕ) : List ℕ :=
  F.size * bs.length :: (writePages F bs ++ bytesToWords (last.flatMap writeLast))

/-- **The bytes hold these numbers** in blocks, with some choice for each block. -/
def IsPacked (F : Form) (l w : List ℕ) : Prop :=
  (l = [] ∧ w = []) ∨ ∃ (bs : List Block) (last : List ℕ), l ≠ [] ∧ (∀ b ∈ bs, b.Good F) ∧ last.length < F.size ∧
    F.size * bs.length < 2 ^ 32 ∧ l = bs.flatMap Block.values ++ last ∧ w = (writePacked F bs last).flatMap
        F.wordBytes

/-- Read them. -/
def readPacked (F : Form) (w : List ℕ) : Option (List ℕ) :=
  if w = [] then some [] else (untilEnd F.readWord w.length w).bind fun ws => match ws with
    | [] => none
    | n :: ws => if n % F.size = 0 then (readPages F (n / F.size) (n / F.size) ws).bind fun r =>
        let last := readLast 1 0 (wordsToBytes r.2)
        if r.1 ++ last ≠ [] ∧ last.length < F.size then some (r.1 ++ last) else none
      else none

theorem bytesToWords_lt {l : List ℕ} (h : ∀ b ∈ l, b < 256) : ∀ w ∈ bytesToWords l, w < 2 ^ 32 := by
  induction l using bytesToWords.induct with
  | case1 => rw [bytesToWords]; simp
  | case2 l h0 ih =>
    rw [bytesToWords, dite_eq_right h0, List.forall_mem_cons]
    refine ⟨?_, ih fun b hb => h b (List.mem_of_mem_drop hb)⟩
    refine (ofDigitsOf_lt fun b hb => h b (List.mem_of_mem_take hb)).trans_le ?_
    exact (Nat.pow_le_pow_right (by decide) (by simp : (l.take 4).length ≤ 4)).trans (by norm_num)

theorem writeArrays_lt (hF : F.Good) (as : List (List ℕ)) (i : ℕ) (h : ∀ a ∈ as, a.length ≤ 65536) :
    ∀ w ∈ writeArrays F i as, w < 2 ^ 32 := by
  induction as generalizing i with
  | nil => simp [writeArrays]
  | cons a as ih =>
    intro w hw
    obtain ⟨h4, h5⟩ := List.forall_mem_cons.1 h
    rw [writeArrays] at hw
    rcases List.mem_append.1 hw with hw | hw
    · split at hw
      · simp at hw
      · rcases List.mem_append.1 hw with hw | hw
        · rw [List.mem_singleton.1 hw]; omega
        · exact hF.more_lt _ _ w hw
    · exact ih _ h5 w hw

theorem lengths_lt (hF : F.Good) {bs : List Block} (hb : ∀ b ∈ bs, b.Good F) (hn : bs.length ≤ F.page) :
    (bs.flatMap (Block.lows F)).length ≤ 65536 * 64 ∧ (bs.flatMap Block.about).length ≤ 65536 * 259 := by
  have h1 := hF.size_le
  have h2 := hF.wide_le
  have h3 : F.page ≤ 65536 := hF.page_size ▸ Nat.le_mul_of_pos_right _ hF.size_pos
  constructor
  · refine (length_flatMap_le (c := F.size * 64) fun b h => ?_).trans ?_
    · rw [(hb b h).lows_length hF]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ((hb b h).width_le.trans h2))
    · rw [← Nat.mul_assoc, ← hF.page_size]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  · refine (length_flatMap_le (c := 259) fun b h => ?_).trans (Nat.mul_le_mul_right _ (hn.trans h3))
    have := (hb b h).few
    rw [Block.about]
    split <;> simp
    omega

theorem lows_lt (hF : F.Good) (bs : List Block) : ∀ w ∈ bs.flatMap (Block.lows F), w < 2 ^ 32 := fun w hw => by
  obtain ⟨b, -, hw⟩ := List.mem_flatMap.1 hw
  exact hF.pack_lt _ _ w hw

theorem abouts_lt (hF : F.Good) {bs : List Block} (hb : ∀ b ∈ bs, b.Good F) : ∀ x ∈ bs.flatMap Block.about,
    x < 256 :=
  fun x hx => by
    obtain ⟨b, h, hx⟩ := List.mem_flatMap.1 hx
    exact about_lt hF (hb b h) x hx

theorem writePage_lt (hF : F.Good) {bs : List Block} (hb : ∀ b ∈ bs, b.Good F) (hn : bs.length ≤ F.page) :
    ∀ w ∈ writePage F bs, w < 2 ^ 32 := by
  obtain ⟨h1, h2⟩ := lengths_lt hF hb hn
  have one : ∀ {n : ℕ}, n < 2 ^ 32 → ∀ w ∈ [n], w < 2 ^ 32 := fun h w hw => List.mem_singleton.1 hw ▸ h
  have h3 : ∀ a ∈ arraysOf F bs, a.length ≤ 65536 := fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact (arrayOf_fits hF hb hn i).1
  rw [writePage]
  exact List.forall_mem_append.2 ⟨one (by omega), List.forall_mem_append.2 ⟨lows_lt hF bs,
    List.forall_mem_append.2 ⟨one (by omega), List.forall_mem_append.2 ⟨bytesToWords_lt (abouts_lt hF hb),
      List.forall_mem_append.2 ⟨digitsOf_lt (by decide) _ _, writeArrays_lt hF _ _ h3⟩⟩⟩⟩⟩

theorem writePages_lt (hF : F.Good) (bs : List Block) (hb : ∀ b ∈ bs, b.Good F) :
    ∀ w ∈ writePages F bs, w < 2 ^ 32 := by
  induction bs using writePages.induct F with
  | case1 bs h0 => rw [writePages, dite_eq_left h0]; simp
  | case2 bs h0 ih =>
    rw [writePages, dite_eq_right h0]
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact writePage_lt hF (fun b h => hb b (List.mem_of_mem_take h)) (by simp) w hw
    · exact ih (fun b h => hb b (List.mem_of_mem_drop h)) w hw

/-- **The numbers are read back, whatever width and exceptions were chosen for each block.** -/
theorem readPacked_of (hF : F.Good) {l w : List ℕ} (h : IsPacked F l w) : readPacked F w = some l := by
  rcases h with ⟨rfl, rfl⟩ | ⟨bs, last, h0, hb, hl, hn, rfl, rfl⟩
  · rfl
  · have hw : ∀ x ∈ writePacked F bs last, x < 2 ^ 32 := by
      rw [writePacked, List.forall_mem_cons]
      refine ⟨hn, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact writePages_lt hF bs hb x hx
      · refine bytesToWords_lt (fun b hb => ?_) x hx
        obtain ⟨n, -, hb⟩ := List.mem_flatMap.1 hb
        exact writeLast_lt n b hb
    have he : ∀ x, F.wordBytes x ≠ [] := fun x e => by
      have := congrArg List.length e
      rw [Form.wordBytes, hF.order_length, digitsOf_length] at this; simp at this
    rw [readPacked, ite_eq_right (by rw [writePacked, List.flatMap_cons]; simp [he]),
      untilEnd_flatMap _ (fun x hx => gives_wordOf hF (hw x hx)) (fun x _ => he x) _ le_rfl, Option.bind_some,
      writePacked]
    dsimp only
    rw [ite_eq_left (Nat.mul_mod_right _ _), Nat.mul_div_cancel_left _ hF.size_pos, gives_pages hF _ bs hb le_rfl,
      Option.bind_some]
    dsimp only
    rw [readLast_of, ite_eq_left ⟨h0, hl⟩]

/-- **Every list of numbers of that many bits can be stored** in this way. -/
theorem isPacked_exists (hF : F.Good) (l : List ℕ) (h : ∀ a ∈ l, a < 2 ^ F.wide) (hl : l.length < 2 ^ 32) :
    ∃ w, IsPacked F l w := by
  by_cases h0 : l = []
  · exact ⟨[], Or.inl ⟨h0, rfl⟩⟩
  have hp := hF.size_pos
  have key : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → (∀ a ∈ l, a < 2 ^ F.wide) →
      ∃ (bs : List Block) (last : List ℕ), (∀ b ∈ bs, b.Good F) ∧ last.length < F.size ∧
        l = bs.flatMap Block.values ++ last := by
    intro n
    induction n with
    | zero => intro l hn _; exact ⟨[], l, by simp, by omega, rfl⟩
    | succ n ih =>
      intro l hn h
      by_cases h1 : l.length < F.size
      · exact ⟨[], l, by simp, h1, rfl⟩
      · obtain ⟨bs, last, h2, h3, h4⟩ := ih (l.drop F.size) (by simp; omega) fun a ha => h a
          (List.mem_of_mem_drop ha)
        refine ⟨⟨F.wide, 0, [], l.take F.size⟩ :: bs, last, List.forall_mem_cons.2 ⟨?_, h2⟩, h3, ?_⟩
        · have hs : (l.take F.size).length = F.size := by simp; omega
          exact ⟨hs, le_rfl, fun h => absurd rfl h, List.nodup_nil, hF.size_pos, by simp, fun i hi _ => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hs]; exact hi)]
            exact h _ (List.mem_of_mem_take (List.getElem_mem _)), by simp, by simp⟩
        · rw [List.flatMap_cons, List.append_assoc, ← h4, List.take_append_drop]
  obtain ⟨bs, last, h1, h2, h3⟩ := key _ l le_rfl h
  refine ⟨_, Or.inr ⟨bs, last, h0, h1, h2, ?_, h3, rfl⟩⟩
  have : (bs.flatMap Block.values).length = F.size * bs.length := by
    clear h3
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      obtain ⟨h4, h5⟩ := List.forall_mem_cons.1 h1
      rw [List.flatMap_cons, List.length_append, ih h5, h4.size, List.length_cons]; ring
  have := congrArg List.length h3
  rw [List.length_append] at this
  omega

end Geodesy.MapLibre
