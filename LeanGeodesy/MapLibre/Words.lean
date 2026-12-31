import LeanGeodesy.Elevation.Residual
import Mathlib.Data.BitVec
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# The whole numbers of a MapLibre tile

A MapLibre tile (MLT) stores columns of whole numbers.  A column is turned into words of a fixed
width, by differences, by runs, or by both, and the words into bytes.

* `unzigzag_zigzag`, `zigzag_unzigzag`: **the bit formulas for the sign are inverse to each other**, for
  words of any width.
* `undelta_delta`, `delta_undelta`: **differences are undone also when they wrap around.**
* `readRuns_writeRuns`: runs are read back; `readRuns_sum`: a list that is read has the length that was
  announced.
* `read_write`: **the four ways to store a column of numbers give it back**, signed or not.
* `varint_unique`: **a number has one form in bytes**, when a last byte `0` is not allowed;
  `varint_length_le`: how long it is.

These are the rules of version 1 of the format.
-/

namespace Geodesy.MapLibre

open Elevation (writeVarint readVarint)

/-! ### The sign -/

variable {w : ℕ}

/-- The sign goes to the lowest bit: `(n << 1) ^ (n >> (w - 1))`. -/
def zigzag (n : BitVec w) : BitVec w := (n <<< 1) ^^^ n.sshiftRight (w - 1)

/-- And back: `(u >> 1) ^ -(u & 1)`. -/
def unzigzag (u : BitVec w) : BitVec w := (u >>> 1) ^^^ -(u &&& 1#w)

theorem neg_low (u : BitVec w) : -(u &&& 1#w) = if u.getLsbD 0 then BitVec.allOnes w else 0#w := by
  have h : u &&& 1#w = if u.getLsbD 0 then 1#w else 0#w := by
    ext i hi
    rw [BitVec.getElem_and, BitVec.getElem_one]
    by_cases h0 : i = 0
    · subst h0
      cases h : u.getLsbD 0 <;> simp_all
    · cases h : u.getLsbD 0 <;> simp [h0, BitVec.getElem_one]
  rw [h]
  split_ifs
  · exact BitVec.neg_one_eq_allOnes
  · simp

theorem getLsbD_unzigzag (u : BitVec w) {i : ℕ} (hi : i < w) :
    (unzigzag u).getLsbD i = (u.getLsbD (i + 1) ^^ u.getLsbD 0) := by
  rw [unzigzag, neg_low, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 i]
  cases u.getLsbD 0 <;> simp [hi]

theorem getLsbD_zigzag (n : BitVec w) {i : ℕ} (hi : i < w) :
    (zigzag n).getLsbD i = ((decide (0 < i) && n.getLsbD (i - 1)) ^^ n.getLsbD (w - 1)) := by
  have h1 : w - 1 + i < w ↔ i = 0 := by omega
  rw [zigzag, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
  by_cases h0 : i = 0
  · subst h0; simp [hi, Nat.not_le.2 hi, show w - 1 < w by omega]
  · simp [hi, Nat.not_le.2 hi, h1, h0, BitVec.msb_eq_getLsbD_last, Nat.pos_of_ne_zero h0,
      show ¬ i < 1 by omega]

theorem unzigzag_zigzag (n : BitVec w) : unzigzag (zigzag n) = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_unzigzag _ hi, getLsbD_zigzag n (show 0 < w by omega)]
  by_cases h : i + 1 < w
  · rw [getLsbD_zigzag n h]; simp
  · have : i = w - 1 := by omega
    subst this
    rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp

theorem zigzag_unzigzag (u : BitVec w) : zigzag (unzigzag u) = u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_zigzag _ hi, getLsbD_unzigzag _ (show w - 1 < w by omega),
    BitVec.getLsbD_of_ge u (w - 1 + 1) (by omega)]
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [getLsbD_unzigzag _ (show i - 1 < w by omega), Nat.sub_add_cancel (by omega)]
    simp [Nat.pos_of_ne_zero h0]

/-! ### Differences -/

section Delta

variable {G : Type*} [AddCommGroup G]

/-- Differences from the value before. -/
def delta : G → List G → List G
  | _, [] => []
  | p, a :: l => (a - p) :: delta a l

/-- Add them up. -/
def undelta : G → List G → List G
  | _, [] => []
  | p, d :: l => (p + d) :: undelta (p + d) l

/-- **Differences are undone**, in any group: whole numbers, words that wrap around, or pairs of
coordinates. -/
theorem undelta_delta (p : G) (l : List G) : undelta p (delta p l) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => rw [delta, undelta, add_sub_cancel, ih]

theorem delta_undelta (p : G) (l : List G) : delta p (undelta p l) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => rw [undelta, delta, add_sub_cancel_left, ih]

theorem delta_length (p : G) (l : List G) : (delta p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => rw [delta, List.length_cons, ih, List.length_cons]

end Delta

/-- **The difference between the largest and the smallest number does not fit in a word, and is undone
all the same.** -/
theorem delta_wraps : delta (0#32) [0x7fffffff#32, 0x80000000#32] = [0x7fffffff#32, 1#32] ∧
    undelta (0#32) [0x7fffffff#32, 1#32] = [0x7fffffff#32, 0x80000000#32] := by decide

/-! ### Runs -/

section Runs

variable {α : Type*}

/-- Repeat each value as often as its run is long. -/
def expand : List ℕ → List α → List α
  | n :: ns, a :: as => List.replicate n a ++ expand ns as
  | _, _ => []

variable [DecidableEq α]

/-- Runs of equal values, with their lengths. -/
def runs : List α → List (ℕ × α)
  | [] => []
  | a :: l => match runs l with
    | [] => [(1, a)]
    | (n, b) :: rs => if a = b then (n + 1, b) :: rs else (1, a) :: (n, b) :: rs

theorem expand_runs (l : List α) : expand ((runs l).map Prod.fst) ((runs l).map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [runs]
    split
    · next h => rw [h] at ih; simp only [List.map_nil, expand] at ih; simp [expand, ← ih]
    · next n b rs h =>
      rw [h] at ih
      split_ifs with hab
      · subst hab
        rw [← ih]
        simp [expand, List.replicate_succ]
      · rw [← ih]; simp [expand]

omit [DecidableEq α] in
theorem expand_length (ns : List ℕ) (as : List α) (h : ns.length = as.length) :
    (expand ns as).length = ns.sum := by
  induction ns generalizing as with
  | nil => rfl
  | cons n ns ih =>
    cases as with
    | nil => simp at h
    | cons a as => simp [expand, ih as (by simpa using h)]

/-- The run lengths add up to the number of values. -/
theorem runs_sum (l : List α) : ((runs l).map Prod.fst).sum = l.length := by
  rw [← expand_length _ ((runs l).map Prod.snd) (by simp), expand_runs]

end Runs

/-- All run lengths, then all values, as in version 1. -/
def writeRuns (l : List (BitVec w)) : List (BitVec w) :=
  (runs l).map (fun r => BitVec.ofNat w r.1) ++ (runs l).map Prod.snd

/-- Read `k` runs that hold `n` values together. -/
def readRuns (k n : ℕ) (ws : List (BitVec w)) : Option (List (BitVec w)) :=
  if ws.length = 2 * k ∧ ((ws.take k).map BitVec.toNat).sum = n then
    some (expand ((ws.take k).map BitVec.toNat) (ws.drop k)) else none

/-- **Runs are read back**, when the number of values fits in a word. -/
theorem readRuns_writeRuns (l : List (BitVec w)) (h : l.length < 2 ^ w) :
    readRuns (runs l).length l.length (writeRuns l) = some l := by
  have h1 : ((runs l).map fun r => BitVec.ofNat w r.1).map BitVec.toNat = (runs l).map Prod.fst := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have := List.single_le_sum (l := (runs l).map Prod.fst) (by simp) r.1 (List.mem_map_of_mem hr)
    rw [runs_sum] at this
    simp [Nat.mod_eq_of_lt (this.trans_lt h)]
  rw [readRuns, writeRuns, List.take_left' (by simp), List.drop_left' (by simp), h1, runs_sum, expand_runs,
    ite_eq_left ⟨by simp; ring, rfl⟩]

/-- **What is read has the length that was announced.** -/
theorem readRuns_sum {k n : ℕ} {ws l : List (BitVec w)} (h : readRuns k n ws = some l) : l.length = n := by
  rw [readRuns] at h
  split_ifs at h with hc
  rw [← Option.some.inj h, expand_length _ _ (by simp; omega), hc.2]

/-! ### The four ways -/

/-- How the values of a column become words. -/
inductive Way
  | plain
  | delta
  | rle
  | deltaRle

/-- Words before runs are formed: differences always carry a sign, values only in a signed column. -/
def toWords (signed diff : Bool) (l : List (BitVec w)) : List (BitVec w) :=
  if diff then (delta 0 l).map zigzag else if signed then l.map zigzag else l

/-- Back again. -/
def ofWords (signed diff : Bool) (l : List (BitVec w)) : List (BitVec w) :=
  if diff then undelta 0 (l.map unzigzag) else if signed then l.map unzigzag else l

theorem ofWords_toWords (signed diff : Bool) (l : List (BitVec w)) :
    ofWords signed diff (toWords signed diff l) = l := by
  have h : ∀ l : List (BitVec w), (l.map zigzag).map unzigzag = l := fun l => by
    simp [Function.comp_def, unzigzag_zigzag]
  cases diff <;> cases signed <;> simp only [ofWords, toWords, Bool.false_eq_true, ↓reduceIte, h, undelta_delta]

/-- Are differences taken? -/
def Way.diff : Way → Bool
  | .plain | .rle => false
  | .delta | .deltaRle => true

/-- Are runs formed? -/
def Way.runs : Way → Bool
  | .plain | .delta => false
  | .rle | .deltaRle => true

/-- A stream: the number of runs, the number of values, and the words. -/
def write (way : Way) (signed : Bool) (l : List (BitVec w)) : ℕ × ℕ × List (BitVec w) :=
  let ws := toWords signed way.diff l
  if way.runs then ((MapLibre.runs ws).length, ws.length, writeRuns ws) else (0, ws.length, ws)

/-- Read a stream. -/
def read (way : Way) (signed : Bool) (s : ℕ × ℕ × List (BitVec w)) : Option (List (BitVec w)) :=
  (if way.runs then readRuns s.1 s.2.1 s.2.2 else if s.2.2.length = s.2.1 then some s.2.2 else none).map
    (ofWords signed way.diff)

/-- **Each of the four ways gives the column back**, signed or not, also when differences wrap. -/
theorem read_write (way : Way) (signed : Bool) (l : List (BitVec w)) (h : l.length < 2 ^ w) :
    read way signed (write way signed l) = some l := by
  have hl : (toWords signed way.diff l).length = l.length := by
    unfold toWords; split_ifs <;> simp [delta_length]
  cases hr : way.runs
  · simp [read, write, hr, ofWords_toWords]
  · simp [read, write, hr, readRuns_writeRuns _ (hl ▸ h), ofWords_toWords]

/-! ### Pairs of coordinates -/

/-- Coordinates one after the other. -/
def interleave {α : Type*} : List (α × α) → List α
  | [] => []
  | p :: l => p.1 :: p.2 :: interleave l

/-- Take them in pairs. -/
def pairs {α : Type*} : List α → Option (List (α × α))
  | [] => some []
  | [_] => none
  | a :: b :: l => (pairs l).map ((a, b) :: ·)

theorem pairs_interleave {α : Type*} (l : List (α × α)) : pairs (interleave l) = some l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [interleave, pairs, ih]

/-- The vertices as steps from one to the next, each coordinate for itself. -/
def writeVertices (l : List (BitVec w × BitVec w)) : List (BitVec w) := (interleave (delta 0 l)).map zigzag

/-- Read vertices. -/
def readVertices (ws : List (BitVec w)) : Option (List (BitVec w × BitVec w)) :=
  (pairs (ws.map unzigzag)).map (undelta 0)

/-- **Vertices are read back.** -/
theorem readVertices_writeVertices (l : List (BitVec w × BitVec w)) :
    readVertices (writeVertices l) = some l := by
  simp [readVertices, writeVertices, Function.comp_def, unzigzag_zigzag, pairs_interleave, undelta_delta]

/-- The example of the specification. -/
theorem vertices_example :
    writeVertices [(100#32, 200#32), (105#32, 210#32), (102#32, 215#32)] = [200, 400, 10, 20, 5, 10] := by
  decide

/-! ### Bytes -/

/-- A form of a number in bytes that a reader accepts: all but the last are raised by 128, and the last
is `0` only when it is alone. -/
def Strict : List ℕ → Prop
  | [] => False
  | [b] => b < 128
  | b :: c :: l => 128 ≤ b ∧ b < 256 ∧ (c :: l) ≠ [0] ∧ Strict (c :: l)

/-- The number that the bytes mean. -/
def meaning : List ℕ → ℕ
  | [] => 0
  | b :: l => b % 128 + 128 * meaning l

theorem meaning_pos {l : List ℕ} (h : Strict l) (h0 : l ≠ [0]) : 0 < meaning l := by
  induction l with
  | nil => exact h.elim
  | cons b l ih =>
    cases l with
    | nil =>
      have h : b < 128 := h
      have : b ≠ 0 := fun e => h0 (by rw [e])
      simp only [meaning]; omega
    | cons c l =>
      have := ih h.2.2.2 h.2.2.1
      rw [meaning]; omega

/-- **A number has one form in bytes**: whatever a strict reader accepts is what the writer writes. -/
theorem varint_unique {l : List ℕ} (h : Strict l) : l = writeVarint (meaning l) := by
  induction l with
  | nil => exact h.elim
  | cons b l ih =>
    cases l with
    | nil =>
      have h : b < 128 := h
      rw [writeVarint, meaning, meaning, ite_eq_left (by omega)]
      congr 1; omega
    | cons c l =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hp := meaning_pos h4 h3
      rw [writeVarint, meaning, ite_eq_right (by omega), show (b % 128 + 128 * meaning (c :: l)) / 128 =
        meaning (c :: l) by omega, ← ih h4]
      congr 1; omega

/-- What the writer writes is accepted and means the number. -/
theorem strict_writeVarint (n : ℕ) : Strict (writeVarint n) ∧ meaning (writeVarint n) = n ∧
    (0 < n → writeVarint n ≠ [0]) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [writeVarint]
    split_ifs with h
    · refine ⟨h, by simp only [meaning]; omega, fun h0 e => ?_⟩
      have := (List.cons.inj e).1; omega
    · obtain ⟨h1, h2, h3⟩ := ih (n / 128) (by omega)
      have h3 := h3 (by omega)
      cases hc : writeVarint (n / 128) with
      | nil => rw [hc] at h1; exact h1.elim
      | cons c l =>
        rw [hc] at h1 h2 h3
        refine ⟨⟨by omega, by omega, h3, h1⟩, by rw [meaning, h2]; omega, fun _ => by simp⟩

/-- **How long it is**: `5` bytes for 32 bits, `10` for 64. -/
theorem varint_length_le {n k : ℕ} (h : n < 128 ^ (k + 1)) : (writeVarint n).length ≤ k + 1 := by
  induction k generalizing n with
  | zero => rw [writeVarint, ite_eq_left (by simpa using h)]; simp
  | succ k ih =>
    rw [writeVarint]
    split_ifs
    · simp
    · have := ih (n := n / 128) (Nat.div_lt_of_lt_mul (by rw [pow_succ] at h; linarith))
      simp only [List.length_cons]; omega

/-- Read a number, and refuse a form that is longer than needed. -/
def readNum (l : List ℕ) : Option (ℕ × List ℕ) :=
  (readVarint l).bind fun r => if writeVarint r.1 ++ r.2 = l then some r else none

theorem readNum_writeVarint (n : ℕ) (l : List ℕ) : readNum (writeVarint n ++ l) = some (n, l) := by
  rw [readNum, Elevation.readVarint_writeVarint, Option.bind_some, ite_eq_left rfl]

theorem varint_32 {n : ℕ} (h : n < 2 ^ 32) : (writeVarint n).length ≤ 5 :=
  varint_length_le (k := 4) (h.trans (by norm_num))

theorem varint_64 {n : ℕ} (h : n < 2 ^ 64) : (writeVarint n).length ≤ 10 :=
  varint_length_le (k := 9) (h.trans (by norm_num))

end Geodesy.MapLibre
