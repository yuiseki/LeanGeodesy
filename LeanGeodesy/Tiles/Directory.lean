import LeanGeodesy.Tiles.GlobalId
import LeanGeodesy.Elevation.Residual
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# The directory of a tile archive

A PMTiles archive finds a tile through a list of entries: a first tile number, a run of tiles that
share the data, and where the data are.  The list is written as four columns of variable-length
numbers, with the tile numbers as differences and an offset left out when the data follow those of
the entry before.  A reader looks for the last entry that does not begin after the tile, and asks
whether its run reaches the tile.

* `decodeDir_encodeDir`: **the four columns give the entries back**, when the tile numbers never go down.
* `find_iff`: **the reader finds what the entries say, when no run reaches into the next entry**
  (`Apart`).
* `overlap_lost`: **without that a tile may be lost**: for the entries `5, 6, 7` and `6` the reader
  finds nothing at `7`.  The text of PMTiles 3 does not ask for `Apart`.
* `search_spec`: halving finds the last place where an increasing function is not above `t`.
  `Tiles.Lookup` applies it to the list of `find`.
* `find_two_levels`: **a directory cut into leaves finds the same** as the whole one.  Leaves are lists
  here; the entries with run `0` that point to them are in `Tiles.Lookup`.
* `count_le_53_iff`, `count_le_64_iff`: how deep the numbers fit.
-/

namespace Geodesy.Tiles

open Elevation (readVarint writeVarint readVarint_writeVarint)

/-- An entry of a directory. -/
structure Entry where
  id : ℕ
  offset : ℕ
  length : ℕ
  run : ℕ
deriving DecidableEq

/-! ### Writing and reading -/

/-- The tile numbers as differences from the one before. -/
def writeIds : ℕ → List Entry → List ℕ
  | _, [] => []
  | last, e :: es => (e.id - last) :: writeIds e.id es

/-- The offsets: `0` when the data follow those of the entry before. -/
def writeOffsets : Option ℕ → List Entry → List ℕ
  | _, [] => []
  | next, e :: es =>
    (if next = some e.offset then 0 else e.offset + 1) :: writeOffsets (some (e.offset + e.length)) es

/-- Tile numbers from differences. -/
def readIds : ℕ → List ℕ → List ℕ
  | _, [] => []
  | last, d :: ds => (last + d) :: readIds (last + d) ds

/-- Offsets, given the lengths. -/
def readOffsets : Option ℕ → List ℕ → List ℕ → List ℕ
  | next, v :: vs, l :: ls =>
    let o := if v = 0 then next.getD 0 else v - 1
    o :: readOffsets (some (o + l)) vs ls
  | _, _, _ => []

theorem readIds_writeIds (es : List Entry) (last : ℕ) (h : (last :: es.map Entry.id).IsChain (· ≤ ·)) :
    readIds last (writeIds last es) = es.map Entry.id := by
  induction es generalizing last with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.isChain_cons_cons] at h
    rw [writeIds, readIds, Nat.add_sub_cancel' h.1, ih _ h.2, List.map_cons]

theorem readOffsets_writeOffsets (es : List Entry) (next : Option ℕ) :
    readOffsets next (writeOffsets next es) (es.map Entry.length) = es.map Entry.offset := by
  induction es generalizing next with
  | nil => simp [writeOffsets, readOffsets]
  | cons e es ih =>
    by_cases h : next = some e.offset
    · simp [writeOffsets, readOffsets, h, ih]
    · simp [writeOffsets, readOffsets, h, ih]

/-- Put the columns together again. -/
def zipEntries : List ℕ → List ℕ → List ℕ → List ℕ → List Entry
  | i :: is, r :: rs, l :: ls, o :: os => ⟨i, o, l, r⟩ :: zipEntries is rs ls os
  | _, _, _, _ => []

theorem zipEntries_map (es : List Entry) :
    zipEntries (es.map Entry.id) (es.map Entry.run) (es.map Entry.length) (es.map Entry.offset) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [zipEntries, ih]

/-- Read `n` numbers. -/
def readMany : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, bs => some ([], bs)
  | n + 1, bs => (readVarint bs).bind fun r => (readMany n r.2).map fun s => (r.1 :: s.1, s.2)

theorem readMany_write (vs rest : List ℕ) :
    readMany vs.length (vs.flatMap writeVarint ++ rest) = some (vs, rest) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, readMany, readVarint_writeVarint]
    simp [ih]

theorem writeIds_length (es : List Entry) (l : ℕ) : (writeIds l es).length = es.length := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih => simp [writeIds, ih]

theorem writeOffsets_length (es : List Entry) (o : Option ℕ) :
    (writeOffsets o es).length = es.length := by
  induction es generalizing o with
  | nil => rfl
  | cons e es ih => simp [writeOffsets, ih]

/-- The bytes of a directory, before they are compressed. -/
def encodeDir (es : List Entry) : List ℕ :=
  writeVarint es.length ++ ((writeIds 0 es).flatMap writeVarint ++
    ((es.map Entry.run).flatMap writeVarint ++ ((es.map Entry.length).flatMap writeVarint ++
      ((writeOffsets none es).flatMap writeVarint ++ []))))

/-- Read a directory. -/
def decodeDir (bs : List ℕ) : Option (List Entry) :=
  (readVarint bs).bind fun n => (readMany n.1 n.2).bind fun i => (readMany n.1 i.2).bind fun r =>
    (readMany n.1 r.2).bind fun l => (readMany n.1 l.2).map fun o =>
      zipEntries (readIds 0 i.1) r.1 l.1 (readOffsets none o.1 l.1)

/-- **A directory is read back** from its bytes, when its tile numbers never go down. -/
theorem decodeDir_encodeDir (es : List Entry) (h : (es.map Entry.id).IsChain (· ≤ ·)) :
    decodeDir (encodeDir es) = some es := by
  have h0 : (0 :: es.map Entry.id).IsChain (· ≤ ·) := by
    cases es with
    | nil => simp
    | cons e es => rw [List.map_cons, List.isChain_cons_cons]; exact ⟨Nat.zero_le _, h⟩
  have a := fun r => readMany_write (writeIds 0 es) r
  have b := fun r => readMany_write (es.map Entry.run) r
  have c := fun r => readMany_write (es.map Entry.length) r
  have d := fun r => readMany_write (writeOffsets none es) r
  rw [writeIds_length] at a
  rw [List.length_map] at b c
  rw [writeOffsets_length] at d
  rw [decodeDir, encodeDir, readVarint_writeVarint]
  simp only [Option.bind_some, a, b, c, d, Option.map_some, readIds_writeIds es 0 h0,
    readOffsets_writeOffsets, zipEntries_map]

/-! ### Looking up -/

/-- The entry says it holds the tile `i`. -/
def Entry.Holds (e : Entry) (i : ℕ) : Prop := e.id ≤ i ∧ i < e.id + e.run

/-- The last entry that does not begin after `i`. -/
def lastFrom (es : List Entry) (i : ℕ) : Option Entry := (es.filter fun e => e.id ≤ i).getLast?

/-- What a reader does: take that entry, and ask whether its run reaches `i`. -/
def find (es : List Entry) (i : ℕ) : Option Entry := (lastFrom es i).filter fun e => i < e.id + e.run

/-- **No run reaches into a later entry.** -/
def Apart (es : List Entry) : Prop := es.Pairwise fun e e' => e.id + e.run ≤ e'.id

theorem find_mem {es : List Entry} {i : ℕ} {e : Entry} (h : find es i = some e) :
    e ∈ es ∧ e.Holds i := by
  rw [find, Option.filter_eq_some_iff] at h
  have h1 := List.mem_of_getLast? h.1
  rw [List.mem_filter] at h1
  exact ⟨h1.1, by simpa using h1.2, by simpa using h.2⟩

/-- **The reader finds what the entries say.** -/
theorem find_iff {es : List Entry} (h : Apart es) (i : ℕ) (e : Entry) :
    find es i = some e ↔ e ∈ es ∧ e.Holds i := by
  refine ⟨find_mem, ?_⟩
  rintro ⟨he, h1, h2⟩
  obtain ⟨l, r, rfl⟩ := List.append_of_mem he
  have hr : r.filter (fun e => e.id ≤ i) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e' he'
    have := (List.pairwise_cons.1 (List.pairwise_append.1 h).2.1).1 e' he'
    simp only [decide_eq_true_eq, not_le]
    omega
  rw [find, lastFrom, List.filter_append, List.filter_cons, ite_eq_left (by simpa using h1), hr,
    List.getLast?_concat, Option.filter_some, ite_eq_left (by simpa using h2)]

/-- **At most one entry holds a tile.** -/
theorem Apart.unique {es : List Entry} (h : Apart es) {i : ℕ} {e e' : Entry} (he : e ∈ es)
    (he' : e' ∈ es) (h1 : e.Holds i) (h2 : e'.Holds i) : e = e' :=
  Option.some.inj (((find_iff h i e).2 ⟨he, h1⟩).symm.trans ((find_iff h i e').2 ⟨he', h2⟩))

/-- **Runs that overlap lose tiles.**  The numbers go up, an entry says it holds `7`, and the
reader finds nothing. -/
theorem overlap_lost : ∃ es : List Entry, (es.map Entry.id).IsChain (· < ·) ∧
    (∃ e ∈ es, e.Holds 7) ∧ find es 7 = none :=
  ⟨[⟨5, 100, 10, 3⟩, ⟨6, 200, 10, 1⟩], by decide, ⟨_, List.mem_cons_self, by simp [Entry.Holds]⟩, by decide⟩

/-! ### Halving -/

/-- How many of the entries `m, …, n - 1` and before do not begin after `t`, found by halving. -/
def search (f : ℕ → ℕ) (t m n : ℕ) : ℕ :=
  if h : m < n then
    let k := (m + n - 1) / 2
    if f k < t then search f t (k + 1) n
    else if t < f k then search f t m k
    else k + 1
  else m
termination_by n - m

/-- **Halving finds the last entry that does not begin after `t`**: those before the answer do not,
those from the answer on do. -/
theorem search_spec {f : ℕ → ℕ} {n : ℕ} (hf : StrictMonoOn f (Set.Iio n)) (t m : ℕ) (hmn : m ≤ n)
    (hm : ∀ j < m, f j ≤ t) : m ≤ search f t m n ∧ search f t m n ≤ n ∧
      (∀ j < search f t m n, f j ≤ t) ∧ ∀ j, search f t m n ≤ j → j < n → t < f j := by
  fun_induction search f t m n with
  | case1 m n h k h1 ih =>
    have hk : k < n := by omega
    obtain ⟨a, b, c, d⟩ := ih hf (by omega) (fun j hj =>
      (hf.monotoneOn (show j < n by omega) hk (by omega : j ≤ k)).trans h1.le)
    exact ⟨by omega, b, c, d⟩
  | case2 m n h k h1 h2 ih =>
    have hk : k < n := by omega
    obtain ⟨a, b, c, d⟩ := ih (hf.mono (Set.Iio_subset_Iio hk.le)) (by omega) hm
    refine ⟨a, by omega, c, fun j hj hn => ?_⟩
    by_cases hj' : j < k
    · exact d j hj hj'
    · exact h2.trans_le (hf.monotoneOn hk hn (by omega))
  | case3 m n h k h1 h2 =>
    have hk : k < n := by omega
    have e : f k = t := by omega
    refine ⟨by omega, by omega, fun j hj => ?_, fun j hj hn => ?_⟩
    · rw [← e]; exact hf.monotoneOn (show j < n by omega) hk (by omega)
    · rw [← e]; exact hf hk hn (by omega)
  | case4 m n h => exact ⟨le_rfl, hmn, hm, fun j hj hn => by omega⟩

/-! ### Leaves -/

/-- The last leaf whose first tile is not after `i`. -/
def leafOf (cs : List (List Entry)) (i : ℕ) : Option (List Entry) :=
  (cs.filter fun c => c.head?.any fun e => decide (e.id ≤ i)).getLast?

/-- **Cutting a directory into leaves changes no answer.** -/
theorem find_two_levels {cs : List (List Entry)} (hne : ∀ c ∈ cs, c ≠ [])
    (h : (cs.flatten.map Entry.id).Pairwise (· ≤ ·)) (i : ℕ) :
    find cs.flatten i = (leafOf cs i).bind fun c => find c i := by
  suffices lastFrom cs.flatten i = (leafOf cs i).bind fun c => lastFrom c i by
    rw [find, this]
    cases leafOf cs i <;> rfl
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih =>
    rw [List.flatten_append, List.map_append, List.pairwise_append] at h
    have ih := ih (fun c hc => hne c (by simp [hc])) h.1
    obtain ⟨e, r, rfl⟩ := List.exists_cons_of_ne_nil (hne c (by simp))
    have hs : (((e :: r).map Entry.id)).Pairwise (· ≤ ·) := by simpa using h.2.1
    rw [List.map_cons, List.pairwise_cons] at hs
    by_cases hi : e.id ≤ i
    · rw [leafOf, List.filter_append, List.filter_cons, ite_eq_left (by simpa using hi), List.filter_nil,
        List.getLast?_concat, Option.bind_some, lastFrom, lastFrom, List.flatten_append,
        List.filter_append, List.flatten_singleton, List.getLast?_append]
      have : ((e :: r).filter fun e => e.id ≤ i) ≠ [] := by
        rw [List.filter_cons, ite_eq_left (by simpa using hi)]; exact List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast this, Option.some_or]
    · have hn : ((e :: r).filter fun e => e.id ≤ i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · simpa using hi
        · have := hs.1 e'.id (List.mem_map_of_mem he')
          simp only [decide_eq_true_eq]; omega
      rw [leafOf, List.filter_append, List.filter_cons, ite_eq_right (by simpa using hi), List.filter_nil,
        List.append_nil, lastFrom, List.flatten_append, List.filter_append, List.flatten_singleton, hn,
        List.append_nil]
      exact ih

/-! ### How deep the numbers fit -/

/-- **Numbers of tiles below `2^53`, which a double holds exactly: down to zoom `26`.** -/
theorem count_le_53_iff (z : ℕ) : offset 1 (z + 1) ≤ 2 ^ 53 ↔ z ≤ 26 := by
  constructor
  · intro h
    by_contra hc
    have h1 := (offset_mono 1 (show 28 ≤ z + 1 by omega)).trans h
    revert h1; decide
  · intro h
    exact (offset_mono 1 (show z + 1 ≤ 27 by omega)).trans (by decide)

/-- **Numbers of tiles below `2^64`: down to zoom `31`.** -/
theorem count_le_64_iff (z : ℕ) : offset 1 (z + 1) ≤ 2 ^ 64 ↔ z ≤ 31 := by
  constructor
  · intro h
    by_contra hc
    have h1 := (offset_mono 1 (show 33 ≤ z + 1 by omega)).trans h
    revert h1; decide
  · intro h
    exact (offset_mono 1 (show z + 1 ≤ 32 by omega)).trans (by decide)

/-- A tile number is below the number of tiles down to its zoom. -/
theorem pmtilesId_lt {z Z x y : ℕ} (hz : z ≤ Z) (hx : x < 2 ^ z) (hy : y < 2 ^ z) :
    pmtilesId z x y < offset 1 (Z + 1) :=
  (globalId_mem one_pos (hilbertE_lt z (x, y) ⟨hx, hy⟩)).2.trans_le (offset_mono 1 (by omega))

/-- **The example of the PMTiles specification.** -/
theorem pmtilesId_example : pmtilesId 12 3423 1763 = 19078479 := by decide

end Geodesy.Tiles
