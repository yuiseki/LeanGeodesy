import LeanGeodesy.S2.Cube
import LeanGeodesy.Tiles.SpatialOrder
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# S2 cell ids

An S2 cell at level `k ≤ 30` on face `f` with position `pos < 4^k` along the
face's Hilbert curve has the 64-bit id

`f · 2^61 + pos · 2^(61 - 2k) + 2^(60 - 2k)`

(`cellId`): three face bits, `2k` position bits, then a single 1 bit
(`lsb k = 2^(60 - 2k)`) that marks the level.

* `cellId_lt_two_pow_64`: ids fit in 64 bits.
* `cellId_inj`: the id determines the face, the level and the position, so
  ids of different levels never collide.
* `parentId_cellId`: S2's parent operation, clearing the bits below the new
  marker and setting it, gives the cell with position `pos / 4`.
* `mem_range_iff`: **the descendants of a cell at every finer level are
  exactly the ids in `[id - lsb + 1, id + lsb - 1]`** (S2's `range_min`,
  `range_max`), which is what makes S2 covering a set of integer intervals.
* With positions read along the Hilbert curve of `Tiles.Hilbert`
  (`cellIdOf`): the map from (face, tile) to ids is injective
  (`cellIdOf_injective`), there are `6 · 4^k` cells at level `k`
  (`card_cells`), parents agree with the quadtree (`parentId_cellIdOf`), and
  consecutive ids of a face, `2 · lsb k` apart, are cells that share an edge
  (`cellIdOf_succ_adjacent`).
* Points (`cellOfPoint`): every point gets one cell per level from its face,
  `(u, v)`, the quadratic transform and the grid; the cell one level up is
  the parent (`parentId_cellOfPoint`), and the leaf cell lies in the range of
  the cell at every coarser level (`cellOfPoint_mem_range`). So the cells of
  each level partition the sphere, nested from level to level.

Not modelled: S2 orients the Hilbert curve differently on each face (its
`kPosToIJ` tables) so that the curve is continuous across faces; here every
face uses the curve of `Tiles.Hilbert`. Nothing above depends on that choice
except the exact numbering.
-/

namespace Geodesy.S2

open Geodesy.Tiles

/-! ### The id -/

/-- The marker bit of a level-`k` id. -/
def lsb (k : ℕ) : ℕ := 2 ^ (60 - 2 * k)

/-- The S2 cell id of face `f`, level `k`, Hilbert position `pos`. -/
def cellId (f k pos : ℕ) : ℕ := f * 2 ^ 61 + pos * (2 * lsb k) + lsb k

theorem lsb_pos (k : ℕ) : 0 < lsb k := pow_pos (by norm_num) _

theorem two_pow_61 {k : ℕ} (hk : k ≤ 30) : 2 ^ 61 = 4 ^ k * (2 * lsb k) := by
  unfold lsb
  rw [← pow_succ', show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, ← pow_add]
  congr 1
  omega

theorem lsb_add {k d : ℕ} (hk : k + d ≤ 30) : lsb k = 4 ^ d * lsb (k + d) := by
  unfold lsb
  rw [show (4 : ℕ) ^ d = 2 ^ (2 * d) by rw [pow_mul]; norm_num, ← pow_add]
  congr 1
  omega

theorem cellId_eq {f k pos : ℕ} (hk : k ≤ 30) :
    cellId f k pos = (f * 4 ^ k + pos) * (2 * lsb k) + lsb k := by
  rw [cellId, two_pow_61 hk]
  ring

/-- **Ids fit in 64 bits.** -/
theorem cellId_lt_two_pow_64 {f k pos : ℕ} (hf : f < 6) (hk : k ≤ 30) (hp : pos < 4 ^ k) :
    cellId f k pos < 2 ^ 64 := by
  rw [cellId_eq hk]
  have h61 := two_pow_61 hk
  have hL := lsb_pos k
  have h1 : f * 4 ^ k + pos + 1 ≤ 6 * 4 ^ k := by nlinarith
  have h2 : (f * 4 ^ k + pos) * (2 * lsb k) + lsb k < (f * 4 ^ k + pos + 1) * (2 * lsb k) := by
    nlinarith
  have h3 : (f * 4 ^ k + pos + 1) * (2 * lsb k) ≤ 6 * 4 ^ k * (2 * lsb k) :=
    Nat.mul_le_mul_right _ h1
  have h4 : (2 : ℕ) ^ 64 = 8 * 2 ^ 61 := by norm_num
  rw [h4, h61]
  nlinarith

theorem pow_mul_odd_inj {a b m n : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) (h : 2 ^ a * m = 2 ^ b * n) :
    a = b ∧ m = n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hv := congrArg (padicValNat 2) h
  rw [padicValNat.mul (by positivity) hm0, padicValNat.mul (by positivity) hn0,
    padicValNat.prime_pow, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), padicValNat.eq_zero_of_not_dvd (by omega)] at hv
  simp only [add_zero] at hv
  subst hv
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) _) h⟩

theorem mul_add_inj {K f f' p p' : ℕ} (hp : p < K) (hp' : p' < K) (h : f * K + p = f' * K + p') :
    f = f' ∧ p = p' := by
  have hK : 0 < K := by omega
  have e1 : (f * K + p) / K = f := by
    rw [add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hp, zero_add]
  have e2 : (f' * K + p') / K = f' := by
    rw [add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hp', zero_add]
  have hf : f = f' := by rw [← e1, ← e2, h]
  subst hf
  exact ⟨rfl, by omega⟩

/-- **The id determines the face, the level and the position.** -/
theorem cellId_inj {f k pos f' k' pos' : ℕ} (hk : k ≤ 30) (hk' : k' ≤ 30) (hp : pos < 4 ^ k)
    (hp' : pos' < 4 ^ k') (h : cellId f k pos = cellId f' k' pos') :
    f = f' ∧ k = k' ∧ pos = pos' := by
  rw [cellId_eq hk, cellId_eq hk'] at h
  have e : 2 ^ (60 - 2 * k) * (2 * (f * 4 ^ k + pos) + 1) =
      2 ^ (60 - 2 * k') * (2 * (f' * 4 ^ k' + pos') + 1) := by
    unfold lsb at h
    linarith
  obtain ⟨ha, hodd⟩ := pow_mul_odd_inj (by omega) (by omega) e
  have hkk : k = k' := by omega
  subst hkk
  obtain ⟨hf, hpp⟩ := mul_add_inj (f := f) (f' := f') hp hp' (by omega)
  exact ⟨hf, rfl, hpp⟩

/-! ### Parents and ranges -/

/-- S2's parent of a level-`k + 1` id: clear the bits below the level-`k`
marker `lsb k = 4 · lsb (k + 1)` and set it. -/
def parentId (k id : ℕ) : ℕ := id / (8 * lsb (k + 1)) * (8 * lsb (k + 1)) + 4 * lsb (k + 1)

/-- **The parent id is the cell with position `pos / 4`.** -/
theorem parentId_cellId {f k pos : ℕ} (hk : k + 1 ≤ 30) :
    parentId k (cellId f (k + 1) pos) = cellId f k (pos / 4) := by
  have hL : lsb k = 4 * lsb (k + 1) := by rw [lsb_add hk]; ring
  have h61 : 2 ^ 61 = 4 ^ k * (8 * lsb (k + 1)) := by rw [two_pow_61 (by omega : k ≤ 30), hL]; ring
  have hL' := lsb_pos (k + 1)
  unfold parentId cellId
  rw [hL, h61]
  generalize lsb (k + 1) = L at hL' ⊢
  have hpos : pos = 4 * (pos / 4) + pos % 4 := (Nat.div_add_mod pos 4).symm
  have hr : pos % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hsplit : f * (4 ^ k * (8 * L)) + pos * (2 * L) + L =
      (pos % 4 * (2 * L) + L) + (f * 4 ^ k + pos / 4) * (8 * L) := by
    conv_lhs => rw [hpos]
    ring
  have hrem : pos % 4 * (2 * L) + L < 8 * L := by nlinarith
  rw [hsplit, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrem, zero_add]
  ring

/-- S2's `range_min`. -/
def rangeMin (k id : ℕ) : ℕ := id - lsb k + 1

/-- S2's `range_max`. -/
def rangeMax (k id : ℕ) : ℕ := id + lsb k - 1

theorem block_iff {B K f f' p q s : ℕ} (hB : 0 < B) (hp : p < K) (hq : q < K) (hs0 : 1 ≤ s)
    (hs1 : s < B) :
    ((f * K + p) * B + 1 ≤ (f' * K + q) * B + s ∧ (f' * K + q) * B + s ≤ (f * K + p) * B + B - 1) ↔
      (f' = f ∧ q = p) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hA : f' * K + q = f * K + p := by
      rcases lt_trichotomy (f' * K + q) (f * K + p) with hlt | heq | hgt
      · have : (f' * K + q + 1) * B ≤ (f * K + p) * B := Nat.mul_le_mul_right _ hlt
        nlinarith
      · exact heq
      · have : (f * K + p + 1) * B ≤ (f' * K + q) * B := Nat.mul_le_mul_right _ hgt
        have : (f * K + p) * B + B - 1 < (f * K + p) * B + B := by omega
        nlinarith
    exact mul_add_inj hq hp hA
  · rintro ⟨rfl, rfl⟩
    constructor <;> omega

/-- **The descendants of a cell are one interval of ids**: a cell `d` levels
below lies in `[rangeMin, rangeMax]` of the cell `(f, k, pos)` exactly when it
has the same face and its position divided by `4^d` is `pos`. -/
theorem mem_range_iff {f k pos f' d pos' : ℕ} (hk : k + d ≤ 30) (hp : pos < 4 ^ k)
    (hp' : pos' < 4 ^ (k + d)) :
    (rangeMin k (cellId f k pos) ≤ cellId f' (k + d) pos' ∧
      cellId f' (k + d) pos' ≤ rangeMax k (cellId f k pos)) ↔ (f' = f ∧ pos' / 4 ^ d = pos) := by
  have hk0 : k ≤ 30 := by omega
  have hLd := lsb_add hk
  have h61 := two_pow_61 hk0
  have hL' := lsb_pos (k + d)
  have h4d : 0 < 4 ^ d := pow_pos (by norm_num) d
  set L := lsb k
  set L' := lsb (k + d)
  have hpos : pos' = pos' / 4 ^ d * 4 ^ d + pos' % 4 ^ d := (Nat.div_add_mod' pos' (4 ^ d)).symm
  have hr : pos' % 4 ^ d < 4 ^ d := Nat.mod_lt _ h4d
  have hq : pos' / 4 ^ d < 4 ^ k := by
    rw [Nat.div_lt_iff_lt_mul h4d, ← pow_add]; exact hp'
  have hid : cellId f k pos = (f * 4 ^ k + pos) * (2 * L) + L := cellId_eq hk0
  have hid' : cellId f' (k + d) pos' =
      (f' * 4 ^ k + pos' / 4 ^ d) * (2 * L) + (pos' % 4 ^ d * (2 * L') + L') := by
    unfold cellId
    rw [h61, hLd]
    conv_lhs => rw [hpos]
    ring
  have hs1 : pos' % 4 ^ d * (2 * L') + L' < 2 * L := by
    rw [hLd]
    have : pos' % 4 ^ d + 1 ≤ 4 ^ d := hr
    nlinarith
  have hmin : rangeMin k (cellId f k pos) = (f * 4 ^ k + pos) * (2 * L) + 1 := by
    rw [rangeMin, hid]; omega
  have hmax : rangeMax k (cellId f k pos) = (f * 4 ^ k + pos) * (2 * L) + 2 * L - 1 := by
    rw [rangeMax, hid]; omega
  rw [hmin, hmax, hid']
  exact block_iff (by have := lsb_pos k; omega) hp hq (by omega) hs1

/-! ### Cells along the Hilbert curve -/

/-- The id of the tile `t` of face `f` at level `k`, numbered along the
Hilbert curve. -/
def cellIdOf (f k : ℕ) (t : Tile k) : ℕ := cellId f k (encode k t).1

theorem cellIdOf_injective {k : ℕ} (hk : k ≤ 30) :
    Function.Injective fun x : Fin 6 × Tile k => cellIdOf x.1 k x.2 := by
  rintro ⟨f, t⟩ ⟨f', t'⟩ h
  obtain ⟨hf, -, hp⟩ := cellId_inj hk hk (encode k t).2 (encode k t').2 h
  have ht : t = t' := by
    have := congrArg (decode k) (Fin.ext hp : encode k t = encode k t')
    rwa [decode_encode, decode_encode] at this
  exact Prod.ext (Fin.ext hf) ht

/-- There are `6 · 4^k` cells at level `k`. -/
theorem card_cells (k : ℕ) : Fintype.card (Fin 6 × Tile k) = 6 * 4 ^ k := by
  rw [Fintype.card_prod, Fintype.card_fin, card_tile]

theorem parentId_cellIdOf {f k : ℕ} (hk : k + 1 ≤ 30) (t : Tile (k + 1)) :
    parentId k (cellIdOf f (k + 1) t) = cellIdOf f k (parent t) := by
  unfold cellIdOf
  rw [parentId_cellId hk]
  congr 1
  have := hilbertOrder.index_parent k t
  rw [hilbertOrder_index, hilbertOrder_index] at this
  exact this.symm

/-- **Consecutive ids along a face are neighbours**: the next cell along the
Hilbert curve has id `2 · lsb k` larger and shares an edge. -/
theorem cellIdOf_succ_adjacent {f k : ℕ} (i : Fin (4 ^ k)) (h : i.1 + 1 < 4 ^ k) :
    cellIdOf f k (decode k ⟨i.1 + 1, h⟩) = cellIdOf f k (decode k i) + 2 * lsb k ∧
      Adjacent (decode k i) (decode k ⟨i.1 + 1, h⟩) := by
  refine ⟨?_, hilbert_adjacent i h⟩
  unfold cellIdOf cellId
  rw [encode_decode, encode_decode]
  ring

/-! ### The cells of a point -/

/-- The tile of the point `p` at level `k` on its face. -/
noncomputable def tileOfPoint (k : ℕ) (p : R3) : Tile k :=
  (⟨ijOfST k (uvToST (toUV (face p) p).1), ijOfST_lt k _⟩,
    ⟨ijOfST k (uvToST (toUV (face p) p).2), ijOfST_lt k _⟩)

/-- The level-`k` cell id of the point `p`. -/
noncomputable def cellOfPoint (k : ℕ) (p : R3) : ℕ := cellIdOf (face p) k (tileOfPoint k p)

theorem parent_tileOfPoint (k : ℕ) (p : R3) :
    parent (tileOfPoint (k + 1) p) = tileOfPoint k p := by
  obtain ⟨hu, hv⟩ := abs_toUV_le p
  ext
  · rw [(parent_val _).1]
    exact ijOfST_succ_div_two k (uvToST_mem_Icc hu).2
  · rw [(parent_val _).2]
    exact ijOfST_succ_div_two k (uvToST_mem_Icc hv).2

/-- **One level up is the parent.** -/
theorem parentId_cellOfPoint {k : ℕ} (hk : k + 1 ≤ 30) (p : R3) :
    parentId k (cellOfPoint (k + 1) p) = cellOfPoint k p := by
  unfold cellOfPoint
  rw [parentId_cellIdOf hk, parent_tileOfPoint]

theorem ancestor_tileOfPoint (k : ℕ) : (d : ℕ) → (p : R3) →
    ancestor d (tileOfPoint (k + d) p) = tileOfPoint k p
  | 0, p => rfl
  | d + 1, p => by
    show ancestor d (parent (tileOfPoint (k + d + 1) p)) = _
    rw [parent_tileOfPoint, ancestor_tileOfPoint k d p]

/-- **The finer cell lies in the range of the coarser one**: for every point,
its cell `d` levels down has its id in `[rangeMin, rangeMax]` of its level-`k`
cell. -/
theorem cellOfPoint_mem_range {k d : ℕ} (hk : k + d ≤ 30) (p : R3) :
    rangeMin k (cellOfPoint k p) ≤ cellOfPoint (k + d) p ∧
      cellOfPoint (k + d) p ≤ rangeMax k (cellOfPoint k p) := by
  unfold cellOfPoint cellIdOf
  refine (mem_range_iff hk (encode k _).2 (encode (k + d) _).2).2 ⟨rfl, ?_⟩
  have := hilbertOrder.index_ancestor d (tileOfPoint (k + d) p)
  rw [hilbertOrder_index, hilbertOrder_index, ancestor_tileOfPoint] at this
  exact this.symm

/-- A check: the face-0 cell at level 0 has id `2^60`, its range is
`[1, 2^61 - 1]`, and face 1 starts at `2^61 + 2^60`. -/
example : cellId 0 0 0 = 2 ^ 60 ∧ rangeMin 0 (cellId 0 0 0) = 1 ∧
    rangeMax 0 (cellId 0 0 0) = 2 ^ 61 - 1 ∧ cellId 1 0 0 = 2 ^ 61 + 2 ^ 60 := by decide

end Geodesy.S2
