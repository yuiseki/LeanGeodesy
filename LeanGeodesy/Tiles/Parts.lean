import LeanGeodesy.Tiles.GlobalId
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numbers and files for the tiles of twelve faces

* `uniq_injective`: `4 · 4^k + n`, with `n < 12 · 4^k`, names a tile of any order `k` once;
  `uniq_order`: the order can be read off.
* `nested_lt_iff`: the numbers fit the whole numbers of a `double`, below `2^53`, exactly up to order
  `24`; `uniq_lt` : so do the numbers `4 · 4^k + n`.
* `part_unique`, `part_children`: **when a face is split into one file for each tile of order `P`, a
  tile of order `z ≥ P` is in exactly one file, and its children are in the same one.**
* `part_none`: a tile of an order below `P` has parts in several files, so the first order that is
  moved must not be below `P`.
* `pixel_column`, `pixel_centre`: the pixels of a tile are the cells of a finer order.
-/

namespace Geodesy.Tiles

/-! ### One number for all orders -/

/-- The number of a tile among the tiles of all orders. -/
def uniq (k n : ℕ) : ℕ := 4 * 4 ^ k + n

theorem uniq_mem {k n : ℕ} (h : n < 12 * 4 ^ k) : 4 ^ (k + 1) ≤ uniq k n ∧ uniq k n < 4 ^ (k + 2) := by
  unfold uniq
  rw [pow_succ, pow_succ, pow_succ]
  omega

/-- **The order can be read off.** -/
theorem uniq_order {k n : ℕ} (h : n < 12 * 4 ^ k) : Nat.log 4 (uniq k n) = k + 1 := by
  obtain ⟨h1, h2⟩ := uniq_mem h
  exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2

/-- **No two tiles of any orders have the same number.** -/
theorem uniq_injective {k n k' n' : ℕ} (h : n < 12 * 4 ^ k) (h' : n' < 12 * 4 ^ k')
    (e : uniq k n = uniq k' n') : k = k' ∧ n = n' := by
  have h1 := uniq_order h
  rw [e, uniq_order h'] at h1
  have hk : k = k' := by omega
  subst hk
  unfold uniq at e
  exact ⟨rfl, by omega⟩

/-- **All numbers of an order are below `2^53` exactly up to order `24`.** -/
theorem nested_lt_iff (k : ℕ) : 12 * 4 ^ k ≤ 2 ^ 53 ↔ k ≤ 24 := by
  constructor
  · intro h
    by_contra hc
    have : 4 ^ 25 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this h
    omega
  · intro h
    have : 4 ^ k ≤ 4 ^ 24 := Nat.pow_le_pow_right (by norm_num) h
    norm_num at this ⊢
    omega

theorem uniq_lt {k n : ℕ} (hk : k ≤ 24) (h : n < 12 * 4 ^ k) : uniq k n < 2 ^ 53 := by
  have h1 := (uniq_mem h).2
  have : 4 ^ (k + 2) ≤ 4 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at this ⊢
  omega

/-! ### A face in several files -/

/-- The file of order `P` that holds the tile `(x, y)` of order `z`. -/
def partOf (P z x y : ℕ) : ℕ × ℕ := (x / 2 ^ (z - P), y / 2 ^ (z - P))

/-- The tile `(x, y)` of order `z` lies in the tile `q` of order `P ≤ z`. -/
def Inside (P z x y : ℕ) (q : ℕ × ℕ) : Prop :=
  (q.1 * 2 ^ (z - P) ≤ x ∧ x < (q.1 + 1) * 2 ^ (z - P)) ∧
    (q.2 * 2 ^ (z - P) ≤ y ∧ y < (q.2 + 1) * 2 ^ (z - P))

/-- **A tile is in exactly one file**, the one found by shifting. -/
theorem part_unique (P z x y : ℕ) (q : ℕ × ℕ) : Inside P z x y q ↔ q = partOf P z x y := by
  have hp : 0 < 2 ^ (z - P) := by positivity
  have key : ∀ a u : ℕ, (a * 2 ^ (z - P) ≤ u ∧ u < (a + 1) * 2 ^ (z - P)) ↔ a = u / 2 ^ (z - P) := by
    intro a u
    rw [← Nat.le_div_iff_mul_le hp, ← Nat.div_lt_iff_lt_mul hp]
    omega
  rw [Inside, key, key, partOf, Prod.ext_iff]

theorem part_lt {P z x y : ℕ} (hz : P ≤ z) (hx : x < 2 ^ z) (hy : y < 2 ^ z) :
    (partOf P z x y).1 < 2 ^ P ∧ (partOf P z x y).2 < 2 ^ P := by
  have e : 2 ^ z = 2 ^ P * 2 ^ (z - P) := by rw [← pow_add]; congr 1; omega
  exact ⟨by rw [partOf, Nat.div_lt_iff_lt_mul (by positivity), ← e]; exact hx,
    by rw [partOf, Nat.div_lt_iff_lt_mul (by positivity), ← e]; exact hy⟩

/-- **The children of a tile are in its file.** -/
theorem part_children {P z : ℕ} (hz : P ≤ z) (x y : ℕ) :
    partOf P (z + 1) x y = partOf P z (x / 2) (y / 2) := by
  rw [partOf, partOf, show z + 1 - P = (z - P) + 1 by omega, pow_succ', Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul]

/-- **A tile of an order below `P` reaches into several files**: two of its descendants of order
`P` are different. -/
theorem part_none {P z : ℕ} (h : z < P) (x : ℕ) :
    ∃ a b : ℕ, a ≠ b ∧ a / 2 ^ (P - z) = x ∧ b / 2 ^ (P - z) = x := by
  have h2 : 2 ≤ 2 ^ (P - z) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨x * 2 ^ (P - z), x * 2 ^ (P - z) + 1, by omega, Nat.mul_div_cancel _ (by omega), ?_⟩
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

/-! ### Pixels are cells -/

/-- Pixel `c` of tile `i` is the column `i W + c` of the finer order, and nothing else is. -/
theorem pixel_column {W c : ℕ} (hc : c < W) (i n : ℕ) : n = i * W + c ↔ n / W = i ∧ n % W = c := by
  have hW : 0 < W := by omega
  constructor
  · rintro rfl
    rw [add_comm, Nat.add_mul_div_right _ _ hW, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hc,
      Nat.mod_eq_of_lt hc]
    omega
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod' n W).symm

/-- **The centre of a pixel is the centre of that cell.** -/
theorem pixel_centre (k m i c : ℕ) :
    ((i : ℝ) + (c + 1 / 2) / 2 ^ m) / 2 ^ k = ((i * 2 ^ m + c : ℕ) + 1 / 2) / 2 ^ (k + m) := by
  rw [pow_add]; push_cast; field_simp; ring

end Geodesy.Tiles
