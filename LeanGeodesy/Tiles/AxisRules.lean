import LeanGeodesy.Tiles.PaddedRange
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The rules in use for one axis

Along one axis the world is `[0, 1]`, and at zoom `z` it has the tiles `0, …, 2^z - 1`.  Programs
use four rules for the tile of a point `u`:

* `floorIx`: `⌊u 2^z⌋`, the usual one; right on `[0, 1)` (`floorIx_mem_iff`), outside at `1`;
* `ceilIx`: `⌈u 2^z⌉ - 1`, as in GDAL's tile programs; right on `(0, 1]` (`ceilIx_mem_iff`), outside
  at `0`;
* `cutIx`: `floorIx` with what is outside put into the last tile; right everywhere (`cutIx_mem`);
* `wrapIx`: `floorIx` of the part after the point; right everywhere, and the only one of the four
  for which `0` and `1` are the same place (`wrapIx_add_int`, `cutIx_seam`).

All four go with halving (`floorIx_half` and so on).

* `floorIx_eq_ceilIx_iff`: **the first two differ exactly on the borders between tiles.**
* `flip_floorIx`: **counting from the other end turns one into the other**, so counting rows from
  the north and turning them round is not counting from the south (`flip_eq_iff`).
* `nudge_out`: adding a small number before rounding only moves the borders, and the last one out
  of the world.
* `floorIx_stable`: what a computed value must fulfil to give the right tile.
-/

namespace Geodesy.Tiles

/-- Round down. -/
noncomputable def floorIx (z : ℕ) (u : ℝ) : ℤ := ⌊u * 2 ^ z⌋

/-- Round up and take one off. -/
noncomputable def ceilIx (z : ℕ) (u : ℝ) : ℤ := ⌈u * 2 ^ z⌉ - 1

/-- Round down and stay inside. -/
noncomputable def cutIx (z : ℕ) (u : ℝ) : ℤ := max 0 (min (2 ^ z - 1) ⌊u * 2 ^ z⌋)

/-- Go round the world, then round down. -/
noncomputable def wrapIx (z : ℕ) (u : ℝ) : ℤ := ⌊Int.fract u * 2 ^ z⌋

/-! ### Where the rules stay inside -/

theorem floorIx_mem_iff (z : ℕ) (u : ℝ) : (0 ≤ floorIx z u ∧ floorIx z u < 2 ^ z) ↔ 0 ≤ u ∧ u < 1 := by
  have hp : (0 : ℝ) < 2 ^ z := by positivity
  rw [floorIx, Int.floor_nonneg, Int.floor_lt, mul_nonneg_iff_of_pos_right hp]
  push_cast
  rw [mul_lt_iff_lt_one_left hp]

theorem ceilIx_mem_iff (z : ℕ) (u : ℝ) : (0 ≤ ceilIx z u ∧ ceilIx z u < 2 ^ z) ↔ 0 < u ∧ u ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ z := by positivity
  have h1 : 0 ≤ ceilIx z u ↔ 0 < u := by
    rw [ceilIx, sub_nonneg, Int.one_le_ceil_iff, mul_pos_iff_of_pos_right hp]
  have h2 : ceilIx z u < 2 ^ z ↔ u ≤ 1 := by
    rw [ceilIx, Int.sub_one_lt_iff, Int.ceil_le]
    push_cast
    rw [mul_le_iff_le_one_left hp]
  rw [h1, h2]

theorem cutIx_mem (z : ℕ) (u : ℝ) : 0 ≤ cutIx z u ∧ cutIx z u < 2 ^ z := by
  have : (0 : ℤ) < 2 ^ z := by positivity
  unfold cutIx; omega

theorem wrapIx_mem (z : ℕ) (u : ℝ) : 0 ≤ wrapIx z u ∧ wrapIx z u < 2 ^ z :=
  (floorIx_mem_iff z (Int.fract u)).2 ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩

/-- **Rounding down puts the far end of the world one tile outside.** -/
theorem floorIx_one (z : ℕ) : floorIx z 1 = 2 ^ z := by
  rw [floorIx, one_mul]; exact_mod_cast Int.floor_intCast (2 ^ z : ℤ)

/-- **Rounding up puts the near end one tile outside.** -/
theorem ceilIx_zero (z : ℕ) : ceilIx z 0 = -1 := by simp [ceilIx]

theorem cutIx_eq {z : ℕ} {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : cutIx z u = floorIx z u := by
  have := (floorIx_mem_iff z u).2 ⟨h0, h1⟩
  unfold cutIx; unfold floorIx at *; omega

theorem wrapIx_eq {z : ℕ} {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : wrapIx z u = floorIx z u := by
  rw [wrapIx, Int.fract_eq_self.2 ⟨h0, h1⟩, floorIx]

/-! ### Halving -/

theorem floor_half (y : ℝ) : ⌊2 * y⌋ / 2 = ⌊y⌋ := by have := floor_two_mul y; omega

theorem floorIx_half (z : ℕ) (u : ℝ) : floorIx (z + 1) u / 2 = floorIx z u := by
  rw [floorIx, show u * 2 ^ (z + 1) = 2 * (u * 2 ^ z) by ring, floor_half, floorIx]

theorem ceilIx_half (z : ℕ) (u : ℝ) : ceilIx (z + 1) u / 2 = ceilIx z u := by
  have h := floor_two_mul (-(u * 2 ^ z))
  rw [ceilIx, ceilIx, show u * 2 ^ (z + 1) = -(2 * -(u * 2 ^ z)) by ring,
    Int.ceil_neg]
  have e : ⌈u * 2 ^ z⌉ = -⌊-(u * 2 ^ z)⌋ := by rw [Int.floor_neg, neg_neg]
  rw [e]; omega

theorem cutIx_half (z : ℕ) (u : ℝ) : cutIx (z + 1) u / 2 = cutIx z u := by
  have h := floorIx_half z u
  have : (0 : ℤ) < 2 ^ z := by positivity
  unfold cutIx; unfold floorIx at h
  rw [show (2 : ℤ) ^ (z + 1) = 2 * 2 ^ z by ring]
  omega

theorem wrapIx_half (z : ℕ) (u : ℝ) : wrapIx (z + 1) u / 2 = wrapIx z u := floorIx_half z _

/-! ### The two ends of the world -/

/-- **Going round the world changes nothing.** -/
theorem wrapIx_add_int (z : ℕ) (u : ℝ) (n : ℤ) : wrapIx z (u + n) = wrapIx z u := by
  rw [wrapIx, Int.fract_add_intCast, wrapIx]

/-- **Staying inside does not join the ends**: from zoom `1` on they are in different tiles. -/
theorem cutIx_seam {z : ℕ} (hz : 1 ≤ z) : cutIx z 0 ≠ cutIx z 1 := by
  have h1 : (⌊(1 : ℝ) * 2 ^ z⌋ : ℤ) = 2 ^ z := floorIx_one z
  have h2 : (2 : ℤ) ^ 1 ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) hz
  unfold cutIx
  rw [h1, zero_mul, Int.floor_zero]
  omega

/-! ### Where the rules differ -/

/-- **Rounding down and rounding up differ exactly on the borders.** -/
theorem floorIx_eq_ceilIx_iff (z : ℕ) (u : ℝ) :
    floorIx z u = ceilIx z u ↔ ¬ ∃ m : ℤ, u * 2 ^ z = m := by
  unfold floorIx ceilIx
  constructor
  · rintro h ⟨m, hm⟩
    rw [hm, Int.floor_intCast, Int.ceil_intCast] at h; omega
  · intro h
    have a := Int.floor_le (u * 2 ^ z)
    have b := Int.lt_floor_add_one (u * 2 ^ z)
    have c : ((⌊u * 2 ^ z⌋ : ℤ) : ℝ) ≠ u * 2 ^ z := fun e => h ⟨_, e.symm⟩
    have : ⌈u * 2 ^ z⌉ = ⌊u * 2 ^ z⌋ + 1 := by
      rw [Int.ceil_eq_iff]; push_cast
      exact ⟨by linarith [lt_of_le_of_ne a c], b.le⟩
    omega

/-- **Turned round, rounding down is rounding up from the other end.** -/
theorem flip_floorIx (z : ℕ) (u : ℝ) : 2 ^ z - 1 - floorIx z u = ceilIx z (1 - u) := by
  rw [ceilIx, floorIx, show (1 - u) * 2 ^ z = ((2 ^ z : ℤ) : ℝ) + -(u * 2 ^ z) by push_cast; ring,
    Int.ceil_intCast_add, Int.ceil_neg]
  ring

/-- **Rows counted from the north and turned round are the rows counted from the south, but for the
points on a border.** -/
theorem flip_eq_iff (z : ℕ) (u : ℝ) :
    2 ^ z - 1 - floorIx z u = floorIx z (1 - u) ↔ ¬ ∃ m : ℤ, u * 2 ^ z = m := by
  rw [flip_floorIx, eq_comm, floorIx_eq_ceilIx_iff, not_iff_not]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨2 ^ z - m, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩; exact ⟨2 ^ z - m, by push_cast; linarith⟩

/-- **A small number added before rounding moves the last border out of the world**: there are
points short of the end that get a tile that does not exist. -/
theorem nudge_out (z : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ u, 0 ≤ u ∧ u < 1 ∧ floorIx z (u + ε) = 2 ^ z :=
  ⟨1 - ε, by linarith, by linarith, by rw [sub_add_cancel, floorIx_one]⟩

/-- And it changes the tile of points that are not on a border. -/
theorem nudge_differs {z : ℕ} (hz : 1 ≤ z) {ε : ℝ} (h0 : 0 < ε) (h1 : ε * 2 ^ z ≤ 1) :
    ∃ u, 0 ≤ u ∧ u < 1 ∧ floorIx z (u + ε) ≠ floorIx z u := by
  have hp : (0 : ℝ) < 2 ^ z := by positivity
  have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) hz
  refine ⟨1 / 2 ^ z - ε, ?_, ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ hp]; exact h1
  · have : 1 / (2 : ℝ) ^ z ≤ 1 := by rw [div_le_one hp]; linarith
    linarith
  · have a : floorIx z (1 / 2 ^ z - ε + ε) = 1 := by
      rw [floorIx, sub_add_cancel, one_div, inv_mul_cancel₀ hp.ne', Int.floor_one]
    have b : floorIx z (1 / 2 ^ z - ε) = 0 := by
      rw [floorIx, sub_mul, one_div, inv_mul_cancel₀ hp.ne', Int.floor_eq_iff]
      have := mul_pos h0 hp
      constructor <;> push_cast <;> linarith
    rw [a, b]; norm_num

/-- **When a computed value still gives the right tile**: when it is off by less than the point is
from the nearest border. -/
theorem floorIx_stable {z : ℕ} {u v δ : ℝ} (hδ : ∀ m : ℤ, δ ≤ |u * 2 ^ z - m|)
    (h : |v - u| * 2 ^ z < δ) : floorIx z v = floorIx z u := by
  have hp : (0 : ℝ) < 2 ^ z := by positivity
  have e : |v * 2 ^ z - u * 2 ^ z| < δ := by rwa [← sub_mul, abs_mul, abs_of_pos hp]
  have a := Int.floor_le (u * 2 ^ z)
  have b := Int.lt_floor_add_one (u * 2 ^ z)
  have c := hδ ⌊u * 2 ^ z⌋
  have d := hδ (⌊u * 2 ^ z⌋ + 1)
  push_cast at d
  rw [abs_of_nonneg (by linarith)] at c
  rw [abs_of_neg (by linarith)] at d
  rw [abs_lt] at e
  rw [floorIx, floorIx, Int.floor_eq_iff]
  constructor <;> linarith [e.1, e.2]

end Geodesy.Tiles
