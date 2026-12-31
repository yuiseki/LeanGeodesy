import Mathlib

/-!
# Tile ranges with a margin of tiles, zoom by zoom

A coordinate `x` in tile units at one zoom is `2 x` at the next.  A map of a box takes the tiles
from `⌊x₀⌋` to `⌊x₁⌋` and a margin of `m` tiles on both sides.  In the coordinates of the world the
range shrinks with every zoom, so

* what lies inside the range at the last zoom lies inside at all zooms before
  (`padded_subset_of_le`), and
* what misses the range at one zoom misses it at all later ones (`disjoint_of_le`).

For the lower side this needs no margin; for the upper side the tile itself is enough
(`paddedHi_succ_le` holds for every `m`).
-/

namespace Geodesy.Tiles

/-- The western or southern edge of the range at zoom `z`, in world coordinates. -/
noncomputable def paddedLo (m : ℕ) (x : ℝ) (z : ℕ) : ℝ := (⌊x * 2 ^ z⌋ - m) / 2 ^ z

/-- The eastern or northern edge. -/
noncomputable def paddedHi (m : ℕ) (x : ℝ) (z : ℕ) : ℝ := (⌊x * 2 ^ z⌋ + 1 + m) / 2 ^ z

theorem floor_two_mul (y : ℝ) : 2 * ⌊y⌋ ≤ ⌊2 * y⌋ ∧ ⌊2 * y⌋ ≤ 2 * ⌊y⌋ + 1 := by
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le y]
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one y]

theorem paddedLo_le_succ (m : ℕ) (x : ℝ) (z : ℕ) : paddedLo m x z ≤ paddedLo m x (z + 1) := by
  have h : (2 * ⌊x * 2 ^ z⌋ : ℝ) ≤ ⌊2 * (x * 2 ^ z)⌋ := by exact_mod_cast (floor_two_mul _).1
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [paddedLo, paddedLo, pow_succ, show x * (2 ^ z * 2) = 2 * (x * 2 ^ z) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ z := by positivity
  nlinarith

theorem paddedHi_succ_le (m : ℕ) (x : ℝ) (z : ℕ) : paddedHi m x (z + 1) ≤ paddedHi m x z := by
  have h : (⌊2 * (x * 2 ^ z)⌋ : ℝ) ≤ 2 * ⌊x * 2 ^ z⌋ + 1 := by exact_mod_cast (floor_two_mul _).2
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [paddedHi, paddedHi, pow_succ, show x * (2 ^ z * 2) = 2 * (x * 2 ^ z) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ z := by positivity
  nlinarith

theorem paddedLo_mono (m : ℕ) (x : ℝ) : Monotone (paddedLo m x) :=
  monotone_nat_of_le_succ (paddedLo_le_succ m x)

theorem paddedHi_anti (m : ℕ) (x : ℝ) : Antitone (paddedHi m x) :=
  antitone_nat_of_succ_le (paddedHi_succ_le m x)

/-- **Inside at the last zoom, inside at every zoom before.** -/
theorem padded_subset_of_le (m : ℕ) (x₀ x₁ : ℝ) {z z' : ℕ} (h : z ≤ z') :
    Set.Icc (paddedLo m x₀ z') (paddedHi m x₁ z') ⊆ Set.Icc (paddedLo m x₀ z) (paddedHi m x₁ z) :=
  Set.Icc_subset_Icc (paddedLo_mono m x₀ h) (paddedHi_anti m x₁ h)

/-- **Outside at one zoom, outside at every later zoom.** -/
theorem disjoint_of_le (m : ℕ) (x₀ x₁ : ℝ) {z z' : ℕ} (h : z ≤ z') {s : Set ℝ}
    (hs : Disjoint s (Set.Icc (paddedLo m x₀ z) (paddedHi m x₁ z))) :
    Disjoint s (Set.Icc (paddedLo m x₀ z') (paddedHi m x₁ z')) :=
  hs.mono_right (padded_subset_of_le m x₀ x₁ h)

/-- The box itself is in the range at every zoom. -/
theorem box_subset (m : ℕ) (x₀ x₁ : ℝ) (z : ℕ) :
    Set.Icc x₀ x₁ ⊆ Set.Icc (paddedLo m x₀ z) (paddedHi m x₁ z) := by
  have h2 : (0 : ℝ) < 2 ^ z := by positivity
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [paddedLo, div_le_iff₀ h2]
    linarith [Int.floor_le (x₀ * 2 ^ z)]
  · rw [paddedHi, le_div_iff₀ h2]
    linarith [Int.lt_floor_add_one (x₁ * 2 ^ z)]

end Geodesy.Tiles
