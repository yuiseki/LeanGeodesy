import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Predicting a height from its neighbours

The gradient-adjusted prediction of CALIC (Wu and Memon 1997) takes seven neighbours that are
already known: `a` before the pixel, `b` above it, `c` and `d` on both sides of `b`, and three
farther ones.  Version 4 of the `hpxd` elevation format uses it, and chooses one of twelve tables by
how much the near neighbours differ.

* `predict_add`: **the same amount added to all neighbours is added to the prediction**, so only the
  shape of the ground matters, not its height.
* `predict_const`: on level ground nothing is left to store.
* `raw_sixteenths`: before rounding the prediction is a whole number of sixteenths, so whole-number
  and floating-point programs agree.
* `context_lt`, `context_eq_zero_iff`, `context_mono`: the table number is below `12`, is `0` exactly
  when the near neighbours are equal, and grows with their differences.
-/

namespace Geodesy.Elevation.Neighbours

/-- The seven neighbours. -/
structure Near where
  (a b c d aa bb bd : ℤ)

/-- All neighbours raised by `t`. -/
def Near.add (n : Near) (t : ℤ) : Near :=
  ⟨n.a + t, n.b + t, n.c + t, n.d + t, n.aa + t, n.bb + t, n.bd + t⟩

/-- How much the ground changes along the row. -/
def Near.dh (n : Near) : ℤ := |n.a - n.aa| + |n.b - n.c| + |n.b - n.d|

/-- How much the ground changes across the rows. -/
def Near.dv (n : Near) : ℤ := |n.a - n.c| + |n.b - n.bb| + |n.d - n.bd|

/-- The mean of the two nearest, corrected by the slope above. -/
def Near.mid (n : Near) : ℚ := (n.a + n.b) / 2 + (n.d - n.c) / 4

/-- The prediction before rounding. -/
def Near.raw (n : Near) : ℚ :=
  if 80 < n.dv - n.dh then n.a
  else if 80 < n.dh - n.dv then n.b
  else if 32 < n.dv - n.dh then (n.mid + n.a) / 2
  else if 8 < n.dv - n.dh then (3 * n.mid + n.a) / 4
  else if 32 < n.dh - n.dv then (n.mid + n.b) / 2
  else if 8 < n.dh - n.dv then (3 * n.mid + n.b) / 4
  else n.mid

/-- The prediction, rounded with halves up. -/
def Near.predict (n : Near) : ℤ := ⌊n.raw + 1 / 2⌋

theorem dh_add (n : Near) (t : ℤ) : (n.add t).dh = n.dh := by
  simp only [Near.dh, Near.add, add_sub_add_right_eq_sub]

theorem dv_add (n : Near) (t : ℤ) : (n.add t).dv = n.dv := by
  simp only [Near.dv, Near.add, add_sub_add_right_eq_sub]

theorem raw_add (n : Near) (t : ℤ) : (n.add t).raw = n.raw + t := by
  have hm : (n.add t).mid = n.mid + t := by simp only [Near.mid, Near.add]; push_cast; ring
  unfold Near.raw
  rw [dh_add, dv_add, hm]
  split_ifs <;> simp only [Near.add] <;> push_cast <;> ring

/-- **Only the shape matters**: raising all neighbours raises the prediction as much. -/
theorem predict_add (n : Near) (t : ℤ) : (n.add t).predict = n.predict + t := by
  rw [Near.predict, Near.predict, raw_add, show n.raw + t + 1 / 2 = n.raw + 1 / 2 + t by ring,
    Int.floor_add_intCast]

/-- **Level ground is predicted exactly.** -/
theorem predict_const (t : ℤ) : (⟨t, t, t, t, t, t, t⟩ : Near).predict = t := by
  have h : (⟨0, 0, 0, 0, 0, 0, 0⟩ : Near).predict = 0 := by
    norm_num [Near.predict, Near.raw, Near.dh, Near.dv, Near.mid]
  have := predict_add ⟨0, 0, 0, 0, 0, 0, 0⟩ t
  rw [h] at this
  simpa [Near.add] using this

/-- **Before rounding the prediction is a whole number of sixteenths.** -/
theorem raw_sixteenths (n : Near) : ∃ m : ℤ, n.raw = m / 16 := by
  have hm : n.mid = ((2 * (n.a + n.b) + (n.d - n.c) : ℤ) : ℚ) / 4 := by
    unfold Near.mid; push_cast; ring
  unfold Near.raw
  rw [hm]
  generalize 2 * (n.a + n.b) + (n.d - n.c) = q
  split_ifs
  · exact ⟨16 * n.a, by push_cast; ring⟩
  · exact ⟨16 * n.b, by push_cast; ring⟩
  · exact ⟨2 * q + 8 * n.a, by push_cast; ring⟩
  · exact ⟨3 * q + 4 * n.a, by push_cast; ring⟩
  · exact ⟨2 * q + 8 * n.b, by push_cast; ring⟩
  · exact ⟨3 * q + 4 * n.b, by push_cast; ring⟩
  · exact ⟨4 * q, by push_cast; ring⟩

/-! ### Which table -/

/-- The limits, in tenths of the stored step. -/
def limits : List ℕ := [4, 10, 18, 30, 47, 70, 103, 150, 216, 310]

/-- The table for the difference `g` and the stored step `s`. -/
def context (s g : ℕ) : ℕ := if g = 0 then 0 else 1 + limits.countP fun T => s * T ≤ 10 * g

/-- **There are twelve tables.** -/
theorem context_lt (s g : ℕ) : context s g < 12 := by
  unfold context
  split_ifs
  · norm_num
  · have : limits.countP (fun T => decide (s * T ≤ 10 * g)) ≤ limits.length := List.countP_le_length
    have h : limits.length = 10 := rfl
    omega

theorem context_eq_zero_iff (s g : ℕ) : context s g = 0 ↔ g = 0 := by
  unfold context; split_ifs with h <;> simp [h]

theorem context_mono (s : ℕ) : Monotone (context s) := by
  intro g g' h
  unfold context
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · omega
  · refine Nat.add_le_add_left (List.countP_mono_left fun T _ hT => ?_) 1
    simp only [decide_eq_true_eq] at hT ⊢
    omega

/-- The two largest tables are reached: with the finest step every limit can be passed. -/
theorem context_reaches : context 1 31 = 11 ∧ context 1 0 = 0 := by decide

end Geodesy.Elevation.Neighbours
