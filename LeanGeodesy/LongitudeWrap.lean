import LeanGeodesy.GeodeticLongitude
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Bringing a longitude into `[-180, 180)`

Programs write `r = fmod (d + 180, 360)`, add `360` if `r < 0`, and subtract `180`. `fmod` cuts the quotient toward
zero, so that its result has the sign of the dividend.

* `wrapLon_mem`, `ofDegrees_wrapLon`: **the result is in `[-180, 180)` and is the same longitude**;
* `eq_wrapLon`: it is the only such number, `wrapLon_of_mem`: numbers in the range stay.

The other convention, `(-180, 180]`, is `GeodeticLongitude.toDegrees`; the two differ at the antimeridian only.
Real numbers, not floating point.
-/

namespace Geodesy.LongitudeWrap

open GeodeticLongitude

/-- The quotient of `x` by `y`, cut toward zero. -/
noncomputable def truncQuot (x y : ℝ) : ℤ := if 0 ≤ x / y then ⌊x / y⌋ else ⌈x / y⌉

/-- The remainder with the sign of `x`, as the function `fmod` of C. -/
noncomputable def fmod (x y : ℝ) : ℝ := x - y * truncQuot x y

/-- The function that programs use. -/
noncomputable def wrapLon (d : ℝ) : ℝ :=
  (if fmod (d + 180) 360 < 0 then fmod (d + 180) 360 + 360 else fmod (d + 180) 360) - 180

theorem abs_fmod_lt (x : ℝ) {y : ℝ} (hy : 0 < y) : |fmod x y| < y := by
  have e : x = y * (x / y) := by field_simp
  unfold fmod truncQuot
  rw [abs_lt]
  split_ifs with h
  · have h1 := Int.floor_le (x / y)
    have h2 := Int.lt_floor_add_one (x / y)
    constructor <;> nlinarith
  · have h1 := Int.le_ceil (x / y)
    have h2 := Int.ceil_lt_add_one (x / y)
    constructor <;> nlinarith

/-- **The result is in `[-180, 180)`.** -/
theorem wrapLon_mem (d : ℝ) : wrapLon d ∈ Set.Ico (-180 : ℝ) 180 := by
  have h := abs_lt.mp (abs_fmod_lt (d + 180) (show (0 : ℝ) < 360 by norm_num))
  unfold wrapLon
  split_ifs with h0
  · constructor <;> linarith
  · constructor <;> linarith

/-- It differs from the input by whole turns. -/
theorem exists_wrapLon_eq (d : ℝ) : ∃ n : ℤ, wrapLon d = d + 360 * n := by
  unfold wrapLon fmod
  split_ifs
  · exact ⟨1 - truncQuot (d + 180) 360, by push_cast; ring⟩
  · exact ⟨-truncQuot (d + 180) 360, by push_cast; ring⟩

/-- **The result is the same longitude.** -/
theorem ofDegrees_wrapLon (d : ℝ) : ofDegrees (wrapLon d) = ofDegrees d := by
  obtain ⟨n, hn⟩ := exists_wrapLon_eq d
  rw [hn, ofDegrees, ofDegrees, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨n, by unfold degToRad; ring⟩

/-- **It is the only number in the range that differs from the input by whole turns.** -/
theorem eq_wrapLon {d x : ℝ} (hx : x ∈ Set.Ico (-180 : ℝ) 180) {n : ℤ} (h : x = d + 360 * n) : x = wrapLon d := by
  obtain ⟨k, hk⟩ := exists_wrapLon_eq d
  have hw := wrapLon_mem d
  have h1 : ((n - k : ℤ) : ℝ) < 1 := by push_cast; linarith [hx.2, hw.1]
  have h2 : (-1 : ℝ) < ((n - k : ℤ) : ℝ) := by push_cast; linarith [hx.1, hw.2]
  have h3 : n - k < 1 := by exact_mod_cast h1
  have h4 : -1 < n - k := by exact_mod_cast h2
  rw [h, hk, show n = k by omega]

/-- Numbers in the range stay. -/
theorem wrapLon_of_mem {d : ℝ} (h : d ∈ Set.Ico (-180 : ℝ) 180) : wrapLon d = d :=
  (eq_wrapLon (n := 0) h (by simp)).symm

end Geodesy.LongitudeWrap
