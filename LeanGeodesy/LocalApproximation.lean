import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# How flat is a local world? Curvature drop and arc errors on a sphere

A local simulation world often uses a flat tangent plane (ENU) in place of
the curved surface. On a sphere of radius `R`, a ground point at arc length
`d` from the frame origin along a great circle has tangent-frame coordinates
`(R sin(d/R), R cos(d/R) − R)`: it lies below the tangent plane by the
**curvature drop** `R (1 − cos(d/R))` (`drop`) and its horizontal offset is
`R sin(d/R)`, not `d`.

* `0 ≤ drop R d ≤ d² / (2R)` (`drop_nonneg`, `drop_le`), and for `|d| ≤ R`
  `drop R d ≥ d²/(2R) − (5/96) d⁴/R³` (`le_drop`): the drop is `d²/(2R)` to
  fourth order.
* The horizontal offset is shorter than the arc, by less than `d³/(6R²)`
  (`horizontal_lt`, `sub_cube_lt_horizontal`).
* The chord `2R sin(d/(2R))` is shorter than the arc by less than
  `d³/(24R²)` (`chord_lt`, `arc_sub_chord_lt`).
* Numerically, with `R = 6 371 000` m and `d = 10 000` m the drop lies between
  `7.84` m and `7.85` m (`drop_10km`): a 10 km flat world misplaces the ground
  at its edge by almost 8 m vertically. Whether that matters is a modelling
  decision about the task, not a fact these bounds decide.

The sphere is a model; on the ellipsoid the drop varies with azimuth through
the normal curvature (`Curvature.lean`). These bounds quantify one
approximation; they do not say that a flat world transfers to the real one.
-/

namespace Geodesy.LocalApprox

open Real

/-- The curvature drop below the tangent plane at arc length `d`. -/
noncomputable def drop (R d : ℝ) : ℝ := R * (1 - cos (d / R))

theorem drop_nonneg {R : ℝ} (hR : 0 ≤ R) (d : ℝ) : 0 ≤ drop R d :=
  mul_nonneg hR (by linarith [cos_le_one (d / R)])

/-- **The drop is at most `d²/(2R)`.** -/
theorem drop_le {R : ℝ} (hR : 0 < R) (d : ℝ) : drop R d ≤ d ^ 2 / (2 * R) := by
  have h := one_sub_sq_div_two_le_cos (x := d / R)
  rw [drop, div_pow] at *
  have : R * (1 - cos (d / R)) ≤ R * (d ^ 2 / R ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hR.le
  refine this.trans_eq ?_
  field_simp

/-- **The drop is `d²/(2R)` up to fourth order.** -/
theorem le_drop {R : ℝ} (hR : 0 < R) {d : ℝ} (hd : |d| ≤ R) :
    d ^ 2 / (2 * R) - 5 / 96 * d ^ 4 / R ^ 3 ≤ drop R d := by
  have hx : |d / R| ≤ 1 := by rw [abs_div, abs_of_pos hR]; exact (div_le_one hR).mpr hd
  have h := cos_bound hx
  have h4 : |d / R| ^ 4 = d ^ 4 / R ^ 4 := by rw [pow_abs, div_pow, abs_of_nonneg (by positivity)]
  rw [h4] at h
  have h'' : 1 - cos (d / R) ≥ (d / R) ^ 2 / 2 - d ^ 4 / R ^ 4 * (5 / 96) := by linarith [(abs_le.mp h).2]
  rw [drop]
  have := mul_le_mul_of_nonneg_left h'' hR.le
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- **The horizontal offset is shorter than the arc.** -/
theorem horizontal_lt {R d : ℝ} (hR : 0 < R) (hd : 0 < d) : R * sin (d / R) < d := by
  have := sin_lt (div_pos hd hR)
  calc R * sin (d / R) < R * (d / R) := mul_lt_mul_of_pos_left this hR
    _ = d := by field_simp

/-- **…by less than `d³/(6R²)`.** -/
theorem sub_cube_lt_horizontal {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    d - d ^ 3 / (6 * R ^ 2) < R * sin (d / R) := by
  have := sin_gt_sub_cube (div_pos hd hR)
  calc d - d ^ 3 / (6 * R ^ 2) = R * (d / R - (d / R) ^ 3 / 6) := by field_simp
    _ < R * sin (d / R) := mul_lt_mul_of_pos_left this hR

/-- **The chord is shorter than the arc.** -/
theorem chord_lt {R d : ℝ} (hR : 0 < R) (hd : 0 < d) : 2 * R * sin (d / (2 * R)) < d := by
  have h2 := sin_lt (div_pos hd (by positivity : (0 : ℝ) < 2 * R))
  calc 2 * R * sin (d / (2 * R)) < 2 * R * (d / (2 * R)) := mul_lt_mul_of_pos_left h2 (by positivity)
    _ = d := by field_simp

/-- **…by less than `d³/(24R²)`.** -/
theorem arc_sub_chord_lt {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    d - 2 * R * sin (d / (2 * R)) < d ^ 3 / (24 * R ^ 2) := by
  have := sin_gt_sub_cube (div_pos hd (by positivity : (0 : ℝ) < 2 * R))
  have h := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 2 * R)
  have e : 2 * R * (d / (2 * R) - (d / (2 * R)) ^ 3 / 6) = d - d ^ 3 / (24 * R ^ 2) := by
    field_simp; ring
  linarith

/-- **A 10 km flat world drops about 7.85 m at its edge** (`R = 6 371 000` m). -/
theorem drop_10km : 7.84 ≤ drop 6371000 10000 ∧ drop 6371000 10000 ≤ 7.85 := by
  constructor
  · refine le_trans ?_ (le_drop (by norm_num) (by norm_num [abs_of_pos]))
    norm_num
  · refine (drop_le (by norm_num) _).trans ?_
    norm_num

end Geodesy.LocalApprox
