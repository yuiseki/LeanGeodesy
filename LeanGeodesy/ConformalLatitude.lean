import LeanGeodesy.AuthalicLatitude
import LeanGeodesy.Projection.Mercator

/-!
# The conformal and the isometric latitude

Conformal projections of the ellipsoid (Transverse Mercator, Polar Stereographic, and the true
Mercator) start from the isometric latitude

  `ψ = arsinh (tan φ) - e artanh (e sin φ)`

and the conformal latitude `χ` with `tan χ = sinh ψ` (Karney, *Transverse Mercator with an
accuracy of a few nanometers*, 2011, equations 7 to 9 and 19 to 21).

* `mercatorY_eq_half_log_sin`: Web Mercator's height from the sine alone.
* `hasDerivAt_isometricLat`: `dψ/dφ = M / (N cos φ)`, so `(λ, ψ)` is a conformal chart.
* `isometricLat_bijOn`: every height belongs to one latitude.
* `conformalTan_eq`: the formula used in programs, with square roots and `sinh`, is `tan χ`.
* `hasDerivAt_conformalTan`: its derivative, which makes the usual iteration Newton's method
  (`conformal_newton_step`).
-/

open Real Set Geodesy.Projection

namespace Geodesy

/-- **Web Mercator without the tangent**: `y = ½ ln ((1 + sin φ) / (1 - sin φ))`. -/
theorem mercatorY_eq_half_log_sin {φ : ℝ} (h : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    mercatorY φ = 1 / 2 * log ((1 + sin φ) / (1 - sin φ)) := by
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo h
  have hs : sin φ ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sin_sq_add_cos_sq φ, neg_one_le_sin φ, sin_le_one φ]
  rw [← artanh_eq_half_log ⟨hs.1.le, hs.2.le⟩, mercatorY, ← arsinh_sinh (artanh (sin φ)),
    sinh_artanh hs, ← cos_sq', sqrt_sq hc.le, tan_eq_sin_div_cos]

namespace ReferenceEllipsoid

variable (E : ReferenceEllipsoid)

/-- The isometric latitude. -/
noncomputable def isometricLat (φ : ℝ) : ℝ := mercatorY φ - √E.e2 * artanh (√E.e2 * sin φ)

theorem ecc_mul_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : √E.e2 * s ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one, mul_pow, sq_sqrt E.e2_nonneg]
  linarith [E.one_sub_e2_sq_pos hs]

theorem isometricLat_of_sphere (h : E.e2 = 0) (φ : ℝ) : E.isometricLat φ = mercatorY φ := by
  simp [isometricLat, h]

/-- The derivative in closed form. -/
theorem hasDerivAt_isometricLat' {φ : ℝ} (hc : 0 < cos φ) :
    HasDerivAt E.isometricLat ((1 - E.e2) / ((1 - E.e2 * sin φ ^ 2) * cos φ)) φ := by
  have hw := E.one_sub_e2_sin_sq_pos φ
  have hsq : √E.e2 * √E.e2 = E.e2 := mul_self_sqrt E.e2_nonneg
  have h := (hasDerivAt_mercatorY hc).sub
    (((hasDerivAt_artanh' (E.ecc_mul_mem (sin_mem φ))).comp φ
      ((hasDerivAt_sin φ).const_mul √E.e2)).const_mul √E.e2)
  refine h.congr_deriv ?_
  rw [mul_pow, sq_sqrt E.e2_nonneg,
    show √E.e2 * (1 / (1 - E.e2 * sin φ ^ 2) * (√E.e2 * cos φ)) =
      (√E.e2 * √E.e2) * cos φ / (1 - E.e2 * sin φ ^ 2) by ring, hsq]
  field_simp
  linear_combination E.e2 * (sin_sq_add_cos_sq φ) * (-1)

/-- **`(λ, ψ)` is conformal**: a small step north is as long in the chart, relative to the ground,
as a small step east. -/
theorem hasDerivAt_isometricLat {φ : ℝ} (hc : 0 < cos φ) :
    HasDerivAt E.isometricLat (E.meridianRadius φ / (E.primeVerticalRadius φ * cos φ)) φ := by
  refine (E.hasDerivAt_isometricLat' hc).congr_deriv ?_
  have hw := E.one_sub_e2_sin_sq_pos φ
  have h0 := (sqrt_pos.2 hw).ne'
  have ha := E.a_pos.ne'
  rw [meridianRadius, primeVerticalRadius, W2]
  field_simp

theorem isometricLat_strictMonoOn : StrictMonoOn E.isometricLat (Ioo (-(π / 2)) (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun φ hφ =>
    (E.hasDerivAt_isometricLat (cos_pos_of_mem_Ioo hφ)).continuousAt.continuousWithinAt)
    fun φ hφ => ?_
  have hc := cos_pos_of_mem_Ioo (interior_subset hφ)
  rw [(E.hasDerivAt_isometricLat hc).deriv]
  exact div_pos (E.meridianRadius_pos φ) (mul_pos (E.primeVerticalRadius_pos φ) hc)

/-- The correction for the flattening is bounded. -/
theorem abs_isometricLat_sub_le (φ : ℝ) :
    |E.isometricLat φ - mercatorY φ| ≤ √E.e2 * artanh √E.e2 := by
  have h1 := E.ecc_mul_mem (sin_mem φ)
  have he : √E.e2 ∈ Ioo (-1 : ℝ) 1 := by
    simpa using E.ecc_mul_mem (s := 1) (by norm_num)
  have h2 : artanh (√E.e2 * sin φ) ≤ artanh √E.e2 :=
    artanh_le_artanh h1.1 he.2 (mul_le_of_le_one_right (sqrt_nonneg _) (sin_le_one φ))
  have h3 : artanh (-√E.e2) ≤ artanh (√E.e2 * sin φ) :=
    artanh_le_artanh (by linarith [he.2]) h1.2
      (by nlinarith [sqrt_nonneg E.e2, neg_one_le_sin φ])
  have h4 : artanh (-√E.e2) = -artanh √E.e2 := by
    rw [artanh, artanh, ← log_inv, ← sqrt_inv, inv_div]
    congr 2
    ring
  rw [h4] at h3
  rw [isometricLat, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨h3, h2⟩) (sqrt_nonneg _)

/-- **Every height belongs to exactly one latitude.** -/
theorem isometricLat_bijOn : BijOn E.isometricLat (Ioo (-(π / 2)) (π / 2)) univ := by
  refine ⟨fun _ _ => mem_univ _, E.isometricLat_strictMonoOn.injOn, fun y _ => ?_⟩
  set B := √E.e2 * artanh √E.e2
  have h1 := abs_le.1 (E.abs_isometricLat_sub_le (gd (y - B)))
  have h2 := abs_le.1 (E.abs_isometricLat_sub_le (gd (y + B)))
  rw [mercatorY_gd] at h1 h2
  have hB : 0 ≤ B := (abs_nonneg _).trans (E.abs_isometricLat_sub_le 0)
  have hle : gd (y - B) ≤ gd (y + B) :=
    arctan_strictMono.monotone (sinh_strictMono.monotone (by linarith))
  have hsub : Icc (gd (y - B)) (gd (y + B)) ⊆ Ioo (-(π / 2)) (π / 2) := fun x hx =>
    ⟨(gd_mem _).1.trans_le hx.1, hx.2.trans_lt (gd_mem _).2⟩
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc hle (f := E.isometricLat)
    (fun x hx => (E.hasDerivAt_isometricLat
      (cos_pos_of_mem_Ioo (hsub hx))).continuousAt.continuousWithinAt)
    (show y ∈ Icc _ _ from ⟨by linarith [h1.2], by linarith [h2.1]⟩)
  exact ⟨x, hsub hx, e⟩

/-- The tangent of the conformal latitude from that of the latitude, as programs compute it. -/
noncomputable def conformalTan (τ : ℝ) : ℝ :=
  let σ := sinh (√E.e2 * artanh (√E.e2 * τ / √(1 + τ ^ 2)))
  τ * √(1 + σ ^ 2) - σ * √(1 + τ ^ 2)

/-- **The computed tangent is `sinh ψ`.** -/
theorem conformalTan_eq (τ : ℝ) : E.conformalTan τ = sinh (E.isometricLat (arctan τ)) := by
  have h1 : √E.e2 * τ / √(1 + τ ^ 2) = √E.e2 * sin (arctan τ) := by rw [sin_arctan]; ring
  have h2 : ∀ x : ℝ, √(1 + sinh x ^ 2) = cosh x := fun x => by
    rw [← cosh_sq', sqrt_sq (cosh_pos x).le]
  rw [conformalTan, isometricLat, sinh_sub, mercatorY, tan_arctan, sinh_arsinh, cosh_arsinh, h1]
  simp only [h2]
  ring

/-- **The derivative of the conformal tangent** (Karney's equation 21 rests on it). -/
theorem hasDerivAt_conformalTan (τ : ℝ) :
    HasDerivAt E.conformalTan (√(1 + E.conformalTan τ ^ 2) *
      ((1 - E.e2) * √(1 + τ ^ 2) / (1 + (1 - E.e2) * τ ^ 2))) τ := by
  have hfun : E.conformalTan = fun τ => sinh (E.isometricLat (arctan τ)) :=
    funext E.conformalTan_eq
  have hc := cos_arctan_pos τ
  have h := ((hasDerivAt_sinh _).comp _ (E.hasDerivAt_isometricLat' hc)).comp τ (hasDerivAt_arctan τ)
  rw [hfun]
  refine h.congr_deriv ?_
  have hp : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have hq : 0 < 1 + (1 - E.e2) * τ ^ 2 := by
    have := E.one_sub_e2_pos
    positivity
  have hr := sq_sqrt hp.le
  have hr0 := (sqrt_pos.2 hp).ne'
  have hw := E.one_sub_e2_sin_sq_pos (arctan τ)
  have hs2 : 1 - E.e2 * sin (arctan τ) ^ 2 = (1 + (1 - E.e2) * τ ^ 2) / (1 + τ ^ 2) := by
    rw [sin_arctan, div_pow, hr]
    field_simp
    ring
  rw [← cosh_sq', sqrt_sq (cosh_pos _).le, hs2, cos_arctan]
  field_simp

/-- **Going back is Newton's method** on the conformal tangent. -/
theorem conformal_newton_step (T τ : ℝ) :
    (T - E.conformalTan τ) / √(1 + E.conformalTan τ ^ 2) *
        (1 + (1 - E.e2) * τ ^ 2) / ((1 - E.e2) * √(1 + τ ^ 2)) =
      (T - E.conformalTan τ) / deriv E.conformalTan τ := by
  rw [(E.hasDerivAt_conformalTan τ).deriv]
  have h1 := E.one_sub_e2_pos
  have h2 : 0 < 1 + (1 - E.e2) * τ ^ 2 := by positivity
  have h3 : 0 < √(1 + E.conformalTan τ ^ 2) := by positivity
  have h4 : 0 < √(1 + τ ^ 2) := by positivity
  field_simp

end ReferenceEllipsoid

end Geodesy
