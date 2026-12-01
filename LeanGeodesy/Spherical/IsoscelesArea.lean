import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Analytic area function for an isosceles spherical triangle

The geometric area identification is developed separately. This module records
calculus facts for the candidate function used by that identity.
-/

namespace Geodesy.Spherical

open Real

/-- The analytic sector-area function, parametrized by `0 < q < 1`. -/
noncomputable def isoscelesAreaFunction (q t : ℝ) : ℝ :=
  2 * Real.arctan (q * Real.sin t / (1 + q * Real.cos t))

/-- The analytic sector-area function vanishes at the first endpoint. -/
theorem isoscelesAreaFunction_zero (q : ℝ) : isoscelesAreaFunction q 0 = 0 := by
  simp [isoscelesAreaFunction]

/-- The analytic sector-area function vanishes at the other endpoint. -/
theorem isoscelesAreaFunction_pi (q : ℝ) :
    isoscelesAreaFunction q Real.pi = 0 := by
  simp [isoscelesAreaFunction]

theorem isoscelesAreaFunction_nonneg {q t : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (ht : t ∈ Set.Icc 0 Real.pi) : 0 ≤ isoscelesAreaFunction q t := by
  unfold isoscelesAreaFunction
  apply mul_nonneg (by norm_num)
  apply Real.arctan_nonneg.mpr
  apply div_nonneg
  · exact mul_nonneg hq.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  · nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]

private theorem isoscelesArea_denominator_pos {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    0 < 1 + q * Real.cos t := by
  nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]

/-- First derivative of the analytic sector-area function. -/
theorem hasDerivAt_isoscelesAreaFunction {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (isoscelesAreaFunction q)
      (2 * q * (Real.cos t + q) / (1 + 2 * q * Real.cos t + q ^ 2)) t := by
  have hden : 1 + q * Real.cos t ≠ 0 :=
    (isoscelesArea_denominator_pos hq hq1).ne'
  have hnum : HasDerivAt (fun x : ℝ => q * Real.sin x) (q * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul q
  have hden' : HasDerivAt (fun x : ℝ => 1 + q * Real.cos x) (-q * Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).const_mul q |>.const_add 1 using 1
    ring_nf
  have hg := hnum.div hden' hden
  have hf := (Real.hasDerivAt_arctan _).comp t hg
  have hf := hf.const_mul 2
  have hD : 1 + 2 * q * Real.cos t + q ^ 2 =
      (1 + q * Real.cos t) ^ 2 + q ^ 2 * Real.sin t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hDpos : 0 < 1 + 2 * q * Real.cos t + q ^ 2 := by
    rw [hD]
    positivity
  convert hf using 1
  · funext x
    rfl
  · dsimp
    field_simp [hden, hDpos.ne']
    nlinarith [Real.sin_sq_add_cos_sq t]

private noncomputable def isoscelesAreaDerivative (q t : ℝ) : ℝ :=
  2 * q * (Real.cos t + q) / (1 + 2 * q * Real.cos t + q ^ 2)

/-- The derivative of the first-derivative expression, stated as the second
derivative of the analytic area function. -/
theorem hasDerivAt_deriv_isoscelesAreaFunction {q t : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun x => deriv (isoscelesAreaFunction q) x)
      (-2 * q * (1 - q ^ 2) * Real.sin t /
        (1 + 2 * q * Real.cos t + q ^ 2) ^ 2) t := by
  have hDpos := isoscelesArea_denominator_pos (t := t) hq hq1
  have hD : 0 < 1 + 2 * q * Real.cos t + q ^ 2 := by
    have hsq : 1 + 2 * q * Real.cos t + q ^ 2 =
        (1 + q * Real.cos t) ^ 2 + q ^ 2 * Real.sin t ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [hsq]
    positivity
  have hnum : HasDerivAt (fun x : ℝ => 2 * q * (Real.cos x + q))
      (-2 * q * Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).const_add q |>.const_mul (2 * q) using 1
    · funext x
      ring
    · simp [mul_assoc]
  have hden : HasDerivAt (fun x : ℝ => 1 + 2 * q * Real.cos x + q ^ 2)
      (-2 * q * Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).const_mul (2 * q) |>.const_add (1 + q ^ 2)
      using 1
    · funext x
      ring
    · simp [mul_assoc]
  have hquot := hnum.div hden hD.ne'
  have hderiv : ∀ x, deriv (isoscelesAreaFunction q) x = isoscelesAreaDerivative q x := by
    intro x
    exact (hasDerivAt_isoscelesAreaFunction hq hq1).deriv
  have hquot' : HasDerivAt (fun x => deriv (isoscelesAreaFunction q) x)
      ((-2 * q * Real.sin t * (1 + 2 * q * Real.cos t + q ^ 2) -
        2 * q * (Real.cos t + q) * (-2 * q * Real.sin t)) /
        (1 + 2 * q * Real.cos t + q ^ 2) ^ 2) t := by
    convert hquot using 1
    · funext x
      exact hderiv x
  convert hquot' using 1
  field_simp [hD.ne']
  ring

/-- Pointwise first derivative formula. -/
theorem deriv_isoscelesAreaFunction {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    deriv (isoscelesAreaFunction q) t = isoscelesAreaDerivative q t :=
  (hasDerivAt_isoscelesAreaFunction hq hq1).deriv

/-- Pointwise second derivative formula. -/
theorem deriv_deriv_isoscelesAreaFunction {q t : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    deriv (deriv (isoscelesAreaFunction q)) t =
      -2 * q * (1 - q ^ 2) * Real.sin t /
        (1 + 2 * q * Real.cos t + q ^ 2) ^ 2 := by
  exact (hasDerivAt_deriv_isoscelesAreaFunction hq hq1).deriv

/-- The analytic isosceles area function is concave on `[0, π]`. -/
theorem concaveOn_isoscelesAreaFunction {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ConcaveOn ℝ (Set.Icc 0 Real.pi) (isoscelesAreaFunction q) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc 0 Real.pi)
  · intro x _
    exact (hasDerivAt_isoscelesAreaFunction hq hq1).continuousAt.continuousWithinAt
  · intro x _
    exact (hasDerivAt_isoscelesAreaFunction hq hq1).differentiableAt.differentiableWithinAt
  · intro x _
    exact (hasDerivAt_deriv_isoscelesAreaFunction hq hq1).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv (isoscelesAreaFunction q)) x ≤ 0
    rw [deriv_deriv_isoscelesAreaFunction hq hq1]
    have hx' : x ∈ Set.Icc 0 Real.pi := interior_subset hx
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2
    have hq2 : q ^ 2 < 1 := by nlinarith [sq_nonneg (1 - q)]
    have hcoef : 0 ≤ 2 * q * (1 - q ^ 2) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)

/-- Jensen's inequality for three angles with total `2π`. -/
theorem isoscelesAreaFunction_three_angle_jensen {q t₁ t₂ t₃ : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (ht₁ : t₁ ∈ Set.Icc 0 Real.pi) (ht₂ : t₂ ∈ Set.Icc 0 Real.pi)
    (ht₃ : t₃ ∈ Set.Icc 0 Real.pi)
    (hsum : t₁ + t₂ + t₃ = 2 * Real.pi) :
    isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ +
      isoscelesAreaFunction q t₃ ≤
        3 * isoscelesAreaFunction q (2 * Real.pi / 3) := by
  let p : Fin 3 → ℝ := ![t₁, t₂, t₃]
  let w : Fin 3 → ℝ := fun _ => (1 / 3 : ℝ)
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by simp [w]
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w]
  have hp : ∀ i ∈ Finset.univ, p i ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro i _
    fin_cases i
    · simpa [p] using ht₁
    · simpa [p] using ht₂
    · simpa [p] using ht₃
  have hj := (concaveOn_isoscelesAreaFunction hq hq1).le_map_sum hw hw_sum hp
  have hp_sum : ∑ i ∈ Finset.univ, w i • p i = 2 * Real.pi / 3 := by
    simp [w, p, Fin.sum_univ_three]
    nlinarith [hsum]
  have hf_sum : ∑ i ∈ Finset.univ, w i • isoscelesAreaFunction q (p i) =
      (isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ +
        isoscelesAreaFunction q t₃) / 3 := by
    simp [w, p, Fin.sum_univ_three]
    ring
  rw [hp_sum, hf_sum] at hj
  linarith

end Geodesy.Spherical
