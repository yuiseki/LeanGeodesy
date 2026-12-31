import LeanGeodesy.Projection.RhumbVsGreatCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The rhumb-line formulas of map libraries

Bearing, distance and destination along a rhumb line, as map libraries compute them from two
latitudes and the difference in longitude, agree with the rhumb line of `Projection.Rhumb`.

* `rhumbLon_rhumbBearing`: the rhumb line that leaves at the computed bearing arrives.
* `rhumbDelta_eq_curveLength`: **the computed distance is the length of that rhumb line.**
* `rhumbDelta_parallel`: along a parallel it is the length of the parallel.
* `rhumbDelta_comm`: it is the same in both directions, which covers the ways to the south.
* `rhumbDest_on_line`: the computed destination lies on the rhumb line.

The longitude is an unwrapped number, and the poles are excluded. Programs switch to the formula for a
parallel already when the two latitudes are nearly equal; here they do so when they are equal.
-/

namespace Geodesy.Projection

open Real

/-- The factor by which Mercator's chart is shrunk between two latitudes. -/
noncomputable def rhumbStretch (φ₁ φ₂ : ℝ) : ℝ :=
  if mercatorY φ₂ - mercatorY φ₁ = 0 then cos φ₁ else (φ₂ - φ₁) / (mercatorY φ₂ - mercatorY φ₁)

/-- The bearing of the rhumb line, for the difference in longitude `d`. -/
noncomputable def rhumbBearing (φ₁ φ₂ d : ℝ) : ℝ := Complex.arg ⟨mercatorY φ₂ - mercatorY φ₁, d⟩

/-- The rhumb-line distance on the unit sphere. -/
noncomputable def rhumbDelta (φ₁ φ₂ d : ℝ) : ℝ :=
  √((φ₂ - φ₁) ^ 2 + rhumbStretch φ₁ φ₂ ^ 2 * d ^ 2)

/-- The latitude after the angle `δ` at bearing `α`. -/
noncomputable def rhumbDestLat (φ₁ α δ : ℝ) : ℝ := φ₁ + δ * cos α

/-- The longitude after the angle `δ` at bearing `α`. -/
noncomputable def rhumbDestLon (lam₁ φ₁ α δ : ℝ) : ℝ :=
  lam₁ + δ * sin α / rhumbStretch φ₁ (rhumbDestLat φ₁ α δ)

variable {R φ₁ φ₂ : ℝ}

section North

variable (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2)) (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (h : φ₁ < φ₂)
include h₁ h₂ h

theorem mercatorY_sub_pos : 0 < mercatorY φ₂ - mercatorY φ₁ :=
  sub_pos.mpr (mercatorY_strictMonoOn h₁ h₂ h)

theorem rhumbBearing_mem (d : ℝ) : rhumbBearing φ₁ φ₂ d ∈ Set.Ioo (-(π / 2)) (π / 2) :=
  abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (mercatorY_sub_pos h₁ h₂ h)))

/-- **The rhumb line that leaves at the computed bearing arrives.** -/
theorem rhumbLon_rhumbBearing (lam₁ lam₂ : ℝ) :
    rhumbLon lam₁ φ₁ (rhumbBearing φ₁ φ₂ (lam₂ - lam₁)) φ₂ = lam₂ := by
  have := (mercatorY_sub_pos h₁ h₂ h).ne'
  rw [rhumbLon, rhumbBearing, Complex.tan_arg]
  field_simp
  ring

/-- **The computed distance is the length of the rhumb line.** -/
theorem rhumbDelta_eq_curveLength (hR : 0 < R) (lam₁ d : ℝ) :
    R * rhumbDelta φ₁ φ₂ d = curveLength
      (fun φ => spherePoint R φ (rhumbLon lam₁ φ₁ (rhumbBearing φ₁ φ₂ d) φ)) φ₁ φ₂ := by
  have hy := mercatorY_sub_pos h₁ h₂ h
  have hα := rhumbBearing_mem h₁ h₂ h d
  rw [rhumb_curveLength hR lam₁ hα h₁ h₂]
  have hc := cos_pos_of_mem_Ioo hα
  have hm := Complex.norm_mul_cos_arg ⟨mercatorY φ₂ - mercatorY φ₁, d⟩
  change _ * cos (rhumbBearing φ₁ φ₂ d) = mercatorY φ₂ - mercatorY φ₁ at hm
  have hn : ‖(⟨mercatorY φ₂ - mercatorY φ₁, d⟩ : ℂ)‖ ^ 2 =
      (mercatorY φ₂ - mercatorY φ₁) ^ 2 + d ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set N := ‖(⟨mercatorY φ₂ - mercatorY φ₁, d⟩ : ℂ)‖
  set y := mercatorY φ₂ - mercatorY φ₁ with hyd
  have hN : 0 ≤ N := norm_nonneg _
  have e : rhumbDelta φ₁ φ₂ d = (φ₂ - φ₁) * N / y := by
    rw [rhumbDelta, rhumbStretch, ← hyd, ite_eq_right hy.ne',
      show (φ₂ - φ₁) ^ 2 + ((φ₂ - φ₁) / y) ^ 2 * d ^ 2 = ((φ₂ - φ₁) * N / y) ^ 2 by
        rw [div_pow, div_pow, mul_pow, hn]; field_simp]
    exact sqrt_sq (div_nonneg (mul_nonneg (sub_pos.mpr h).le hN) hy.le)
  have hN0 : N ≠ 0 := by rintro h0; rw [h0, zero_mul] at hm; exact hy.ne hm
  rw [e, ← hm]
  field_simp

end North

/-- **The same distance in both directions.** -/
theorem rhumbDelta_comm (d : ℝ) (h : φ₁ ≠ φ₂) (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) : rhumbDelta φ₂ φ₁ (-d) = rhumbDelta φ₁ φ₂ d := by
  have hne : mercatorY φ₂ - mercatorY φ₁ ≠ 0 := fun h0 =>
    h (mercatorY_strictMonoOn.injOn h₁ h₂ (sub_eq_zero.mp h0).symm)
  have hne' : mercatorY φ₁ - mercatorY φ₂ ≠ 0 := fun h0 => hne (by linarith)
  rw [rhumbDelta, rhumbDelta, rhumbStretch, rhumbStretch, ite_eq_right hne, ite_eq_right hne',
    ← neg_sub φ₂ φ₁, ← neg_sub (mercatorY φ₂), neg_div_neg_eq]
  congr 1; ring

/-- **Along a parallel the computed distance is the length of the parallel.** -/
theorem rhumbDelta_parallel (hR : 0 < R) {φ : ℝ} (hc : 0 < cos φ) {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    R * rhumbDelta φ φ (lam₂ - lam₁) = curveLength (fun lam => spherePoint R φ lam) lam₁ lam₂ := by
  have hd : ∀ lam, HasDerivAt (fun lam => spherePoint R φ lam) (parallelTangent R φ lam) lam := by
    intro lam
    unfold spherePoint parallelTangent
    refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const _ _)
    · convert (hasDerivAt_cos lam).const_mul (R * cos φ) using 1; ring
    · exact (hasDerivAt_sin lam).const_mul (R * cos φ)
  have hp := mul_pos hR hc
  have hn : ∀ lam, ‖deriv (fun lam => spherePoint R φ lam) lam‖ = R * cos φ := fun lam => by
    rw [(hd lam).deriv, ← sqrt_sq (norm_nonneg _), norm_parallelTangent_sq, sqrt_sq hp.le]
  simp only [curveLength, hn, intervalIntegral.integral_const, smul_eq_mul]
  rw [rhumbDelta, rhumbStretch, ite_eq_left (sub_self _), sub_self,
    show (0 : ℝ) ^ 2 + cos φ ^ 2 * (lam₂ - lam₁) ^ 2 = (cos φ * (lam₂ - lam₁)) ^ 2 by ring,
    sqrt_sq (mul_nonneg hc.le (sub_nonneg.mpr h))]
  ring

/-- **The computed destination lies on the rhumb line**, for every bearing but due east and west. -/
theorem rhumbDest_on_line {α δ : ℝ} (lam₁ : ℝ) (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : rhumbDestLat φ₁ α δ ∈ Set.Ioo (-(π / 2)) (π / 2)) (hα : cos α ≠ 0) :
    rhumbDestLon lam₁ φ₁ α δ = rhumbLon lam₁ φ₁ α (rhumbDestLat φ₁ α δ) := by
  by_cases hδ : δ = 0
  · simp [rhumbDestLon, rhumbLon, rhumbDestLat, hδ]
  have hne : mercatorY (rhumbDestLat φ₁ α δ) - mercatorY φ₁ ≠ 0 := fun h0 => by
    have := mercatorY_strictMonoOn.injOn h₂ h₁ (sub_eq_zero.mp h0)
    rw [rhumbDestLat] at this
    exact mul_ne_zero hδ hα (by linarith)
  rw [rhumbDestLon, rhumbLon, rhumbStretch, ite_eq_right hne, tan_eq_sin_div_cos,
    show rhumbDestLat φ₁ α δ - φ₁ = δ * cos α by rw [rhumbDestLat]; ring]
  field_simp

end Geodesy.Projection
