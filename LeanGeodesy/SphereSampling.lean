import LeanGeodesy.LocalFrame
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sampling points on the sphere

On the unit sphere the area element in latitude–longitude coordinates is
`cos φ dφ dλ` (`areaElement_eq` with `M = N = 1`), so the latitude of an
area-uniform point has density `cos φ / 2` on `[−π/2, π/2]`.

* `capFraction`: the share of the area north of latitude `φ₀` is
  `∫_{φ₀}^{π/2} cos / ∫_{−π/2}^{π/2} cos = (1 − sin φ₀)/2` (Archimedes).
* **Uniform latitude is biased toward the poles**: drawing the latitude
  uniformly in `[−π/2, π/2]` puts probability `(π/2 − φ₀)/π` north of `φ₀`;
  for `φ₀ = π/3` that is `1/6`, while the area share is `(2 − √3)/4 ≈ 0.067`
  (`uniform_latitude_biased`).
* **Inverse transform sampling**: for `U` uniform on `[0, 1]`, the latitude
  `arcsin(2U − 1)` has distribution function `(1 + sin t)/2`, the area-uniform
  one (`arcsin_sampling_cdf`). With an independent uniform longitude this is
  area-uniform sampling on the sphere; the product structure and the
  rotation invariance of the resulting measure are not formalized here.
-/

namespace Geodesy

open Real MeasureTheory Set intervalIntegral

/-- **Archimedes' cap fraction.** -/
theorem capFraction (φ₀ : ℝ) :
    (∫ x in φ₀..π / 2, cos x) / (∫ x in -(π / 2)..π / 2, cos x) = (1 - sin φ₀) / 2 := by
  rw [integral_cos, integral_cos, sin_pi_div_two, sin_neg, sin_pi_div_two]
  ring

/-- **Uniform latitude is not area-uniform**: north of `π/3` it puts `1/6`
where the area share is `(2 − √3)/4`. -/
theorem uniform_latitude_biased :
    (π / 2 - π / 3) / π = 1 / 6 ∧ (1 - sin (π / 3)) / 2 = (2 - √3) / 4 ∧
      (1 / 6 : ℝ) ≠ (2 - √3) / 4 := by
  refine ⟨by field_simp; ring, by rw [sin_pi_div_three]; ring, fun h => ?_⟩
  have h3 : √3 = 4 / 3 := by linarith
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [h3] at this; norm_num at this

/-- **Inverse transform sampling of latitude**: the probability that
`arcsin(2U − 1) ≤ t`, `U` uniform on `[0, 1]`, is `(1 + sin t)/2`. -/
theorem arcsin_sampling_cdf {t : ℝ} (ht : -(π / 2) ≤ t ∧ t ≤ π / 2) :
    volume ({u : ℝ | arcsin (2 * u - 1) ≤ t} ∩ Icc 0 1) = ENNReal.ofReal ((1 + sin t) / 2) := by
  have hs : -1 ≤ sin t ∧ sin t ≤ 1 := ⟨neg_one_le_sin t, sin_le_one t⟩
  have : {u : ℝ | arcsin (2 * u - 1) ≤ t} ∩ Icc 0 1 = Icc 0 ((1 + sin t) / 2) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h, h0, h1⟩
      have : 2 * u - 1 ≤ sin t := (arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ht).mp h
      exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ht).mpr (by linarith), h0, by linarith⟩
  rw [this, Real.volume_Icc, sub_zero]

end Geodesy
