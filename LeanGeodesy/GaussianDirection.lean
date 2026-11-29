import LeanGeodesy.SphereSampling
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Random directions from isotropic Gaussian vectors

The usual way to sample a direction in space is to draw a standard Gaussian
vector `X` in `ℝ³` and normalise it, `X / ‖X‖` (`direction`).

* **Rotation invariance**: the law of the direction is invariant under every
  linear isometry of `ℝ³` (`map_direction_stdGaussian`), because Mathlib's
  standard Gaussian is (`stdGaussian_map`) and normalisation commutes with
  isometries (`direction_isometry`).
* Normalised nonzero vectors lie on the unit sphere (`norm_direction`).
* The standard Gaussian gives the origin probability zero
  (`stdGaussian_singleton_zero`), so the direction lies on the unit sphere
  almost surely (`ae_norm_direction`).

Not proved here: that a rotation invariant probability measure on the sphere
is the normalised surface measure (uniqueness of the invariant measure),
which would identify the law with the uniform distribution of
`SphereSampling.lean`. Latitude sampling (`arcsin_sampling_cdf`) is a
statement about one coordinate only.
-/

namespace Geodesy

open MeasureTheory ProbabilityTheory

/-- The direction of a vector (`0` at the origin, by convention). -/
noncomputable def direction (x : E3) : E3 := ‖x‖⁻¹ • x

theorem norm_direction {x : E3} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem measurable_direction : Measurable direction := by
  unfold direction; fun_prop

/-- **Normalisation commutes with isometries.** -/
theorem direction_isometry (f : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : direction (f x) = f (direction x) := by
  simp [direction, map_smul]

/-- **The Gaussian direction is rotation invariant.** -/
theorem map_direction_stdGaussian (f : E3 ≃ₗᵢ[ℝ] E3) :
    ((stdGaussian E3).map direction).map f = (stdGaussian E3).map direction := by
  rw [Measure.map_map f.continuous.measurable measurable_direction]
  have : (f ∘ direction) = direction ∘ f := by
    funext x; simp [direction_isometry]
  rw [this, ← Measure.map_map measurable_direction f.continuous.measurable, stdGaussian_map]

/-- **The standard Gaussian gives the origin probability zero.** -/
theorem stdGaussian_singleton_zero : stdGaussian E3 {0} = 0 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' {0} = Set.univ.pi fun _ => {0} := by
    ext x; simp [funext_iff]
  rw [this, Measure.pi_pi]
  have h0 : gaussianReal 0 1 {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  simp [h0]

/-- **The direction lies on the unit sphere almost surely.** -/
theorem ae_norm_direction : ∀ᵐ x ∂(stdGaussian E3), ‖direction x‖ = 1 := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) stdGaussian_singleton_zero
  by_contra h0
  exact hx (norm_direction h0)

end Geodesy
