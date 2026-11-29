import LeanGeodesy
import LeanSpatialStatistics

/-!
# Joint A: covariance kernels on the sphere (LeanGeodesy × LeanSpatialStatistics)

Points of the unit sphere are given by latitude and longitude through
LeanGeodesy's `Geodesic.direction`; the great-circle (geodesic) distance is
its `centralAngle`, the chordal distance the Euclidean distance in `ℝ³`.

* **Chordal distance keeps validity**: the Gaussian kernel
  `exp(−‖x − y‖²/π²)` of the chordal distance is PSD on the sphere
  (`chordalGaussian_psd`): it is the restriction of a PSD kernel of `ℝ³`
  (`isPSDKernel_gaussian` pulled back along `direction`).
* **Geodesic distance breaks it**: the same formula with the great-circle
  distance, `exp(−θ²/π²)`, is not PSD (`geodesicGaussian_not_psd`). Four
  equally spaced points on the equator with coefficients `(1, −1, 1, −1)` give
  the quadratic form `4(1 − 2e^{−1/4} + e^{−1}) < 0`. A model valid in
  Euclidean space must not be assumed valid with geodesic distance
  (Gneiting 2013 proves the Gaussian model fails for every scale; this is one
  explicit instance).
-/

namespace JointWorld

open Real SpatialStatistics Geodesy

/-- The Gaussian kernel of the chordal distance, scale `π`. -/
noncomputable def chordalGaussian (p q : ℝ × ℝ) : ℝ :=
  exp (-‖Geodesic.direction p.1 p.2 - Geodesic.direction q.1 q.2‖ ^ 2 / π ^ 2)

/-- The Gaussian kernel of the great-circle distance, scale `π`. -/
noncomputable def geodesicGaussian (p q : ℝ × ℝ) : ℝ :=
  exp (-Geodesic.centralAngle p.1 p.2 q.1 q.2 ^ 2 / π ^ 2)

/-- **The chordal Gaussian kernel is PSD on the sphere.** -/
theorem chordalGaussian_psd : IsPSDKernel chordalGaussian := by
  have h := (isPSDKernel_gaussian E3).comp (fun p : ℝ × ℝ => π⁻¹ • Geodesic.direction p.1 p.2)
  refine ⟨fun p q => by rw [chordalGaussian, chordalGaussian, norm_sub_rev], fun n loc a => ?_⟩
  refine le_of_le_of_eq (h.2 n loc a) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun j _ => ?_)
  congr 1
  simp only [chordalGaussian]
  congr 1
  rw [← smul_sub, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg pi_pos.le]
  field_simp

/-- On the equator the central angle is `arccos (cos (λ₁ − λ₂))`. -/
theorem centralAngle_equator_arccos (a b : ℝ) :
    Geodesic.centralAngle 0 a 0 b = arccos (cos (a - b)) := by
  rw [Geodesic.centralAngle, Geodesic.angle_eq_arccos_inner
    (Geodesic.norm_direction _ _) (Geodesic.norm_direction _ _), Geodesic.inner_direction]
  simp

/-- **The geodesic Gaussian kernel is not PSD.** -/
theorem geodesicGaussian_not_psd : ¬ IsPSDKernel geodesicGaussian := by
  rintro ⟨-, h⟩
  have hq := h 4 (fun i => ((0 : ℝ), (![0, π / 2, π, -(π / 2)] : Fin 4 → ℝ) i)) ![1, -1, 1, -1]
  have hp := pi_pos
  -- the three values of the kernel
  have k0 : ∀ x : ℝ, exp (-arccos (cos (x - x)) ^ 2 / π ^ 2) = 1 := fun x => by simp
  have hq' : (1 : ℝ) - 2 * exp (-1 / 4) + exp (-1) ≥ 0 := by
    simp only [Fin.sum_univ_four, geodesicGaussian, centralAngle_equator_arccos] at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, sub_self, cos_zero, arccos_one] at hq
    have c1 : cos (0 - π / 2) = 0 := by simp
    have c2 : cos (0 - π) = -1 := by simp
    have c3 : cos (0 - -(π / 2)) = 0 := by simp
    have c4 : cos (π / 2 - 0) = 0 := by simp
    have c5 : cos (π / 2 - π) = 0 := by rw [cos_sub]; simp
    have c6 : cos (π / 2 - -(π / 2)) = -1 := by rw [sub_neg_eq_add, add_halves]; simp
    have c7 : cos (π - 0) = -1 := by simp
    have c8 : cos (π - π / 2) = 0 := by rw [cos_sub]; simp
    have c9 : cos (π - -(π / 2)) = 0 := by rw [cos_sub]; simp
    have c10 : cos (-(π / 2) - 0) = 0 := by simp
    have c11 : cos (-(π / 2) - π / 2) = -1 := by
      rw [show -(π / 2) - π / 2 = -π by ring]; simp
    have c12 : cos (-(π / 2) - π) = 0 := by rw [cos_sub]; simp
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, arccos_zero, arccos_neg_one] at hq
    have e1 : -(π / 2) ^ 2 / π ^ 2 = -1 / 4 := by field_simp; ring
    have e2 : -π ^ 2 / π ^ 2 = -1 := by field_simp
    rw [e1, e2] at hq
    norm_num at hq
    linarith
  have b1 : (3 : ℝ) / 4 ≤ exp (-1 / 4) := by
    have := Real.add_one_le_exp (-1 / 4); linarith
  have b2 : exp (-1) < 1 / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  linarith

end JointWorld
