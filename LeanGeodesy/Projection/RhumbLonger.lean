import LeanGeodesy.Projection.RhumbFormulas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A rhumb line is never shorter than the great circle

* `angle_le_of_lipschitz`: a curve on the unit sphere that moves at most at the speed `K` turns through at
  most `K` times the time. The proof samples the curve: for close points the angle is hardly more than the
  distance.
* `centralAngle_le_rhumbDelta`: **the central angle of two places is at most the rhumb-line angle**, for all
  latitudes off the poles and any difference in longitude.
* `greatCircleDistance_le_rhumb`: the same for the distances on a sphere of radius `R`.

When exactly the two are equal is not proved here. `RhumbVsGreatCircle.lean` has an example where they differ.
-/

namespace Geodesy.Projection

open Real InnerProductGeometry Geodesic Filter Topology

section Curve

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The angle between unit vectors, from the length of the chord. -/
theorem angle_eq_two_arcsin {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    angle u v = 2 * arcsin (‖u - v‖ / 2) := by
  have h0 := angle_nonneg u v
  have hπ := angle_le_pi u v
  have hs : 0 ≤ sin (angle u v / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc : cos (angle u v) = inner ℝ u v := by rw [cos_angle, hu, hv, mul_one, div_one]
  have hsq : ‖u - v‖ ^ 2 = (2 * sin (angle u v / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hu, hv, ← hc, mul_pow, sin_sq_eq_half_sub]
    rw [show 2 * (angle u v / 2) = angle u v by ring]; ring
  have hn : ‖u - v‖ = 2 * sin (angle u v / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hn, mul_div_cancel_left₀ _ two_ne_zero, arcsin_sin (by linarith) (by linarith)]
  ring

/-- `n` steps of the chord `x / n` turn through hardly more than `x`. -/
theorem tendsto_mul_arcsin (x : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 * arcsin (x / n / 2))) atTop (𝓝 x) := by
  have hd : HasDerivAt (fun t : ℝ => 2 * arcsin (x * t / 2)) x 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x * t / 2) (x / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul x).div_const 2
    have h2 : HasDerivAt arcsin (1 / √(1 - (x * 0 / 2) ^ 2)) (x * 0 / 2) :=
      hasDerivAt_arcsin (by norm_num) (by norm_num)
    have := (h2.comp 0 h1).const_mul 2
    have e : 2 * (1 / √(1 - (x * 0 / 2) ^ 2) * (x / 2)) = x := by
      rw [mul_zero, zero_div, zero_pow two_ne_zero, sub_zero, sqrt_one]; ring
    rw [e] at this
    exact this
  have h := hd.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr fun n => ?_
  simp [div_eq_mul_inv]

/-- **A curve on the unit sphere with speed at most `K` turns through at most `K (b - a)`.** -/
theorem angle_le_of_lipschitz {γ : ℝ → V} {a b K : ℝ} (hab : a ≤ b) (h1 : ∀ t ∈ Set.Icc a b, ‖γ t‖ = 1)
    (hK : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖γ s - γ t‖ ≤ K * |s - t|) :
    angle (γ a) (γ b) ≤ K * (b - a) := by
  refine ge_of_tendsto (tendsto_mul_arcsin (K * (b - a))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let τ : ℕ → ℝ := fun i => a + (min i n : ℕ) / n * (b - a)
  have hτ : ∀ i, τ i ∈ Set.Icc a b := fun i => by
    have h2 : ((min i n : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hn0]; exact_mod_cast min_le_right i n
    have h3 : 0 ≤ ((min i n : ℕ) : ℝ) / n := by positivity
    constructor <;> simp only [τ] <;> nlinarith
  have hs := angle_le_sum_angle (fun i => γ (τ i)) (fun i => h1 _ (hτ i)) n
  have e0 : τ 0 = a := by simp [τ]
  have en : τ n = b := by simp only [τ, min_self]; rw [div_self hn0.ne']; ring
  simp only [e0, en] at hs
  refine hs.trans ((Finset.sum_le_card_nsmul _ _ (2 * arcsin (K * (b - a) / n / 2)) fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul]))
  have hi' := Finset.mem_range.mp hi
  rw [angle_eq_two_arcsin (h1 _ (hτ i)) (h1 _ (hτ (i + 1)))]
  refine mul_le_mul_of_nonneg_left (monotone_arcsin (div_le_div_of_nonneg_right ?_ two_pos.le)) two_pos.le
  refine (hK _ (hτ i) _ (hτ (i + 1))).trans_eq ?_
  have e : τ i - τ (i + 1) = -((b - a) / n) := by
    simp only [τ, min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi')]
    push_cast; field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]; ring

end Curve

theorem spherePoint_one (φ lam : ℝ) : spherePoint 1 φ lam = direction φ lam := by
  simp [spherePoint, direction]

theorem norm_spherePoint_one (φ lam : ℝ) : ‖spherePoint 1 φ lam‖ = 1 := by
  rw [spherePoint_one]; exact norm_direction φ lam

/-- To the north. -/
theorem centralAngle_le_rhumbDelta_of_lt {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (h : φ₁ < φ₂) (lam₁ lam₂ : ℝ) :
    centralAngle φ₁ lam₁ φ₂ lam₂ ≤ rhumbDelta φ₁ φ₂ (lam₂ - lam₁) := by
  set α := rhumbBearing φ₁ φ₂ (lam₂ - lam₁)
  have hα : α ∈ Set.Ioo (-(π / 2)) (π / 2) := rhumbBearing_mem h₁ h₂ h _
  have hd := rhumbDelta_eq_curveLength h₁ h₂ h one_pos lam₁ (lam₂ - lam₁)
  rw [rhumb_curveLength one_pos lam₁ hα h₁ h₂, one_mul, one_mul] at hd
  have hderiv : ∀ φ ∈ Set.Icc φ₁ φ₂, HasDerivWithinAt (fun φ => spherePoint 1 φ (rhumbLon lam₁ φ₁ α φ))
      (meridianTangent 1 φ (rhumbLon lam₁ φ₁ α φ) +
        (tan α / cos φ) • parallelTangent 1 φ (rhumbLon lam₁ φ₁ α φ)) (Set.Icc φ₁ φ₂) φ ∧
      0 < cos φ := fun φ hφ => by
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨h₁.1.trans_le hφ.1, hφ.2.trans_lt h₂.2⟩
    exact ⟨(hasDerivAt_latitudeCurve (hasDerivAt_rhumbLon lam₁ φ₁ α hc)).hasDerivWithinAt, hc⟩
  have hL := angle_le_of_lipschitz (γ := fun φ => spherePoint 1 φ (rhumbLon lam₁ φ₁ α φ)) (K := 1 / cos α)
    h.le (fun φ _ => norm_spherePoint_one _ _) fun s hs t ht =>
      (convex_Icc φ₁ φ₂).norm_image_sub_le_of_norm_hasDerivWithin_le (fun φ hφ => (hderiv φ hφ).1)
        (fun φ hφ => (norm_rhumb_tangent one_pos lam₁ φ₁ hα (hderiv φ hφ).2).le) ht hs
  simp only [rhumbLon_start, rhumbLon_rhumbBearing h₁ h₂ h, α, spherePoint_one] at hL
  rw [hd, centralAngle]
  exact hL.trans_eq (by ring)

/-- **The central angle is at most the rhumb-line angle.** -/
theorem centralAngle_le_rhumbDelta {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (lam₁ lam₂ : ℝ) :
    centralAngle φ₁ lam₁ φ₂ lam₂ ≤ rhumbDelta φ₁ φ₂ (lam₂ - lam₁) := by
  rcases lt_trichotomy φ₁ φ₂ with h | rfl | h
  · exact centralAngle_le_rhumbDelta_of_lt h₁ h₂ h lam₁ lam₂
  · have hc := cos_pos_of_mem_Ioo h₁
    have hr : rhumbDelta φ₁ φ₁ (lam₂ - lam₁) = cos φ₁ * |lam₂ - lam₁| := by
      rw [rhumbDelta, rhumbStretch, ite_eq_left (sub_self _), sub_self,
        show (0 : ℝ) ^ 2 + cos φ₁ ^ 2 * (lam₂ - lam₁) ^ 2 = (cos φ₁ * |lam₂ - lam₁|) ^ 2 by
          rw [mul_pow, sq_abs]; ring, sqrt_sq (by positivity)]
    have hlip : ∀ s t, ‖direction φ₁ s - direction φ₁ t‖ ≤ cos φ₁ * |s - t| := fun s t => by
      have hd : ∀ lam, HasDerivAt (fun lam => spherePoint 1 φ₁ lam) (parallelTangent 1 φ₁ lam) lam := by
        intro lam
        unfold spherePoint parallelTangent
        refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const _ _)
        · convert (hasDerivAt_cos lam).const_mul (1 * cos φ₁) using 1; ring
        · exact (hasDerivAt_sin lam).const_mul (1 * cos φ₁)
      have hn : ∀ lam, ‖parallelTangent 1 φ₁ lam‖ ≤ cos φ₁ := fun lam => by
        rw [← sqrt_sq (norm_nonneg _), norm_parallelTangent_sq, one_mul, sqrt_sq hc.le]
      have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun lam _ => (hd lam).hasDerivWithinAt) (fun lam _ => hn lam) (Set.mem_univ t) (Set.mem_univ s)
      simpa only [spherePoint_one, Real.norm_eq_abs] using this
    have hle : ∀ {s t : ℝ}, s ≤ t → angle (direction φ₁ s) (direction φ₁ t) ≤ cos φ₁ * (t - s) :=
      fun hst => angle_le_of_lipschitz (γ := direction φ₁) hst (fun _ _ => norm_direction _ _)
        fun s _ t _ => hlip s t
    rw [hr, centralAngle]
    rcases le_total lam₁ lam₂ with hl | hl
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)]; exact hle hl
    · rw [abs_of_nonpos (sub_nonpos.mpr hl), angle_comm, neg_sub]; exact hle hl
  · have hs := centralAngle_le_rhumbDelta_of_lt h₂ h₁ h lam₂ lam₁
    rw [← rhumbDelta_comm _ h.ne h₂ h₁, neg_sub] at hs
    rwa [centralAngle, angle_comm]

/-- **A rhumb line is never shorter than the great circle.** -/
theorem greatCircleDistance_le_rhumb {R : ℝ} (hR : 0 ≤ R) {φ₁ φ₂ : ℝ}
    (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2)) (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (lam₁ lam₂ : ℝ) :
    greatCircleDistance R φ₁ lam₁ φ₂ lam₂ ≤ R * rhumbDelta φ₁ φ₂ (lam₂ - lam₁) :=
  mul_le_mul_of_nonneg_left (centralAngle_le_rhumbDelta h₁ h₂ lam₁ lam₂) hR

end Geodesy.Projection
