import LeanGeodesy.Geodesic.AuxiliarySphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A geodesic is the shortest way within its belt

A geodesic runs between two parallels, where its latitude turns. `betaPoint E β λ` is the point with parametric
latitude `β` and longitude `λ`.

`geodesic_le_length`: **from one turn to the next, the geodesic is at most as long as any curve between the same
ends that stays in the belt between the two parallels and goes round the axis as often.** The curve is continuously
differentiable, and is given by its parametric latitude and its longitude, which is a real number.

The proof is a calibration. The function `a s λ + ∫ √(w² (1 - s² / cos² β)) dβ` grows along any curve at most at the
rate of its length, and along the geodesic at exactly this rate. Curves that leave the belt are not covered.
-/

namespace Geodesy.Geodesic.Shortest

open Real Set MeasureTheory Geodesy.AuxiliarySphere

variable (E : ReferenceEllipsoid)

/-- The point with parametric latitude `β` and longitude `lam`. -/
noncomputable def betaPoint (β lam : ℝ) : E3 :=
  vec3 (E.a * cos β * cos lam) (E.a * cos β * sin lam) (E.b * sin β)

/-- The speed of the meridian. -/
noncomputable def meridianSpeed (β : ℝ) : ℝ := √(E.a ^ 2 * sin β ^ 2 + E.b ^ 2 * cos β ^ 2)

/-- The velocity of a curve given by latitude and longitude. -/
theorem hasDerivAt_betaPoint {B Λ : ℝ → ℝ} {B' Λ' t : ℝ} (hB : HasDerivAt B B' t) (hΛ : HasDerivAt Λ Λ' t) :
    HasDerivAt (fun t => betaPoint E (B t) (Λ t))
      (vec3 (-(E.a * sin (B t) * B' * cos (Λ t)) - E.a * cos (B t) * sin (Λ t) * Λ')
        (-(E.a * sin (B t) * B' * sin (Λ t)) + E.a * cos (B t) * cos (Λ t) * Λ') (E.b * cos (B t) * B')) t := by
  refine hasDerivAt_vec3 ?_ ?_ ?_
  · exact ((hB.cos.const_mul E.a).mul hΛ.cos).congr_deriv (by ring)
  · exact ((hB.cos.const_mul E.a).mul hΛ.sin).congr_deriv (by ring)
  · exact (hB.sin.const_mul E.b).congr_deriv (by ring)

/-- Its length. -/
theorem norm_velocity (β lam B' Λ' : ℝ) :
    ‖vec3 (-(E.a * sin β * B' * cos lam) - E.a * cos β * sin lam * Λ')
        (-(E.a * sin β * B' * sin lam) + E.a * cos β * cos lam * Λ') (E.b * cos β * B')‖ =
      √(meridianSpeed E β ^ 2 * B' ^ 2 + (E.a * cos β * Λ') ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, meridianSpeed, sq_sqrt (by positivity)]
  simp only [vec3_0, vec3_1, vec3_2, norm_eq_abs, sq_abs]
  congr 1
  linear_combination (E.a ^ 2 * sin β ^ 2 * B' ^ 2 + E.a ^ 2 * cos β ^ 2 * Λ' ^ 2) * sin_sq_add_cos_sq lam

/-- The density of the calibration in the latitude. -/
noncomputable def density (s β : ℝ) : ℝ := meridianSpeed E β * √(1 - s ^ 2 / cos β ^ 2)

/-- **The calibration grows at most as fast as the length**, in the belt. -/
theorem rate_le {s β : ℝ} (hc : 0 < cos β) (hs : s ^ 2 ≤ cos β ^ 2) (B' Λ' : ℝ) :
    E.a * s * Λ' + density E s β * B' ≤ √(meridianSpeed E β ^ 2 * B' ^ 2 + (E.a * cos β * Λ') ^ 2) := by
  refine le_sqrt_of_sq_le ?_
  have h1 : s ^ 2 / cos β ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hs
  have h2 := sq_sqrt (sub_nonneg.mpr h1)
  set r := √(1 - s ^ 2 / cos β ^ 2)
  have h3 : s = s / cos β * cos β := by field_simp
  have h4 : (s / cos β) ^ 2 + r ^ 2 = 1 := by rw [h2, div_pow]; ring
  rw [density]
  set k := s / cos β
  have e : E.a * s * Λ' + meridianSpeed E β * r * B' = k * (E.a * cos β * Λ') + r * (meridianSpeed E β * B') := by
    rw [h3]; ring
  rw [e]
  have key : ∀ x y : ℝ, (k * x + r * y) ^ 2 ≤ y ^ 2 + x ^ 2 := fun x y => by
    have : y ^ 2 + x ^ 2 - (k * x + r * y) ^ 2 = (k * y - r * x) ^ 2 := by
      linear_combination (-(x ^ 2 + y ^ 2)) * h4
    linarith [sq_nonneg (k * y - r * x)]
  refine (key _ _).trans (le_of_eq (by ring))

/-- The calibration. -/
noncomputable def calibration (s β lam : ℝ) : ℝ := E.a * s * lam + ∫ x in (0 : ℝ)..β, density E s x

theorem continuousOn_density (s : ℝ) : ContinuousOn (density E s) (Ioo (-(π / 2)) (π / 2)) := by
  have h : ∀ x ∈ Ioo (-(π / 2)) (π / 2), cos x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (cos_pos_of_mem_Ioo hx).ne'
  unfold density meridianSpeed
  exact (by fun_prop : Continuous _).continuousOn.mul
    (continuousOn_const.sub (continuousOn_const.div (by fun_prop) h)).sqrt

theorem hasDerivAt_primitive (s : ℝ) {β : ℝ} (hβ : β ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun β => ∫ x in (0 : ℝ)..β, density E s x) (density E s β) β := by
  have h0 : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hc := continuousOn_density E s
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc.continuousAt (isOpen_Ioo.mem_nhds hβ))
  · exact (hc.mono (ordConnected_Ioo.uIcc_subset h0 hβ)).intervalIntegrable
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioo β hβ

theorem hasDerivAt_calibration (s : ℝ) {B Λ : ℝ → ℝ} {B' Λ' t : ℝ} (hB : HasDerivAt B B' t) (hΛ : HasDerivAt Λ Λ' t)
    (hβ : B t ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (fun t => calibration E s (B t) (Λ t)) (E.a * s * Λ' + density E s (B t) * B') t :=
  (hΛ.const_mul (E.a * s)).add ((hasDerivAt_primitive E s hβ).comp t hB)

/-- **Any curve in the belt is at least as long as the calibration grows.** -/
theorem calibration_le_length {s p q : ℝ} (hpq : p ≤ q) {B Λ B' Λ' : ℝ → ℝ}
    (hB : ∀ t ∈ Icc p q, HasDerivAt B (B' t) t) (hΛ : ∀ t ∈ Icc p q, HasDerivAt Λ (Λ' t) t)
    (hB' : ContinuousOn B' (Icc p q)) (hΛ' : ContinuousOn Λ' (Icc p q))
    (hr : ∀ t ∈ Icc p q, B t ∈ Ioo (-(π / 2)) (π / 2)) (hbelt : ∀ t ∈ Icc p q, |s| ≤ cos (B t)) :
    calibration E s (B q) (Λ q) - calibration E s (B p) (Λ p) ≤
      ∫ t in p..q, ‖deriv (fun t => betaPoint E (B t) (Λ t)) t‖ := by
  have hBc : ContinuousOn B (Icc p q) := fun t ht => (hB t ht).continuousAt.continuousWithinAt
  have hu : uIcc p q = Icc p q := uIcc_of_le hpq
  have c1 : ContinuousOn (fun t => E.a * s * Λ' t + density E s (B t) * B' t) (Icc p q) :=
    (continuousOn_const.mul hΛ').add (((continuousOn_density E s).comp hBc hr).mul hB')
  have c2 : ContinuousOn (fun t => √(meridianSpeed E (B t) ^ 2 * B' t ^ 2 + (E.a * cos (B t) * Λ' t) ^ 2)) (Icc p q) := by
    have h1 : ContinuousOn (fun t => meridianSpeed E (B t)) (Icc p q) :=
      (by unfold meridianSpeed; fun_prop : Continuous (meridianSpeed E)).comp_continuousOn hBc
    exact (((h1.pow 2).mul (hB'.pow 2)).add (((continuousOn_const.mul (continuous_cos.comp_continuousOn hBc)).mul
      hΛ').pow 2)).sqrt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => calibration E s (B t) (Λ t))
    (fun t ht => by rw [hu] at ht; exact hasDerivAt_calibration E s (hB t ht) (hΛ t ht) (hr t ht))
    (by rw [← hu] at c1; exact c1.intervalIntegrable)]
  have e : ∫ t in p..q, ‖deriv (fun t => betaPoint E (B t) (Λ t)) t‖ =
      ∫ t in p..q, √(meridianSpeed E (B t) ^ 2 * B' t ^ 2 + (E.a * cos (B t) * Λ' t) ^ 2) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [hu] at ht
      simp only [(hasDerivAt_betaPoint E (hB t ht) (hΛ t ht)).deriv, norm_velocity]
  rw [e]
  refine intervalIntegral.integral_mono_on hpq (by rw [← hu] at c1; exact c1.intervalIntegrable)
    (by rw [← hu] at c2; exact c2.intervalIntegrable) fun t ht => ?_
  refine rate_le E (cos_pos_of_mem_Ioo (hr t ht)) ?_ _ _
  rw [← sq_abs s]
  exact pow_le_pow_left₀ (abs_nonneg s) (hbelt t ht) 2

variable {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
include hcs hs

/-- The latitude of the geodesic. -/
theorem cos_arcsin_auxSin (σ : ℝ) : sin (arcsin (auxSin c σ)) = auxSin c σ ∧ cos (arcsin (auxSin c σ)) = auxCos c σ ∧
    arcsin (auxSin c σ) ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨h1, h2⟩ := auxCos_sq hcs hs σ
  have h3 : auxSin c σ ^ 2 < 1 := by nlinarith
  have h4 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp h3)
  exact ⟨sin_arcsin h4.1.le h4.2.le, cos_arcsin _, neg_pi_div_two_lt_arcsin.mpr h4.1, arcsin_lt_pi_div_two.mpr h4.2⟩

/-- **Along the geodesic the calibration grows as the length.** -/
theorem calibration_geodesic (hc : 0 ≤ c) {σ₁ σ₂ : ℝ} (h1 : -(π / 2) ≤ σ₁) (h12 : σ₁ ≤ σ₂) (h2 : σ₂ ≤ π / 2) :
    calibration E s (arcsin (auxSin c σ₂)) (auxLon E c s σ₂) - calibration E s (arcsin (auxSin c σ₁)) (auxLon E c s σ₁) =
      ∫ σ in σ₁..σ₂, auxSpeed E c σ := by
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun σ => calibration E s (arcsin (auxSin c σ)) (auxLon E c s σ)) (fun σ hσ => ?_) ?_
  · rw [uIcc_of_le h12] at hσ
    obtain ⟨e1, e2, e3⟩ := cos_arcsin_auxSin hcs hs σ
    obtain ⟨f1, f2⟩ := auxCos_sq hcs hs σ
    have hcos : 0 ≤ cos σ := cos_nonneg_of_mem_Icc ⟨h1.trans hσ.1, hσ.2.trans h2⟩
    have hlt : auxSin c σ ≠ -1 ∧ auxSin c σ ≠ 1 := by
      constructor <;> intro h <;> rw [h] at f1 <;> nlinarith
    have dB : HasDerivAt (fun σ => arcsin (auxSin c σ)) (c * cos σ / auxCos c σ) σ := by
      refine ((hasDerivAt_arcsin hlt.1 hlt.2).comp σ (hasDerivAt_auxSin σ)).congr_deriv ?_
      rw [auxCos]; ring
    refine (hasDerivAt_calibration E s dB (hasDerivAt_auxLon E hcs hs σ) e3).congr_deriv ?_
    have hw : meridianSpeed E (arcsin (auxSin c σ)) = auxSpeed E c σ := by rw [meridianSpeed, e1, e2, auxSpeed]
    have hr : √(1 - s ^ 2 / auxCos c σ ^ 2) = c * cos σ / auxCos c σ := by
      rw [show 1 - s ^ 2 / auxCos c σ ^ 2 = (c * cos σ / auxCos c σ) ^ 2 by
        field_simp
        rw [f1, auxSin]
        linear_combination -hcs - c ^ 2 * sin_sq_add_cos_sq σ, sqrt_sq (by positivity)]
    rw [density, hw, e2, hr]
    have ha := E.a_pos.ne'
    field_simp
    have : s ^ 2 + c ^ 2 * cos σ ^ 2 = auxCos c σ ^ 2 := by
      rw [f1, auxSin]; linear_combination hcs + c ^ 2 * sin_sq_add_cos_sq σ
    linear_combination auxSpeed E c σ * this
  · refine Continuous.intervalIntegrable ?_ _ _
    unfold auxSpeed auxCos auxSin
    fun_prop

/-- **A geodesic between two turns is at most as long as any curve between the same ends in its belt.** -/
theorem geodesic_le_length (hc : 0 ≤ c) {σ₁ σ₂ : ℝ} (h1 : -(π / 2) ≤ σ₁) (h12 : σ₁ ≤ σ₂) (h2 : σ₂ ≤ π / 2) {p q : ℝ}
    (hpq : p ≤ q) {B Λ B' Λ' : ℝ → ℝ}
    (hB : ∀ t ∈ Icc p q, HasDerivAt B (B' t) t) (hΛ : ∀ t ∈ Icc p q, HasDerivAt Λ (Λ' t) t)
    (hB' : ContinuousOn B' (Icc p q)) (hΛ' : ContinuousOn Λ' (Icc p q))
    (hr : ∀ t ∈ Icc p q, B t ∈ Ioo (-(π / 2)) (π / 2)) (hbelt : ∀ t ∈ Icc p q, |sin (B t)| ≤ c)
    (hBp : B p = arcsin (auxSin c σ₁)) (hBq : B q = arcsin (auxSin c σ₂)) (hΛp : Λ p = auxLon E c s σ₁)
    (hΛq : Λ q = auxLon E c s σ₂) :
    ∫ σ in σ₁..σ₂, ‖deriv (auxPoint E c s) σ‖ ≤ ∫ t in p..q, ‖deriv (fun t => betaPoint E (B t) (Λ t)) t‖ := by
  have h := calibration_le_length E (s := s) hpq hB hΛ hB' hΛ' hr fun t ht => by
    refine abs_le_of_sq_le_sq ?_ (cos_pos_of_mem_Ioo (hr t ht)).le
    have h3 : sin (B t) ^ 2 ≤ c ^ 2 := by rw [← sq_abs (sin _)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbelt t ht) 2
    linarith [sin_sq_add_cos_sq (B t)]
  rw [hBp, hBq, hΛp, hΛq, calibration_geodesic E hcs hs hc h1 h12 h2] at h
  refine le_trans (le_of_eq ?_) h
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [(hasDerivAt_auxPoint E hcs hs σ).deriv, norm_smul, norm_auxTangent E hcs hs σ, mul_one, norm_eq_abs,
    abs_of_pos (auxSpeed_sq E hcs hs σ).2]

end Geodesy.Geodesic.Shortest
