import LeanGeodesy.Spherical.CartesianVolume
import LeanGeodesy.Spherical.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact area of an acute spherical cap

This module develops the horizontal sections of the radial cone over a cap.
-/

namespace Geodesy.Spherical

open MeasureTheory Set Real

/-- The north-pole cap radial region with cosine threshold `k`. -/
def capRadialRegion (k : ℝ) : Set E3 :=
  {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ k * ‖x‖ ≤ x 2}

theorem measurableSet_capRadialRegion (k : ℝ) : MeasurableSet (capRadialRegion k) := by
  have hn : Measurable (fun x : E3 => ‖x‖) := continuous_norm.measurable
  have hz : Measurable (fun x : E3 => x 2) := by
    have hcoord : (fun x : E3 => x 2) = fun x => inner ℝ coveringNorthPole.1 x := by
      funext x
      exact (inner_coveringNorthPole x).symm
    rw [hcoord]
    exact (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable
  change MeasurableSet {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ k * ‖x‖ ≤ x 2}
  exact (measurableSet_lt measurable_const hn).inter
    ((measurableSet_lt hn measurable_const).inter
      (measurableSet_le (measurable_const.mul hn) hz))

theorem unitSphereRadialCone_northPole_eq_capRadialRegion {a : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ π) :
    unitSphereRadialCone (closedCap coveringNorthPole a) =
      capRadialRegion (cos a) := by
  rw [unitSphereRadialCone_northPole_eq ha0 haπ]
  rfl

/-- The squared norm of the inverse coordinate split is the sum of the planar
squared norm and the squared height. -/
theorem splitE3_symm_norm_sq (w : E2) (z : ℝ) :
    ‖splitE3.symm (w, z)‖ ^ 2 = ‖w‖ ^ 2 + z ^ 2 := by
  simpa using splitE3_norm_sq (splitE3.symm (w, z))

@[simp] theorem splitE3_symm_height (w : E2) (z : ℝ) :
    (splitE3.symm (w, z)) 2 = z := by
  have h := congrArg Prod.snd (splitE3.apply_symm_apply (w, z))
  simpa only [splitE3_snd] using h

/-- The cone inequality becomes a squared inequality when all quantities are
nonnegative. -/
theorem capCone_inequality_sq_iff {k r q z : ℝ} (hk : 0 < k)
    (hr : 0 ≤ r) (hz : 0 ≤ z) (hrsq : r ^ 2 = q + z ^ 2) :
    k * r ≤ z ↔ k ^ 2 * q ≤ (1 - k ^ 2) * z ^ 2 := by
  constructor
  · intro h
    have hs := (sq_le_sq₀ (mul_nonneg hk.le hr) hz).2 h
    rw [mul_pow, hrsq] at hs
    nlinarith
  · intro h
    have hs : k ^ 2 * r ^ 2 ≤ z ^ 2 := by rw [hrsq]; nlinarith
    have hkr : 0 ≤ k * r := mul_nonneg hk.le hr
    exact (sq_le_sq₀ hkr hz).1 (by nlinarith [hs])

/-- Division by the positive threshold converts the squared cone condition to
a disk-radius condition. -/
theorem capCone_sq_iff_div {k q z : ℝ} (hk : 0 < k) :
    k ^ 2 * q ≤ (1 - k ^ 2) * z ^ 2 ↔
      q ≤ ((1 - k ^ 2) / k ^ 2) * z ^ 2 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  constructor
  · intro h
    have h' : q * k ^ 2 ≤ (1 - k ^ 2) * z ^ 2 := by nlinarith [h]
    have h'' : q ≤ ((1 - k ^ 2) * z ^ 2) / k ^ 2 := (le_div_iff₀ hk2).2 h'
    calc
      q ≤ ((1 - k ^ 2) * z ^ 2) / k ^ 2 := h''
      _ = ((1 - k ^ 2) / k ^ 2) * z ^ 2 := by ring
  · intro h
    have h' : q ≤ ((1 - k ^ 2) * z ^ 2) / k ^ 2 := by
      calc
        q ≤ ((1 - k ^ 2) / k ^ 2) * z ^ 2 := h
        _ = ((1 - k ^ 2) * z ^ 2) / k ^ 2 := by ring
    have h'' := (le_div_iff₀ hk2).1 h'
    nlinarith [h'']

/-- Difference between the squared radius imposed by the ambient ball and
that imposed by the cone. -/
theorem capSection_radiusSq_difference {k z : ℝ} (hk : k ≠ 0) :
    (1 - z ^ 2) - ((1 - k ^ 2) / k ^ 2) * z ^ 2 = 1 - (z / k) ^ 2 := by
  field_simp
  ring

theorem capSection_cone_radiusSq_lt_ball {k z : ℝ} (hk0 : 0 < k)
    (hz0 : 0 < z) (hzk : z < k) :
    ((1 - k ^ 2) / k ^ 2) * z ^ 2 < 1 - z ^ 2 := by
  have hsq : (z / k) ^ 2 < 1 := by
    have hzdiv : 0 ≤ z / k := by positivity
    have hdivlt : z / k < 1 := (div_lt_one₀ hk0).2 hzk
    simpa using (sq_lt_sq₀ hzdiv (by norm_num : 0 ≤ (1 : ℝ))).2 hdivlt
  have hdiff := capSection_radiusSq_difference (z := z) (ne_of_gt hk0)
  have hdiffpos : 0 < 1 - (z / k) ^ 2 := by linarith [hsq]
  linarith [hdiff]

theorem capSection_ball_radiusSq_le_cone {k z : ℝ} (hk0 : 0 < k)
    (hzk : k ≤ z) :
    1 - z ^ 2 ≤ ((1 - k ^ 2) / k ^ 2) * z ^ 2 := by
  have hsq : 1 ≤ (z / k) ^ 2 := by
    have hone : 1 ≤ z / k := (one_le_div₀ hk0).2 hzk
    simpa using (sq_le_sq₀ (by norm_num : 0 ≤ (1 : ℝ)) (by positivity)).2 hone
  have hdiff := capSection_radiusSq_difference (z := z) (ne_of_gt hk0)
  have hdiffnonneg : 1 - (z / k) ^ 2 ≤ 0 := by linarith [hsq]
  linarith [hdiff]

/-- Membership in a section of the radial cone is equivalent to the three
height and planar-radius constraints. -/
theorem mem_horizontalSection_capRadialRegion_iff {k : ℝ} (hk0 : 0 < k)
    (_hk1 : k < 1) (z : ℝ) (w : E2) :
    w ∈ horizontalSection (capRadialRegion k) z ↔
      0 < z ∧ z < 1 ∧ ‖w‖ ^ 2 < 1 - z ^ 2 ∧
        ‖w‖ ^ 2 ≤ ((1 - k ^ 2) / k ^ 2) * z ^ 2 := by
  let x := splitE3.symm (w, z)
  have hnorm : ‖x‖ ^ 2 = ‖w‖ ^ 2 + z ^ 2 := splitE3_symm_norm_sq w z
  have hheight : x 2 = z := splitE3_symm_height w z
  rw [horizontalSection, Set.mem_preimage]
  change 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ k * ‖x‖ ≤ x 2 ↔ _
  rw [hheight]
  constructor
  · rintro ⟨hxn, hxlt, hcone⟩
    have hz : 0 < z := by
      by_contra hn
      have : z ≤ 0 := le_of_not_gt hn
      have : k * ‖x‖ ≤ 0 := le_trans hcone this
      exact (not_le_of_gt (mul_pos hk0 hxn)) this
    have hz1 : z < 1 := by
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg w]
    have hplanar : ‖w‖ ^ 2 < 1 - z ^ 2 := by
      nlinarith [hnorm, sq_nonneg (‖x‖ - 1)]
    have hconeSq : k ^ 2 * ‖w‖ ^ 2 ≤ (1 - k ^ 2) * z ^ 2 :=
      (capCone_inequality_sq_iff hk0 (norm_nonneg x) hz.le hnorm).1 hcone
    have hdiv := (capCone_sq_iff_div hk0).1 hconeSq
    exact ⟨hz, hz1, hplanar, hdiv⟩
  · rintro ⟨hz, hz1, hplanar, hdiv⟩
    have hq : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    have hnormpos : 0 < ‖x‖ := by
      apply norm_pos_iff.mpr
      intro hx
      have : z = 0 := by
        have := congrArg (fun y : E3 => y 2) hx
        simpa [x, splitE3_symm_height] using this
      linarith
    have hnormlt : ‖x‖ < 1 := by
      have : ‖x‖ ^ 2 < 1 := by rw [hnorm]; nlinarith
      nlinarith [norm_nonneg x]
    have hconeSq : k ^ 2 * ‖w‖ ^ 2 ≤ (1 - k ^ 2) * z ^ 2 :=
      (capCone_sq_iff_div hk0).2 hdiv
    have hcone : k * ‖x‖ ≤ z := by
      apply (sq_le_sq₀ (mul_nonneg hk0.le (norm_nonneg x)) hz.le).1
      rw [mul_pow, hnorm]
      nlinarith [hconeSq]
    exact ⟨hnormpos, hnormlt, hcone⟩

/-- Below the cone/ball switching height, the section is a closed disk. -/
theorem horizontalSection_capRadialRegion_eq_closedBall {k z : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hz0 : 0 < z) (hzk : z < k) :
    horizontalSection (capRadialRegion k) z =
      Metric.closedBall (0 : E2) (Real.sqrt (((1 - k ^ 2) / k ^ 2) * z ^ 2)) := by
  ext w
  rw [mem_horizontalSection_capRadialRegion_iff hk0 hk1 z w, Metric.mem_closedBall,
    dist_eq_norm, sub_zero]
  have hkn : 0 < 1 - k ^ 2 := by nlinarith [sq_nonneg k]
  have hr : 0 ≤ ((1 - k ^ 2) / k ^ 2) * z ^ 2 := by positivity
  rw [Real.le_sqrt (norm_nonneg w) hr]
  have hsmall := capSection_cone_radiusSq_lt_ball hk0 hz0 hzk
  constructor
  · rintro ⟨_, _, _, hcone⟩
    exact hcone
  · intro hcone
    refine ⟨hz0, lt_trans hzk hk1, ?_, hcone⟩
    exact lt_of_le_of_lt hcone hsmall

/-- At and above the switching height, the section is the open disk cut out
by the ambient unit ball. -/
theorem horizontalSection_capRadialRegion_eq_ball {k z : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hzk : k ≤ z) (hz1 : z < 1) :
    horizontalSection (capRadialRegion k) z =
      Metric.ball (0 : E2) (Real.sqrt (1 - z ^ 2)) := by
  ext w
  rw [mem_horizontalSection_capRadialRegion_iff hk0 hk1 z w, Metric.mem_ball,
    dist_eq_norm, sub_zero]
  have hr : 0 ≤ 1 - z ^ 2 := by nlinarith
  rw [Real.lt_sqrt (norm_nonneg w)]
  have hlarge := capSection_ball_radiusSq_le_cone hk0 hzk
  constructor
  · rintro ⟨_, _, hball, _⟩
    exact hball
  · intro hball
    refine ⟨lt_of_lt_of_le hk0 hzk, hz1, hball, ?_⟩
    · exact le_trans (le_of_lt hball) hlarge

/-- Sections outside the vertical range of the cone are empty. -/
theorem horizontalSection_capRadialRegion_eq_empty_of_height {k z : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hz : z ≤ 0 ∨ 1 ≤ z) :
    horizontalSection (capRadialRegion k) z = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  have h := (mem_horizontalSection_capRadialRegion_iff hk0 hk1 z w).mp hw
  rcases hz with hz | hz
  · linarith [h.1]
  · linarith [h.2.1]

/-- Complete pointwise case split for the horizontal sections. -/
theorem horizontalSection_capRadialRegion_cases {k z : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) :
    (z ≤ 0 ∧ horizontalSection (capRadialRegion k) z = ∅ ∨
      1 ≤ z ∧ horizontalSection (capRadialRegion k) z = ∅) ∨
      (0 < z ∧ z < k ∧
        horizontalSection (capRadialRegion k) z =
          Metric.closedBall (0 : E2) (Real.sqrt (((1 - k ^ 2) / k ^ 2) * z ^ 2))) ∨
      (k ≤ z ∧ z < 1 ∧
        horizontalSection (capRadialRegion k) z =
          Metric.ball (0 : E2) (Real.sqrt (1 - z ^ 2))) := by
  by_cases hz0 : z ≤ 0
  · exact Or.inl (Or.inl ⟨hz0,
      horizontalSection_capRadialRegion_eq_empty_of_height hk0 hk1 (Or.inl hz0)⟩)
  by_cases hz1 : 1 ≤ z
  · exact Or.inl (Or.inr ⟨hz1, horizontalSection_capRadialRegion_eq_empty_of_height
      hk0 hk1 (Or.inr hz1)⟩)
  have hzpos : 0 < z := lt_of_not_ge hz0
  have hzlt : z < 1 := lt_of_not_ge hz1
  by_cases hzk : z < k
  · exact Or.inr (Or.inl ⟨hzpos, hzk,
      horizontalSection_capRadialRegion_eq_closedBall hk0 hk1 hzpos hzk⟩)
  · exact Or.inr (Or.inr ⟨le_of_not_gt hzk, hzlt,
      horizontalSection_capRadialRegion_eq_ball hk0 hk1 (le_of_not_gt hzk) hzlt⟩)

/-- The open disk of radius `R` in `E2` has ENNReal area `π R²`. -/
theorem volume_openDisk_E2 (R : ℝ) (hR : 0 ≤ R) :
    volume (Metric.ball (0 : E2) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  calc
    volume (Metric.ball (0 : E2) R) = ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi := by
      simp [Geodesy.E2]
    _ = ENNReal.ofReal (Real.pi * R ^ 2) := by
      rw [ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hR]
      exact mul_comm _ _

/-- The closed disk of radius `R` in `E2` has the same ENNReal area. -/
theorem volume_closedDisk_E2 (R : ℝ) (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : E2) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  calc
    volume (Metric.closedBall (0 : E2) R) = ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi := by
      simp [Geodesy.E2]
    _ = ENNReal.ofReal (Real.pi * R ^ 2) := by
      rw [ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hR]
      exact mul_comm _ _

/-- The section area below the switching height is the cone disk's squared
radius times `π`. -/
theorem horizontalSection_capRadialRegion_volume_below {k z : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hz0 : 0 < z) (hzk : z < k) :
    volume (horizontalSection (capRadialRegion k) z) =
      ENNReal.ofReal (Real.pi * (((1 - k ^ 2) / k ^ 2) * z ^ 2)) := by
  rw [horizontalSection_capRadialRegion_eq_closedBall hk0 hk1 hz0 hzk]
  have hr : 0 ≤ ((1 - k ^ 2) / k ^ 2) * z ^ 2 := by
    have hkn : 0 ≤ 1 - k ^ 2 := by nlinarith [sq_nonneg k]
    positivity
  rw [volume_closedDisk_E2 _ (Real.sqrt_nonneg _), Real.sq_sqrt hr]

/-- The section area at or above the switching height is `π` times the
remaining squared radius in the ambient unit ball. -/
theorem horizontalSection_capRadialRegion_volume_above {k z : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hzk : k ≤ z) (hz1 : z < 1) :
    volume (horizontalSection (capRadialRegion k) z) =
      ENNReal.ofReal (Real.pi * (1 - z ^ 2)) := by
  rw [horizontalSection_capRadialRegion_eq_ball hk0 hk1 hzk hz1]
  have hr : 0 ≤ 1 - z ^ 2 := by nlinarith
  rw [volume_openDisk_E2 _ (Real.sqrt_nonneg _), Real.sq_sqrt hr]

private noncomputable def capSectionLIntegrand (k z : ℝ) : ENNReal :=
  (Set.Ioc 0 k).indicator
    (fun t => ENNReal.ofReal ((Real.pi * ((1 - k ^ 2) / k ^ 2)) * t ^ 2)) z +
  (Set.Ioc k 1).indicator
    (fun t => ENNReal.ofReal (Real.pi * (1 - t ^ 2))) z

private theorem capSectionLIntegrand_measurable {k : ℝ} :
    Measurable (capSectionLIntegrand k) := by
  unfold capSectionLIntegrand
  have h1 : Measurable (fun t : ℝ =>
      ENNReal.ofReal ((Real.pi * ((1 - k ^ 2) / k ^ 2)) * t ^ 2)) := by fun_prop
  have h2 : Measurable (fun t : ℝ => ENNReal.ofReal (Real.pi * (1 - t ^ 2))) := by fun_prop
  apply Measurable.add
  · exact h1.indicator measurableSet_Ioc
  · exact h2.indicator measurableSet_Ioc

private theorem lintegral_Ioc_quadratic {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) :
    ∫⁻ z : ℝ, (Set.Ioc a b).indicator (fun t => ENNReal.ofReal (C * t ^ 2)) z
        ∂(volume : Measure ℝ) =
      ENNReal.ofReal (C * ((b ^ 3 - a ^ 3) / 3)) := by
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : Continuous (fun t : ℝ => C * t ^ 2) := by fun_prop
  have hfi : IntegrableOn (fun t : ℝ => C * t ^ 2) (Set.Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun t : ℝ => C * t ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hC (sq_nonneg t)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    integral_pow]
  congr 1
  ring

private theorem lintegral_Ioc_one_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫⁻ z : ℝ, (Set.Ioc a b).indicator
        (fun t => ENNReal.ofReal (Real.pi * (1 - t ^ 2))) z
        ∂(volume : Measure ℝ) =
      ENNReal.ofReal (Real.pi * ((b - a) - (b ^ 3 - a ^ 3) / 3)) := by
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : Continuous (fun t : ℝ => Real.pi * (1 - t ^ 2)) := by fun_prop
  have hfi : IntegrableOn (fun t : ℝ => Real.pi * (1 - t ^ 2)) (Set.Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)]
      fun t : ℝ => Real.pi * (1 - t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := le_trans ha (le_of_lt ht.1)
    have ht1 : t ≤ 1 := le_trans ht.2 hb
    exact mul_nonneg Real.pi_nonneg (by nlinarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_const)
      ((by fun_prop : Continuous fun t : ℝ => t ^ 2).intervalIntegrable a b),
    intervalIntegral.integral_const, integral_pow]
  congr 1
  ring

private theorem lintegral_capSectionLIntegrand {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫⁻ z : ℝ, capSectionLIntegrand k z ∂(volume : Measure ℝ) =
      ENNReal.ofReal (Real.pi * (((1 - k ^ 2) / k ^ 2) * (k ^ 3 / 3))) +
        ENNReal.ofReal (Real.pi * ((1 - k) - (1 - k ^ 3) / 3)) := by
  unfold capSectionLIntegrand
  have hm : Measurable (fun z : ℝ =>
      (Set.Ioc 0 k).indicator
        (fun t => ENNReal.ofReal ((Real.pi * ((1 - k ^ 2) / k ^ 2)) * t ^ 2)) z) := by
    apply Measurable.indicator
    · fun_prop
    · exact measurableSet_Ioc
  rw [lintegral_add_left hm]
  have hkn : 0 < 1 - k ^ 2 := by nlinarith [sq_nonneg k]
  rw [lintegral_Ioc_quadratic (a := 0) (b := k) (C := Real.pi * ((1 - k ^ 2) / k ^ 2))
      (by linarith) (by positivity)]
  rw [lintegral_Ioc_one_sub_sq (a := k) (b := 1) (by linarith) (by linarith) (by linarith)]
  congr 1
  · congr 1
    ring
  · congr 1
    norm_num

private theorem horizontalSection_capRadialRegion_volume_eq_integrand {k z : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) :
    volume (horizontalSection (capRadialRegion k) z) = capSectionLIntegrand k z := by
  by_cases hfirst : z ∈ Set.Ioc 0 k
  · rcases hfirst with ⟨hz0, hzk⟩
    have hfirst' : z ∈ Set.Ioc 0 k := ⟨hz0, hzk⟩
    by_cases hzlt : z < k
    · have hnot : z ∉ Set.Ioc k 1 := by
        intro h
        exact (not_lt_of_ge hzk) h.1
      rw [capSectionLIntegrand, Set.indicator_of_mem hfirst',
        Set.indicator_of_notMem hnot, add_zero]
      rw [horizontalSection_capRadialRegion_volume_below hk0 hk1 hz0 hzlt]
      congr 1
      ring_nf
    · have hzk' : z = k := le_antisymm hzk (le_of_not_gt hzlt)
      subst z
      have hnot : k ∉ Set.Ioc k 1 := by simp
      rw [capSectionLIntegrand, Set.indicator_of_mem (s := Set.Ioc 0 k)
          (show k ∈ Set.Ioc 0 k from ⟨hk0, le_rfl⟩),
        Set.indicator_of_notMem hnot, add_zero]
      rw [horizontalSection_capRadialRegion_volume_above hk0 hk1 le_rfl hk1]
      congr 1
      field_simp
  · by_cases hsecond : z ∈ Set.Ioc k 1
    · rcases hsecond with ⟨hzk, hz1⟩
      have hsecond' : z ∈ Set.Ioc k 1 := ⟨hzk, hz1⟩
      by_cases hzlt : z < 1
      · rw [capSectionLIntegrand, Set.indicator_of_notMem hfirst,
          Set.indicator_of_mem hsecond', zero_add]
        exact horizontalSection_capRadialRegion_volume_above hk0 hk1 (le_of_lt hzk) hzlt
      · have hzeq : z = 1 := le_antisymm hz1 (le_of_not_gt hzlt)
        subst z
        rw [horizontalSection_capRadialRegion_eq_empty_of_height hk0 hk1 (Or.inr le_rfl)]
        rw [capSectionLIntegrand, Set.indicator_of_notMem hfirst,
          Set.indicator_of_mem hsecond']
        simp
    · have hzout : z ≤ 0 ∨ 1 ≤ z := by
        by_cases hz0 : z ≤ 0
        · exact Or.inl hz0
        · right
          by_contra hz1
          have hzpos : 0 < z := lt_of_not_ge hz0
          have hzlt1 : z < 1 := lt_of_not_ge hz1
          by_cases hzk : z ≤ k
          · exact hfirst ⟨hzpos, hzk⟩
          · exact hsecond ⟨lt_of_not_ge hzk, le_of_lt hzlt1⟩
      rw [capSectionLIntegrand, Set.indicator_of_notMem hfirst,
        Set.indicator_of_notMem hsecond, zero_add]
      rw [horizontalSection_capRadialRegion_eq_empty_of_height hk0 hk1 hzout]
      simp

/-- The three-dimensional volume of the radial cone over an acute north-pole
cap. -/
theorem volume_capRadialRegion {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    volume (capRadialRegion k) = ENNReal.ofReal ((2 * Real.pi / 3) * (1 - k)) := by
  rw [volume_eq_lintegral_horizontalSection (measurableSet_capRadialRegion k)]
  have hsections : (fun z : ℝ => volume (horizontalSection (capRadialRegion k) z)) =
      fun z => capSectionLIntegrand k z := by
    funext z
    exact horizontalSection_capRadialRegion_volume_eq_integrand hk0 hk1
  rw [hsections, lintegral_capSectionLIntegrand hk0 hk1]
  have hk2 : k ^ 2 < 1 := by nlinarith [sq_nonneg (1 - k)]
  have hA : 0 ≤ Real.pi * (((1 - k ^ 2) / k ^ 2) * (k ^ 3 / 3)) := by positivity
  have hfac : 1 - k ^ 3 = (1 - k) * (1 + k + k ^ 2) := by ring
  have hsum : 1 + k + k ^ 2 ≤ 3 := by nlinarith
  have hprod : (1 - k) * (1 + k + k ^ 2) ≤ (1 - k) * 3 :=
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hk1.le)
  have hBcore : 0 ≤ (1 - k) - (1 - k ^ 3) / 3 := by
    rw [hfac]
    nlinarith
  have hB : 0 ≤ Real.pi * ((1 - k) - (1 - k ^ 3) / 3) :=
    mul_nonneg Real.pi_nonneg hBcore
  rw [← ENNReal.ofReal_add hA hB]
  congr 1
  have hk2ne : k ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hk0)
  field_simp [hk2ne]
  ring

/-- Exact ENNReal surface area of a closed spherical cap with acute radius. -/
theorem surfaceAreaMeasure_closedCap_acute_ennreal {c : UnitSphere} {a : ℝ}
    (ha0 : 0 < a) (haπ2 : a < Real.pi / 2) :
    surfaceAreaMeasure (closedCap c a) =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)) := by
  rw [surfaceAreaMeasure_closedCap_center_independent c coveringNorthPole a]
  have haπ : a ≤ Real.pi := le_trans haπ2.le (by nlinarith [Real.pi_pos])
  have hcos0 : 0 < Real.cos a :=
    cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], haπ2⟩
  have hcos1 : Real.cos a < 1 := by
    have h := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show a ∈ Set.Icc 0 Real.pi from ⟨ha0.le, haπ⟩) ha0
    simpa using h
  rw [surfaceAreaMeasure_apply_eq_three_mul_volume
    (closedCap coveringNorthPole a) (measurableSet_closedCap _ _)]
  rw [unitSphereRadialCone_northPole_eq_capRadialRegion (le_of_lt ha0) haπ]
  rw [volume_capRadialRegion hcos0 hcos1]
  have hmul :
      (3 : ENNReal) * ENNReal.ofReal ((2 * Real.pi / 3) * (1 - Real.cos a)) =
        ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)) := by
    have h3 : (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) := by norm_num
    rw [h3]
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ))]
    congr 1
    ring
  exact hmul

/-- The same acute-cap area formula as an ordinary real number. -/
theorem surfaceAreaMeasure_closedCap_acute {c : UnitSphere} {a : ℝ}
    (ha0 : 0 < a) (haπ2 : a < Real.pi / 2) :
    (surfaceAreaMeasure (closedCap c a)).toReal =
      2 * Real.pi * (1 - Real.cos a) := by
  rw [surfaceAreaMeasure_closedCap_acute_ennreal ha0 haπ2]
  rw [ENNReal.toReal_ofReal]
  have haπ : a ≤ Real.pi := le_trans haπ2.le (by nlinarith [Real.pi_pos])
  have hcos1 : Real.cos a < 1 := by
    have h := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show a ∈ Set.Icc 0 Real.pi from ⟨ha0.le, haπ⟩) ha0
    simpa using h
  positivity

/-- Enlarging all cap radii preserves a spherical covering. -/
theorem isCovering_mono_radius {n : ℕ} {p : Fin n → UnitSphere} {a b : ℝ}
    (hab : a ≤ b) (h : IsCovering p a) : IsCovering p b := by
  intro x
  obtain ⟨i, hi⟩ := h x
  exact ⟨i, hi.trans hab⟩

/-- Any acute-radius covering has total cap area at least the area of the
sphere. -/
theorem surfaceArea_le_sum_closedCap_of_isCovering {n : ℕ}
    (p : Fin n → UnitSphere) {a : ℝ} (ha0 : 0 < a) (haπ2 : a < Real.pi / 2)
    (hcover : IsCovering p a) :
    4 * Real.pi ≤ (n : ℝ) * (2 * Real.pi * (1 - Real.cos a)) := by
  have hsubset : (Set.univ : Set UnitSphere) ⊆ ⋃ i ∈ Finset.univ,
      closedCap (p i) a := by
    intro x _
    obtain ⟨i, hi⟩ := hcover x
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_univ i, hi⟩⟩
  have hmeasure := measure_mono (μ := surfaceAreaMeasure) hsubset
  have hsubadd := measure_biUnion_finset_le (μ := surfaceAreaMeasure)
    Finset.univ (fun i : Fin n => closedCap (p i) a)
  have hsum : (∑ i ∈ Finset.univ, surfaceAreaMeasure (closedCap (p i) a)) =
      ENNReal.ofReal ((n : ℝ) * (2 * Real.pi * (1 - Real.cos a))) := by
    simp [surfaceAreaMeasure_closedCap_acute_ennreal ha0 haπ2]
  rw [surfaceAreaMeasure_univ_ennreal] at hmeasure
  have hfinal : ENNReal.ofReal (4 * Real.pi) ≤
      ENNReal.ofReal ((n : ℝ) * (2 * Real.pi * (1 - Real.cos a))) := by
    calc
      ENNReal.ofReal (4 * Real.pi) ≤ surfaceAreaMeasure (⋃ i ∈ Finset.univ,
          closedCap (p i) a) := hmeasure
      _ ≤ ∑ i ∈ Finset.univ, surfaceAreaMeasure (closedCap (p i) a) := hsubadd
      _ = ENNReal.ofReal ((n : ℝ) * (2 * Real.pi * (1 - Real.cos a))) := hsum
  have hcosle : Real.cos a ≤ 1 := Real.cos_le_one a
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤
    (n : ℝ) * (2 * Real.pi * (1 - Real.cos a)) by positivity)).1 hfinal

/-- The area argument gives the usual arccos lower bound for acute covers. -/
theorem areaLowerBound_of_isCovering_acute {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → UnitSphere) {a : ℝ} (ha0 : 0 < a) (haπ2 : a < Real.pi / 2)
    (hcover : IsCovering p a) :
    Real.arccos (1 - 2 / (n : ℝ)) ≤ a := by
  have harea := surfaceArea_le_sum_closedCap_of_isCovering p ha0 haπ2 hcover
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < (n : ℝ) * (2 * Real.pi) := mul_pos hnp (by positivity)
  have hdiv : (4 * Real.pi) / ((n : ℝ) * (2 * Real.pi)) ≤ 1 - Real.cos a := by
    apply (div_le_iff₀ hden).2
    nlinarith [harea]
  have hratio : (4 * Real.pi) / ((n : ℝ) * (2 * Real.pi)) = 2 / (n : ℝ) := by
    field_simp
    ring
  have hcos : Real.cos a ≤ 1 - 2 / (n : ℝ) := by
    rw [hratio] at hdiv
    linarith
  exact (Real.arccos_le_arccos hcos).trans_eq
    (Real.arccos_cos (le_of_lt ha0) (le_of_lt (lt_trans haπ2 (by nlinarith [Real.pi_pos]))))

/-- The area lower-bound angle is acute for every `n ≥ 2`. -/
theorem areaLowerBoundAngle_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.arccos (1 - 2 / (n : ℝ)) ∧
      Real.arccos (1 - 2 / (n : ℝ)) ≤ Real.pi / 2 := by
  have hnreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have harg0 : 0 ≤ 1 - 2 / (n : ℝ) := by
    have hnpos : 0 < (n : ℝ) := by positivity
    have hdiv : 2 / (n : ℝ) ≤ 1 := (div_le_one₀ hnpos).2 hnreal
    linarith
  have harglt : 1 - 2 / (n : ℝ) < 1 := by
    have hnpos : 0 < (n : ℝ) := by positivity
    have : 0 < 2 / (n : ℝ) := div_pos (by norm_num) hnpos
    linarith
  constructor
  · exact (Real.arccos_pos).2 harglt
  · calc
      Real.arccos (1 - 2 / (n : ℝ)) ≤ Real.arccos 0 :=
        Real.arccos_le_arccos harg0
      _ = Real.pi / 2 := by simp

/-- Any covering by at least two caps obeys the area lower bound, with no
restriction on the cap radius. -/
theorem areaLowerBound_of_isCovering {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → UnitSphere) {a : ℝ} (hcover : IsCovering p a) :
    Real.arccos (1 - 2 / (n : ℝ)) ≤ a := by
  let L := Real.arccos (1 - 2 / (n : ℝ))
  have hL := areaLowerBoundAngle_bounds hn
  by_contra h
  have hal : a < L := lt_of_not_ge h
  let b := (max 0 a + L) / 2
  have haMax : a ≤ max 0 a := le_max_right _ _
  have h0Max : 0 ≤ max 0 a := le_max_left _ _
  have h0b : 0 < b := by dsimp [b]; linarith [hL.1]
  have hab : a ≤ b := by dsimp [b]; linarith [haMax, h0Max]
  have hmaxL : max 0 a < L := max_lt hL.1 hal
  have hbL : b < L := by dsimp [b]; linarith
  have hbπ2 : b < Real.pi / 2 := lt_of_lt_of_le hbL hL.2
  have hacute := areaLowerBound_of_isCovering_acute (by omega) p h0b hbπ2
    (isCovering_mono_radius hab hcover)
  dsimp [L] at hacute hbL
  exact (not_lt_of_ge hacute) hbL

/-- A single spherical cap covering the whole sphere must have radius at least
`π`, witnessed by the antipode of its center. -/
theorem pi_le_radius_of_isCovering_one {p : Fin 1 → UnitSphere} {a : ℝ}
    (hcover : IsCovering p a) : Real.pi ≤ a := by
  let x : UnitSphere := ⟨-p 0, by rw [norm_neg, (p 0).property]⟩
  obtain ⟨i, hi⟩ := hcover x
  have hi0 : i = 0 := by fin_cases i; rfl
  subst i
  have hinner : inner ℝ (p 0).1 x.1 = -1 := by
    change inner ℝ (p 0).1 (-(p 0).1) = -1
    rw [inner_neg_right, real_inner_self_eq_norm_sq, (p 0).property]
    norm_num
  have hdist : geoDist (p 0) x = Real.pi := by
    rw [geoDist_eq_arccos_inner, hinner]
    norm_num [Real.arccos]
  change geoDist (p 0) x ≤ a at hi
  rw [hdist] at hi
  exact hi

/-- The area lower bound for every covering by at least one cap. -/
theorem areaLowerBound_of_isCovering_all {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → UnitSphere) {a : ℝ} (hcover : IsCovering p a) :
    Real.arccos (1 - 2 / (n : ℝ)) ≤ a := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have hone : Real.arccos (1 - 2 / ((0 + 1 : ℕ) : ℝ)) = Real.pi := by
        norm_num [Real.arccos]
      rw [hone]
      exact pi_le_radius_of_isCovering_one hcover
    | succ n =>
      have hn2 : 2 ≤ Nat.succ (Nat.succ n) := by omega
      exact areaLowerBound_of_isCovering hn2 p hcover

/-- Every finite configuration has covering radius at least the area bound. -/
theorem areaLowerBound_le_coveringRadius {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → UnitSphere) :
    Real.arccos (1 - 2 / (n : ℝ)) ≤ coveringRadius hn p :=
  areaLowerBound_of_isCovering_all hn p (isCovering_coveringRadius hn p)

/-- The optimal covering radius obeys the area lower bound for every positive
number of caps. -/
theorem areaLowerBound_le_optimalCoveringRadius {n : ℕ} (hn : 1 ≤ n) :
    Real.arccos (1 - 2 / (n : ℝ)) ≤ optimalCoveringRadius n hn := by
  unfold optimalCoveringRadius
  exact areaLowerBound_of_isCovering_all hn (optimalCoveringConfig n hn)
    (isCovering_coveringRadius hn (optimalCoveringConfig n hn))

/-- At one cap the area lower-bound angle is `π`. -/
theorem areaLowerBoundAngle_one :
    Real.arccos (1 - 2 / (1 : ℝ)) = Real.pi := by
  norm_num [Real.arccos]

/-- At two caps the area lower-bound angle is a hemisphere. -/
theorem areaLowerBoundAngle_two :
    Real.arccos (1 - 2 / (2 : ℝ)) = Real.pi / 2 := by
  norm_num [Real.arccos]

/-- At four caps the area lower-bound angle is `π/3`. -/
theorem areaLowerBoundAngle_four :
    Real.arccos (1 - 2 / (4 : ℝ)) = Real.pi / 3 := by
  have h : 1 - 2 / (4 : ℝ) = Real.cos (Real.pi / 3) := by
    norm_num [Real.cos_pi_div_three]
  rw [h]
  exact Real.arccos_cos (by positivity) (by nlinarith [Real.pi_pos])

end Geodesy.Spherical
