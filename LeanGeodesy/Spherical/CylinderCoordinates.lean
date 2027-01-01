import LeanGeodesy.Spherical.CartesianVolume
import LeanGeodesy.Spherical.SurfaceMeasure
import LeanGeodesy.Geodesic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Uniform points on the sphere from longitude and the sine of the latitude

To draw a point of the sphere at random, programs draw the longitude and the *sine* of the latitude uniformly.

* `lintegral_spherical`: an integral over the space in the radius, the longitude and the sine of the latitude,
  with the factor `r²`.
* `map_cylinder`: **the surface measure is the image of the Lebesgue measure on longitude and sine.**
* `surfaceArea_cell_inter`: **so in a cell of longitudes and latitudes the area of a region is the area of its
  preimage in the rectangle, and the share of uniform points that hit it is its share of the area.**
-/

namespace Geodesy.Spherical

open Real Set MeasureTheory Geodesic
open scoped ENNReal

/-- The point with longitude `p.1` and sine of the latitude `p.2`. -/
noncomputable def cylinderPoint (p : ℝ × ℝ) : UnitSphere := ⟨direction (arcsin p.2) p.1, norm_direction _ _⟩

/-- The half plane `(z, ρ)` from the radius and the sine. -/
noncomputable def halfPlane (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * p.2, p.1 * √(1 - p.2 ^ 2))

noncomputable def halfPlaneDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![p.2, p.1; √(1 - p.2 ^ 2), -(p.1 * p.2 / √(1 - p.2 ^ 2))])

/-- Radii and sines. -/
def radiusSine : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-1) 1

theorem one_sub_sq_pos {s : ℝ} (h : s ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - s ^ 2 := by nlinarith [h.1, h.2]

theorem hasFDerivAt_halfPlane {p : ℝ × ℝ} (hp : p ∈ radiusSine) : HasFDerivAt halfPlane (halfPlaneDeriv p) p := by
  have h := one_sub_sq_pos hp.2
  have hs : HasDerivAt (fun s : ℝ => √(1 - s ^ 2)) (-(p.2 / √(1 - p.2 ^ 2))) p.2 := by
    refine (((hasDerivAt_pow 2 p.2).const_sub 1).sqrt h.ne').congr_deriv ?_
    have := (sqrt_pos.mpr h).ne'
    field_simp
    norm_num
  rw [halfPlaneDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul (hs.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp [mul_div_assoc]

theorem det_halfPlaneDeriv {p : ℝ × ℝ} (hp : p ∈ radiusSine) :
    |(halfPlaneDeriv p).det| = p.1 / √(1 - p.2 ^ 2) := by
  have h := one_sub_sq_pos hp.2
  have h1 : 0 < p.1 := hp.1
  have h2 := sqrt_pos.mpr h
  have h3 := sq_sqrt h.le
  have : (halfPlaneDeriv p).det = -(p.1 / √(1 - p.2 ^ 2)) := by
    rw [halfPlaneDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
    field_simp
    linear_combination -h3
  rw [this, abs_neg, abs_of_pos (by positivity)]

theorem injOn_halfPlane : InjOn halfPlane radiusSine := by
  rintro ⟨r, s⟩ hp ⟨r', s'⟩ hp' h
  have h1 : r * s = r' * s' := congrArg Prod.fst h
  have h2 : r * √(1 - s ^ 2) = r' * √(1 - s' ^ 2) := congrArg Prod.snd h
  have hr : 0 < r := hp.1
  have hr' : 0 < r' := hp'.1
  have e1 := sq_sqrt (one_sub_sq_pos hp.2).le
  have e2 := sq_sqrt (one_sub_sq_pos hp'.2).le
  simp only at e1 e2
  have h3 : r ^ 2 = r' ^ 2 := by
    have a : (r * s) ^ 2 + (r * √(1 - s ^ 2)) ^ 2 = r ^ 2 := by rw [mul_pow, mul_pow, e1]; ring
    have b : (r' * s') ^ 2 + (r' * √(1 - s' ^ 2)) ^ 2 = r' ^ 2 := by rw [mul_pow, mul_pow, e2]; ring
    rw [← a, ← b, h1, h2]
  have h4 : r = r' := (pow_left_inj₀ hr.le hr'.le two_ne_zero).mp h3
  subst h4
  rw [mul_left_cancel₀ hr.ne' h1]

theorem image_halfPlane : halfPlane '' radiusSine = univ ×ˢ Ioi 0 := by
  ext ⟨z, ρ⟩
  constructor
  · rintro ⟨⟨r, s⟩, hp, h⟩
    rw [← h]
    exact ⟨mem_univ _, mul_pos hp.1 (sqrt_pos.mpr (one_sub_sq_pos hp.2))⟩
  · rintro ⟨-, hρ⟩
    have hρ' : 0 < ρ := hρ
    have hr : 0 < √(z ^ 2 + ρ ^ 2) := sqrt_pos.mpr (by positivity)
    have hr2 : √(z ^ 2 + ρ ^ 2) ^ 2 = z ^ 2 + ρ ^ 2 := sq_sqrt (by positivity)
    have hz : |z / √(z ^ 2 + ρ ^ 2)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, div_pow, hr2, div_lt_one (by positivity)]
      linarith [pow_pos hρ' 2]
    refine ⟨(√(z ^ 2 + ρ ^ 2), z / √(z ^ 2 + ρ ^ 2)), ⟨hr, abs_lt.mp hz⟩, ?_⟩
    have : 1 - (z / √(z ^ 2 + ρ ^ 2)) ^ 2 = (ρ / √(z ^ 2 + ρ ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hr2]; field_simp; ring
    simp only [halfPlane, this, sqrt_sq (div_nonneg hρ'.le hr.le)]
    congr 1 <;> field_simp

theorem measurableSet_radiusSine : MeasurableSet radiusSine := measurableSet_Ioi.prod measurableSet_Ioo

theorem lintegral_halfPlane (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in univ ×ˢ Ioi 0, g q = ∫⁻ p in radiusSine, ENNReal.ofReal (p.1 / √(1 - p.2 ^ 2)) * g (halfPlane p) := by
  rw [← image_halfPlane, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_radiusSine
    (fun p hp => (hasFDerivAt_halfPlane hp).hasFDerivWithinAt) injOn_halfPlane]
  exact setLIntegral_congr_fun measurableSet_radiusSine fun p hp => by rw [det_halfPlaneDeriv hp]

/-- **Integrals in the radius, the longitude and the sine of the latitude.** -/
theorem lintegral_spherical {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ lam in Ioo (-π) π, ∫⁻ p in radiusSine,
      ENNReal.ofReal (p.1 ^ 2) * f (p.1 • (cylinderPoint (lam, p.2)).1) := by
  let e : ℝ × ℝ → E2 := fun w => !₂[w.1, w.2]
  have hem : Measurable e := by fun_prop
  have he : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure E2) :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hs : Measurable splitE3.symm := splitE3.symm.measurable
  have h1 : ∫⁻ x, f x = ∫⁻ z, ∫⁻ w : ℝ × ℝ, f (splitE3.symm (e w, z)) := by
    rw [← (measurePreserving_splitE3.symm).lintegral_comp hf]
    refine (lintegral_prod_symm' (fun q : E2 × ℝ => f (splitE3.symm q)) (hf.comp hs)).trans
      (lintegral_congr fun z => ?_)
    exact (he.lintegral_comp (f := fun w => f (splitE3.symm (w, z)))
      (hf.comp (hs.comp (measurable_id.prodMk measurable_const)))).symm
  have h2 : ∀ z, ∫⁻ w : ℝ × ℝ, f (splitE3.symm (e w, z)) =
      ∫⁻ lam in Ioo (-π) π, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * f (splitE3.symm (e (ρ * cos lam, ρ * sin lam), z)) := by
    intro z
    rw [← lintegral_comp_polarCoord_symm]
    change ∫⁻ p in Ioi 0 ×ˢ Ioo (-π) π, _ = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm']
    · rfl
    · refine (measurable_fst.ennreal_ofReal).mul (hf.comp (hs.comp ((hem.comp ?_).prodMk measurable_const)))
      exact continuous_polarCoord_symm.measurable
  rw [h1]
  simp only [h2]
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal q.2 * f (splitE3.symm (e (q.2 * cos q.1.2, q.2 * sin q.1.2), q.1.1)) := by
    refine (measurable_snd.ennreal_ofReal).mul (hf.comp (hs.comp ((hem.comp ?_).prodMk ?_))) <;> fun_prop
  rw [lintegral_lintegral_swap (by exact (Measurable.lintegral_prod_right' hm).aemeasurable)]
  refine lintegral_congr fun lam => ?_
  have h3 := lintegral_halfPlane fun q => ENNReal.ofReal q.2 *
    f (splitE3.symm (e (q.2 * cos lam, q.2 * sin lam), q.1))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod] at h3
  · rw [h3]
    refine setLIntegral_congr_fun measurableSet_radiusSine fun p hp => ?_
    have h := one_sub_sq_pos hp.2
    have h1 : 0 < p.1 := hp.1
    have h2 := sqrt_pos.mpr h
    have hv : splitE3.symm (e ((halfPlane p).2 * cos lam, (halfPlane p).2 * sin lam), (halfPlane p).1) =
        p.1 • (cylinderPoint (lam, p.2)).1 := by
      apply splitE3.injective
      rw [MeasurableEquiv.apply_symm_apply]
      have hc : cos (arcsin p.2) = √(1 - p.2 ^ 2) := cos_arcsin _
      have hs : sin (arcsin p.2) = p.2 := sin_arcsin hp.2.1.le hp.2.2.le
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp [e, halfPlane, cylinderPoint, direction, vec3, hc] <;> ring
      · simp [halfPlane, cylinderPoint, direction, vec3, hs]
    simp only [hv]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp only [halfPlane]
    field_simp
  · refine ((measurable_snd.ennreal_ofReal).mul (hf.comp (hs.comp ((hem.comp ?_).prodMk ?_)))).aemeasurable <;> fun_prop

theorem smul_mem_cone_iff (A : Set UnitSphere) (u : UnitSphere) {r : ℝ} (hr : 0 < r) :
    r • u.1 ∈ unitSphereRadialCone A ↔ r < 1 ∧ u ∈ A := by
  constructor
  · intro h
    obtain ⟨t, ht, y, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩ := Set.mem_smul.mp h
    have h' : t • w.1 = r • u.1 := h
    have hn := congrArg norm h'
    rw [norm_smul, norm_smul, w.2, u.2, mul_one, mul_one, norm_of_nonneg ht.1.le, norm_of_nonneg hr.le] at hn
    subst hn
    have : w = u := Subtype.ext (smul_right_injective _ hr.ne' h')
    exact ⟨ht.2, this ▸ hw⟩
  · rintro ⟨h1, h2⟩
    exact Set.mem_smul.mpr ⟨r, ⟨hr, h1⟩, u.1, ⟨_, ⟨u, h2, rfl⟩, rfl⟩, rfl⟩

theorem continuous_cylinderPoint : Continuous cylinderPoint := by
  refine Continuous.subtype_mk ?_ _
  have : ∀ x y z : ℝ × ℝ → ℝ, Continuous x → Continuous y → Continuous z → Continuous fun p => vec3 (x p) (y p) (z p) :=
    fun x y z hx hy hz => by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
  have ha : Continuous fun p : ℝ × ℝ => arcsin p.2 := continuous_arcsin.comp continuous_snd
  exact this _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)

/-- Longitudes and sines. -/
def cylinder : Set (ℝ × ℝ) := Ioo (-π) π ×ˢ Ioo (-1) 1

theorem lintegral_sq_Ioo : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  · norm_num
  · exact ((continuous_pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall fun r => sq_nonneg r

/-- **The surface measure comes from longitude and sine.** -/
theorem map_cylinder : Measure.map cylinderPoint (volume.restrict cylinder) = surfaceAreaMeasure := by
  have hcm := continuous_cylinderPoint.measurable
  refine Measure.ext fun A hA => ?_
  have hP : MeasurableSet (cylinderPoint ⁻¹' A) := hcm hA
  have hK := measurableSet_unitSphereRadialCone A hA
  rw [Measure.map_apply hcm hA, surfaceAreaMeasure_apply_eq_three_mul_volume A hA, ← lintegral_indicator_one hK,
    lintegral_spherical (measurable_one.indicator hK)]
  have h1 : ∀ lam : ℝ, ∫⁻ p in radiusSine, ENNReal.ofReal (p.1 ^ 2) *
      (unitSphereRadialCone A).indicator 1 (p.1 • (cylinderPoint (lam, p.2)).1) =
      ENNReal.ofReal (1 / 3) * ∫⁻ s in Ioo (-1 : ℝ) 1, (cylinderPoint ⁻¹' A).indicator 1 (lam, s) := by
    intro lam
    have e : ∀ p ∈ radiusSine, ENNReal.ofReal (p.1 ^ 2) *
        (unitSphereRadialCone A).indicator (1 : E3 → ℝ≥0∞) (p.1 • (cylinderPoint (lam, p.2)).1) =
        (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 2)) p.1 *
          (cylinderPoint ⁻¹' A).indicator 1 (lam, p.2) := by
      intro p hp
      have h0 : 0 < p.1 := hp.1
      have hiff := smul_mem_cone_iff A (cylinderPoint (lam, p.2)) h0
      by_cases c1 : p.1 < 1 <;> by_cases c2 : cylinderPoint (lam, p.2) ∈ A
      · rw [indicator_of_mem (hiff.mpr ⟨c1, c2⟩), indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨h0, c1⟩),
          indicator_of_mem (show (lam, p.2) ∈ cylinderPoint ⁻¹' A from c2)]; rfl
      · rw [indicator_of_notMem fun h => c2 (hiff.mp h).2,
          indicator_of_notMem (show (lam, p.2) ∉ cylinderPoint ⁻¹' A from c2)]; simp
      · rw [indicator_of_notMem fun h => c1 (hiff.mp h).1,
          indicator_of_notMem (show p.1 ∉ Ioo (0 : ℝ) 1 from fun h => c1 h.2)]; simp
      · rw [indicator_of_notMem fun h => c1 (hiff.mp h).1,
          indicator_of_notMem (show p.1 ∉ Ioo (0 : ℝ) 1 from fun h => c1 h.2)]; simp
    rw [setLIntegral_congr_fun measurableSet_radiusSine e, radiusSine, Measure.volume_eq_prod,
      ← Measure.prod_restrict,
      lintegral_prod_mul (f := (Ioo (0 : ℝ) 1).indicator fun r => ENNReal.ofReal (r ^ 2))
        (g := fun s => (cylinderPoint ⁻¹' A).indicator 1 (lam, s))]
    · congr 1
      rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioi_self), lintegral_sq_Ioo]
    · exact ((by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2)).indicator measurableSet_Ioo).aemeasurable
    · exact ((measurable_one.indicator hP).comp measurable_prodMk_left).aemeasurable
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    show (3 : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul]
  have h2 := lintegral_indicator_one (μ := volume.restrict cylinder) hP
  rw [← h2, cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (measurable_one.indicator hP).aemeasurable]

theorem injOn_cylinderPoint : InjOn cylinderPoint cylinder := by
  rintro ⟨l, s⟩ hp ⟨l', s'⟩ hp' h
  have h0 : direction (arcsin s) l = direction (arcsin s') l' := congrArg Subtype.val h
  have hs1 : sin (arcsin s) = s := sin_arcsin hp.2.1.le hp.2.2.le
  have hs2 : sin (arcsin s') = s' := sin_arcsin hp'.2.1.le hp'.2.2.le
  have e2 : s = s' := by
    have := congrArg (fun x : E3 => x 2) h0
    simpa only [direction, vec3_2, hs1, hs2] using this
  subst e2
  have hc : 0 < cos (arcsin s) := by rw [cos_arcsin]; exact sqrt_pos.mpr (one_sub_sq_pos hp.2)
  have e0 := congrArg (fun x : E3 => x 0) h0
  have e1 := congrArg (fun x : E3 => x 1) h0
  simp only [direction, vec3_0, vec3_1] at e0 e1
  have c0 := mul_left_cancel₀ hc.ne' e0
  have c1 := mul_left_cancel₀ hc.ne' e1
  have : l = l' := by
    have h1 := Complex.arg_cos_add_sin_mul_I (show l ∈ Ioc (-π) π from ⟨hp.1.1, hp.1.2.le⟩)
    have h2 := Complex.arg_cos_add_sin_mul_I (show l' ∈ Ioc (-π) π from ⟨hp'.1.1, hp'.1.2.le⟩)
    rw [← h1, ← h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, c0, c1, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [this]

/-- **The area of a region inside a cell** of longitudes and sines is the area of its preimage in the
rectangle. -/
theorem surfaceArea_cell_inter {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) (hRc : R ⊆ cylinder) {A : Set UnitSphere}
    (hA : MeasurableSet A) :
    surfaceAreaMeasure (cylinderPoint '' R ∩ A) = volume (R ∩ cylinderPoint ⁻¹' A) := by
  have hcm := continuous_cylinderPoint.measurable
  have hI : MeasurableSet (cylinderPoint '' R) := hR.image_of_measurable_injOn hcm (injOn_cylinderPoint.mono hRc)
  rw [← map_cylinder, Measure.map_apply hcm (hI.inter hA), Measure.restrict_apply (hcm (hI.inter hA))]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨⟨q, hq, h⟩, hp⟩, hc⟩
    exact ⟨injOn_cylinderPoint (hRc hq) hc h ▸ hq, hp⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨⟨p, hp, rfl⟩, h⟩, hRc hp⟩

/-- **The estimate from uniform longitudes and sines**: the share of the rectangle that falls into `A`, times
`(λ₂ - λ₁) (s₂ - s₁)`, is the area of the part of `A` in the cell. -/
theorem share_mul_cell {l₁ l₂ s₁ s₂ : ℝ} (hl : l₁ < l₂) (hs : s₁ < s₂) (h1 : -π ≤ l₁) (h2 : l₂ ≤ π) (h3 : -1 ≤ s₁)
    (h4 : s₂ ≤ 1) {A : Set UnitSphere} (hA : MeasurableSet A) :
    (l₂ - l₁) * (s₂ - s₁) *
        (volume.real (Ioo l₁ l₂ ×ˢ Ioo s₁ s₂ ∩ cylinderPoint ⁻¹' A) / volume.real (Ioo l₁ l₂ ×ˢ Ioo s₁ s₂)) =
      surfaceAreaMeasure.real (cylinderPoint '' (Ioo l₁ l₂ ×ˢ Ioo s₁ s₂) ∩ A) := by
  have hv : volume.real (Ioo l₁ l₂ ×ˢ Ioo s₁ s₂) = (l₂ - l₁) * (s₂ - s₁) := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, volume_Ioo, volume_Ioo, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  have h0 : (l₂ - l₁) * (s₂ - s₁) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [hv, mul_div_cancel₀ _ h0, Measure.real, Measure.real, surfaceArea_cell_inter
    (measurableSet_Ioo.prod measurableSet_Ioo) (prod_mono (Ioo_subset_Ioo h1 h2) (Ioo_subset_Ioo h3 h4)) hA]

end Geodesy.Spherical
