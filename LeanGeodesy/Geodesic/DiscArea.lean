import LeanGeodesy.Geodesic.EllipsoidDistance
import LeanGeodesy.Geodesic.PolygonArea
import LeanGeodesy.Spherical.CylinderCoordinates
import LeanGeodesy.Spherical.CapAreaAll

/-!
# The area of a geodesic circle on the ellipsoid

The points at a distance of at most `r` from a place on the ellipsoid have no area in closed form. Going through
the sphere of the parametric latitudes gives bounds.

* `area_comparison`: **a region on the ellipsoid has between `a b` and `a²` times the area of the region with
  the same longitudes and parametric latitudes on the unit sphere.**
* `geodesicDisc_area_bounds`: **the area of the geodesic circle of radius `r` lies between
  `2 π a b (1 - cos (r / a))` and `2 π a² (1 - cos (r / b))`.**

The ratio of the bounds tends to `(a / b)³` for small circles, one per cent for the Earth.
-/

namespace Geodesy.DiscArea

open Real Set MeasureTheory Geodesic SphereEllipsoid Spherical PolygonArea HEALPix
open scoped ENNReal

variable (E : ReferenceEllipsoid)

/-- The sine of the parametric latitude. -/
noncomputable def parSin (φ : ℝ) : ℝ := sin (parametricLatitude E φ)

/-- Its derivative. -/
noncomputable def parSinDeriv (φ : ℝ) : ℝ := E.b / E.a * (cos φ / √(1 - E.e2 * sin φ ^ 2) ^ 3)

variable {φ : ℝ}

theorem cos_parametricLatitude_eq (h : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    cos (parametricLatitude E φ) = cos φ / √(1 - E.e2 * sin φ ^ 2) := by
  have ha := E.a_pos
  have hc := cos_pos_of_mem_Ioo h
  have hW := E.one_sub_e2_sin_sq_pos φ
  have hb := E.b_sq
  have h1 : 1 + (E.b / E.a * tan φ) ^ 2 = (1 - E.e2 * sin φ ^ 2) / cos φ ^ 2 := by
    rw [tan_eq_sin_div_cos, mul_pow, div_pow, div_pow, hb]
    field_simp
    linear_combination sin_sq_add_cos_sq φ
  rw [parametricLatitude, cos_arctan, h1, sqrt_div hW.le, sqrt_sq hc.le, one_div_div]

theorem hasDerivAt_parSin (h : φ ∈ Ioo (-(π / 2)) (π / 2)) : HasDerivAt (parSin E) (parSinDeriv E φ) φ := by
  have ha := E.a_pos
  have hc := cos_pos_of_mem_Ioo h
  have hW := sqrt_pos.mpr (E.one_sub_e2_sin_sq_pos φ)
  have h1 : 1 + (E.b / E.a * tan φ) ^ 2 = (cos (parametricLatitude E φ) ^ 2)⁻¹ := by
    rw [parametricLatitude, cos_sq_arctan, one_div, inv_inv]
  have hd := (((hasDerivAt_tan hc.ne').const_mul (E.b / E.a)).arctan).sin
  refine hd.congr_deriv ?_
  change cos (parametricLatitude E φ) * _ = _
  rw [h1, cos_parametricLatitude_eq E h, parSinDeriv]
  field_simp

theorem parSinDeriv_pos (h : φ ∈ Ioo (-(π / 2)) (π / 2)) : 0 < parSinDeriv E φ := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hc := cos_pos_of_mem_Ioo h
  have hW := sqrt_pos.mpr (E.one_sub_e2_sin_sq_pos φ)
  unfold parSinDeriv; positivity

/-- The area element of the ellipsoid against that of the sphere. -/
theorem density_bounds (h : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    E.a * E.b * parSinDeriv E φ ≤ density E φ ∧ density E φ ≤ E.a ^ 2 * parSinDeriv E φ := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hc := cos_pos_of_mem_Ioo h
  have hW0 := E.one_sub_e2_sin_sq_pos φ
  have hW := sqrt_pos.mpr hW0
  have hW2 := sq_sqrt hW0.le
  have hb2 := E.b_sq
  have hd := parSinDeriv_pos E h
  have e : density E φ = E.a * E.b / √(1 - E.e2 * sin φ ^ 2) * parSinDeriv E φ := by
    rw [density_eq, ← hW2, parSinDeriv, ← hb2]
    rw [hW2]
    field_simp
    rw [show √(1 - E.e2 * sin φ ^ 2) ^ 4 = (√(1 - E.e2 * sin φ ^ 2) ^ 2) ^ 2 by ring, hW2]
  have h1 : √(1 - E.e2 * sin φ ^ 2) ≤ 1 := by
    exact sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [mul_nonneg E.e2_nonneg (sq_nonneg (sin φ))]⟩
  have h2 : E.b / E.a ≤ √(1 - E.e2 * sin φ ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, hb2, mul_div_cancel_left₀ _ (by positivity)]
    nlinarith [E.e2_nonneg, sin_sq_le_one φ]
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hd.le
    rw [le_div_iff₀ hW]; nlinarith [mul_pos ha hb]
  · refine mul_le_mul_of_nonneg_right ?_ hd.le
    rw [div_le_iff₀ hW]
    rw [div_le_iff₀ ha] at h2
    nlinarith

theorem injOn_parSin : InjOn (parSin E) (Ioo (-(π / 2)) (π / 2)) := by
  refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (hasDerivAt_parSin E hx).continuousAt.continuousWithinAt) fun x hx => ?_).injOn
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_parSin E hx).deriv]; exact parSinDeriv_pos E hx

theorem image_parSin : parSin E '' Ioo (-(π / 2)) (π / 2) = Ioo (-1) 1 := by
  have ha := E.a_pos
  have hb := E.b_pos
  ext s
  constructor
  · rintro ⟨x, -, rfl⟩
    have h := parametricLatitude_mem_Ioo E x
    have h1 := cos_pos_of_mem_Ioo h
    have h2 := sin_sq_add_cos_sq (parametricLatitude E x)
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (by rw [parSin]; nlinarith))
  · intro hs
    refine ⟨arctan (E.a / E.b * tan (arcsin s)), ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩, ?_⟩
    rw [parSin, parametricLatitude, tan_arctan, ← mul_assoc, div_mul_div_cancel₀ ha.ne', div_self hb.ne', one_mul,
      arctan_tan (by linarith [neg_pi_div_two_lt_arcsin.mpr hs.1]) (arcsin_lt_pi_div_two.mpr hs.2),
      sin_arcsin hs.1.le hs.2.le]

/-- Longitudes and latitudes. -/
def places : Set (ℝ × ℝ) := Ioo (-π) π ×ˢ Ioo (-(π / 2)) (π / 2)

theorem measurableSet_places : MeasurableSet places := measurableSet_Ioo.prod measurableSet_Ioo

theorem continuousOn_parSin : ContinuousOn (parSin E) (Ioo (-(π / 2)) (π / 2)) := fun _ hx =>
  (hasDerivAt_parSin E hx).continuousAt.continuousWithinAt

theorem measurable_parSin : Measurable (parSin E) := by
  have h : Measurable tan := by
    rw [show tan = fun x => sin x / cos x from funext tan_eq_sin_div_cos]; fun_prop
  exact measurable_sin.comp (continuous_arctan.measurable.comp (measurable_const.mul h))

/-- The places whose points with parametric latitudes on the unit sphere lie in `A`. -/
def placesOf (A : Set UnitSphere) : Set (ℝ × ℝ) := places ∩ {p | cylinderPoint (p.1, parSin E p.2) ∈ A}

theorem measurableSet_placesOf {A : Set UnitSphere} (hA : MeasurableSet A) : MeasurableSet (placesOf E A) :=
  measurableSet_places.inter ((continuous_cylinderPoint.measurable.comp
    (measurable_fst.prodMk ((measurable_parSin E).comp measurable_snd))) hA)

theorem measurable_parSinDeriv : Measurable (parSinDeriv E) := by unfold parSinDeriv; fun_prop

/-- The area on the unit sphere as an integral over longitude and geodetic latitude. -/
theorem surfaceArea_eq_lintegral {A : Set UnitSphere} (hA : MeasurableSet A) :
    surfaceAreaMeasure A = ∫⁻ p in placesOf E A, ENNReal.ofReal (parSinDeriv E p.2) := by
  have hcm := continuous_cylinderPoint.measurable
  have hP : MeasurableSet (cylinderPoint ⁻¹' A) := hcm hA
  have hf := (measurable_one (α := ℝ≥0∞) (β := ℝ × ℝ)).indicator hP
  rw [← map_cylinder, Measure.map_apply hcm hA, ← lintegral_indicator_one hP, Spherical.cylinder,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]
  have h1 : ∀ lam : ℝ, ∫⁻ s in Ioo (-1 : ℝ) 1, (cylinderPoint ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) (lam, s) =
      ∫⁻ φ in Ioo (-(π / 2)) (π / 2), ENNReal.ofReal (parSinDeriv E φ) *
        (cylinderPoint ⁻¹' A).indicator 1 (lam, parSin E φ) := fun lam => by
    rw [← image_parSin E, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun x hx => (hasDerivAt_parSin E hx).hasDerivWithinAt) (injOn_parSin E)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [abs_of_pos (parSinDeriv_pos E hx)]
  have hg : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (parSinDeriv E p.2) *
      (cylinderPoint ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, parSin E p.2) :=
    (((measurable_parSinDeriv E).comp measurable_snd).ennreal_ofReal).mul
      (hf.comp (measurable_fst.prodMk ((measurable_parSin E).comp measurable_snd)))
  simp only [h1]
  rw [← lintegral_prod _ hg.aemeasurable, Measure.prod_restrict]
  change ∫⁻ p in places, _ = ∫⁻ p in placesOf E A, _
  have hQ : MeasurableSet {p : ℝ × ℝ | cylinderPoint (p.1, parSin E p.2) ∈ A} :=
    (hcm.comp (measurable_fst.prodMk ((measurable_parSin E).comp measurable_snd))) hA
  rw [placesOf, inter_comm, ← Measure.restrict_restrict hQ, ← lintegral_indicator hQ]
  refine lintegral_congr fun p => ?_
  by_cases h : cylinderPoint (p.1, parSin E p.2) ∈ A
  · rw [indicator_of_mem (show (p.1, parSin E p.2) ∈ cylinderPoint ⁻¹' A from h),
      indicator_of_mem (show p ∈ {p : ℝ × ℝ | cylinderPoint (p.1, parSin E p.2) ∈ A} from h)]; simp
  · rw [indicator_of_notMem (show (p.1, parSin E p.2) ∉ cylinderPoint ⁻¹' A from h),
      indicator_of_notMem (show p ∉ {p : ℝ × ℝ | cylinderPoint (p.1, parSin E p.2) ∈ A} from h)]; simp

theorem ellipsoidArea_eq_lintegral {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    E.ellipsoidArea {q | (q 0, q 1) ∈ D} = ∫⁻ p in D, ENNReal.ofReal (density E p.2) := by
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (density E p.2) :=
    ((continuous_density E).measurable.comp measurable_snd).ennreal_ofReal
  rw [← (volume_preserving_finTwoArrow ℝ).setLIntegral_comp_preimage hD hm]
  rfl

/-- **Areas on the ellipsoid and on the unit sphere with the parametric latitudes.** -/
theorem area_comparison {A : Set UnitSphere} (hA : MeasurableSet A) :
    ENNReal.ofReal (E.a * E.b) * surfaceAreaMeasure A ≤ E.ellipsoidArea {q | (q 0, q 1) ∈ placesOf E A} ∧
      E.ellipsoidArea {q | (q 0, q 1) ∈ placesOf E A} ≤ ENNReal.ofReal (E.a ^ 2) * surfaceAreaMeasure A := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hm := measurableSet_placesOf E hA
  rw [ellipsoidArea_eq_lintegral E hm, surfaceArea_eq_lintegral E hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · refine setLIntegral_mono' hm fun p hp => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (density_bounds E hp.1.2).1
  · refine setLIntegral_mono' hm fun p hp => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (density_bounds E hp.1.2).2

/-- The places at a distance of at most `r` along the ellipsoid. -/
def geodesicDisc (φ₀ lam₀ r : ℝ) : Set R2 :=
  {q | (q 0, q 1) ∈ places ∧ ellipsoidDist E φ₀ lam₀ (q 1) (q 0) ≤ r}

/-- **The area of a geodesic circle on the ellipsoid.** -/
theorem geodesicDisc_area_bounds {φ₀ : ℝ} (h₀ : φ₀ ∈ Ioo (-(π / 2)) (π / 2)) (lam₀ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ E.b * π) :
    2 * π * (E.a * E.b) * (1 - cos (r / E.a)) ≤ (E.ellipsoidArea (geodesicDisc E φ₀ lam₀ r)).toReal ∧
      (E.ellipsoidArea (geodesicDisc E φ₀ lam₀ r)).toReal ≤ 2 * π * E.a ^ 2 * (1 - cos (r / E.b)) := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hba := E.b_le_a
  have hpi := pi_pos
  let c : UnitSphere := ⟨direction (parametricLatitude E φ₀) lam₀, norm_direction _ _⟩
  have hgeo : ∀ p ∈ places, geoDist c (cylinderPoint (p.1, parSin E p.2)) =
      centralAngle (parametricLatitude E φ₀) lam₀ (parametricLatitude E p.2) p.1 := fun p _ => by
    have h := parametricLatitude_mem_Ioo E p.2
    change InnerProductGeometry.angle _ (direction (arcsin (sin (parametricLatitude E p.2))) p.1) = _
    rw [arcsin_sin h.1.le h.2.le]; rfl
  have s1 : {q : R2 | (q 0, q 1) ∈ placesOf E (closedCap c (r / E.a))} ⊆ geodesicDisc E φ₀ lam₀ r := by
    rintro q ⟨hq, h⟩
    refine ⟨hq, (ellipsoidDist_bounds_parametric E h₀ hq.2 _ _).2.trans ?_⟩
    have h' : geoDist c (cylinderPoint (q 0, parSin E (q 1))) ≤ r / E.a := h
    rw [hgeo _ hq, le_div_iff₀ ha] at h'
    linarith
  have s2 : geodesicDisc E φ₀ lam₀ r ⊆ {q : R2 | (q 0, q 1) ∈ placesOf E (closedCap c (r / E.b))} := by
    rintro q ⟨hq, h⟩
    refine ⟨hq, ?_⟩
    change geoDist c (cylinderPoint (q 0, parSin E (q 1))) ≤ r / E.b
    rw [hgeo _ hq, le_div_iff₀ hb]
    have := (ellipsoidDist_bounds_parametric E h₀ hq.2 lam₀ (q 0)).1
    linarith
  have hb1 : r / E.b ≤ π := by rw [div_le_iff₀ hb]; linarith
  have ha1 : r / E.a ≤ π := (div_le_div_of_nonneg_left hr hb hba).trans hb1
  have hcap : ∀ x : ℝ, 0 ≤ 1 - cos x := fun x => by linarith [cos_le_one x]
  have l1 := (area_comparison E (measurableSet_closedCap c (r / E.a))).1.trans (lintegral_mono_set s1)
  have l2 := (lintegral_mono_set s2).trans (area_comparison E (measurableSet_closedCap c (r / E.b))).2
  rw [surfaceAreaMeasure_closedCap_ennreal (by positivity) ha1, ← ENNReal.ofReal_mul (by positivity)] at l1
  rw [surfaceAreaMeasure_closedCap_ennreal (by positivity) hb1, ← ENNReal.ofReal_mul (by positivity)] at l2
  change _ ≤ E.ellipsoidArea (geodesicDisc E φ₀ lam₀ r) at l1
  change E.ellipsoidArea (geodesicDisc E φ₀ lam₀ r) ≤ _ at l2
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top l2
  constructor
  · have := (ENNReal.ofReal_le_iff_le_toReal hf).mp l1
    linarith
  · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top l2
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hcap _)))] at this
    linarith

end Geodesy.DiscArea
