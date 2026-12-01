import LeanGeodesy.Spherical.CapAreaAll

/-!
# Spherical hemispheres and lunes

Basic measurable and boundary properties for intersections of two hemispheres.
The exact area formula is developed in subsequent sections of the research
program.
-/

namespace Geodesy.Spherical

open Real Set MeasureTheory

/-- The closed hemisphere whose inward unit normal is `u`. -/
def closedHemisphere (u : UnitSphere) : Set UnitSphere :=
  {x | 0 ≤ inner ℝ u.1 x.1}

/-- The open hemisphere whose inward unit normal is `u`. -/
def openHemisphere (u : UnitSphere) : Set UnitSphere :=
  {x | 0 < inner ℝ u.1 x.1}

/-- The closed spherical lune cut out by two inward unit normals. -/
def sphericalLune (u v : UnitSphere) : Set UnitSphere :=
  closedHemisphere u ∩ closedHemisphere v

/-- The open spherical lune cut out by two inward unit normals. -/
def openSphericalLune (u v : UnitSphere) : Set UnitSphere :=
  openHemisphere u ∩ openHemisphere v

/-- The one-sided region where the first normal has positive sign and the
second has negative sign. -/
def hemisphereDisagreement (u v : UnitSphere) : Set UnitSphere :=
  {x | 0 < inner ℝ u.1 x.1 ∧ inner ℝ v.1 x.1 < 0}

theorem mem_hemisphereDisagreement (u v : UnitSphere) (x : UnitSphere) :
    x ∈ hemisphereDisagreement u v ↔
      0 < inner ℝ u.1 x.1 ∧ inner ℝ v.1 x.1 < 0 := Iff.rfl

theorem hemisphereDisagreement_eq_openSphericalLune (u v : UnitSphere) :
    hemisphereDisagreement u v = openSphericalLune u (antipode v) := by
  ext x
  change (0 < inner ℝ u.1 x.1 ∧ inner ℝ v.1 x.1 < 0) ↔
    (0 < inner ℝ u.1 x.1 ∧ 0 < inner ℝ (antipode v).1 x.1)
  rw [show (antipode v).1 = -v.1 by rfl, inner_neg_left]
  simp only [neg_pos]

theorem hemisphereDisagreement_self (u : UnitSphere) :
    hemisphereDisagreement u u = ∅ := by
  ext x
  change (0 < inner ℝ u.1 x.1 ∧ inner ℝ u.1 x.1 < 0) ↔ False
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (lt_irrefl _ (lt_trans h₁ h₂)).elim
  · intro h
    exact h.elim


@[simp] theorem antipode_antipode (u : UnitSphere) : antipode (antipode u) = u := by
  apply Subtype.ext
  simp [antipode]

theorem hemisphereDisagreement_antipode (u : UnitSphere) :
    hemisphereDisagreement u (antipode u) = openHemisphere u := by
  ext x
  change (0 < inner ℝ u.1 x.1 ∧ inner ℝ (antipode u).1 x.1 < 0) ↔
    0 < inner ℝ u.1 x.1
  rw [show (antipode u).1 = -u.1 by rfl, inner_neg_left]
  simp

theorem surfaceAreaMeasure_hemisphereDisagreement_self (u : UnitSphere) :
    surfaceAreaMeasure (hemisphereDisagreement u u) = 0 := by
  rw [hemisphereDisagreement_self]
  simp


theorem closedHemisphere_eq_closedCap (u : UnitSphere) :
    closedHemisphere u = closedCap u (Real.pi / 2) := by
  rw [closedCap_eq_inner (by positivity) (by linarith [Real.pi_pos])]
  ext x
  simp [closedHemisphere, Real.cos_pi_div_two]

theorem openHemisphere_eq_openCap (u : UnitSphere) :
    openHemisphere u = openCap u (Real.pi / 2) := by
  rw [openCap_eq_inner (by positivity) (by linarith [Real.pi_pos])]
  ext x
  simp [openHemisphere, Real.cos_pi_div_two]

theorem surfaceAreaMeasure_hemisphereDisagreement_antipode (u : UnitSphere) :
    surfaceAreaMeasure (hemisphereDisagreement u (antipode u)) =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [hemisphereDisagreement_antipode, openHemisphere_eq_openCap]
  rw [surfaceAreaMeasure_openCap_ennreal (c := u) (a := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos])]
  simp [Real.cos_pi_div_two]

theorem measurableSet_closedHemisphere (u : UnitSphere) :
    MeasurableSet (closedHemisphere u) := by
  rw [closedHemisphere_eq_closedCap]
  exact measurableSet_closedCap u (Real.pi / 2)

theorem measurableSet_openHemisphere (u : UnitSphere) :
    MeasurableSet (openHemisphere u) := by
  rw [openHemisphere_eq_openCap]
  exact measurableSet_openCap u (Real.pi / 2)

theorem measurableSet_sphericalLune (u v : UnitSphere) :
    MeasurableSet (sphericalLune u v) :=
  (measurableSet_closedHemisphere u).inter (measurableSet_closedHemisphere v)

theorem measurableSet_openSphericalLune (u v : UnitSphere) :
    MeasurableSet (openSphericalLune u v) :=
  (measurableSet_openHemisphere u).inter (measurableSet_openHemisphere v)

theorem measurableSet_hemisphereDisagreement (u v : UnitSphere) :
    MeasurableSet (hemisphereDisagreement u v) := by
  rw [hemisphereDisagreement_eq_openSphericalLune]
  exact measurableSet_openSphericalLune u (antipode v)

theorem preimage_hemisphereDisagreement_mapUnitSphere
    (Q : E3 ≃ₗᵢ[ℝ] E3) (u v : UnitSphere) :
    (mapUnitSphere Q) ⁻¹' hemisphereDisagreement (mapUnitSphere Q u)
      (mapUnitSphere Q v) = hemisphereDisagreement u v := by
  ext x
  change (0 < inner ℝ (mapUnitSphere Q u).1 (mapUnitSphere Q x).1 ∧
      inner ℝ (mapUnitSphere Q v).1 (mapUnitSphere Q x).1 < 0) ↔
    (0 < inner ℝ u.1 x.1 ∧ inner ℝ v.1 x.1 < 0)
  rw [inner_mapUnitSphere, inner_mapUnitSphere]

private theorem mapUnitSphere_continuous_forLune (Q : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (mapUnitSphere Q : UnitSphere → UnitSphere) := by
  exact Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _

theorem surfaceAreaMeasure_hemisphereDisagreement_mapUnitSphere
    (Q : E3 ≃ₗᵢ[ℝ] E3) (u v : UnitSphere) :
    surfaceAreaMeasure (hemisphereDisagreement (mapUnitSphere Q u)
      (mapUnitSphere Q v)) = surfaceAreaMeasure (hemisphereDisagreement u v) := by
  calc
    surfaceAreaMeasure (hemisphereDisagreement (mapUnitSphere Q u)
        (mapUnitSphere Q v)) =
        (Measure.map (mapUnitSphere Q) surfaceAreaMeasure)
          (hemisphereDisagreement (mapUnitSphere Q u) (mapUnitSphere Q v)) := by
            rw [surfaceAreaMeasure_mapUnitSphere]
    _ = surfaceAreaMeasure ((mapUnitSphere Q) ⁻¹'
        hemisphereDisagreement (mapUnitSphere Q u) (mapUnitSphere Q v)) :=
      Measure.map_apply (mapUnitSphere_continuous_forLune Q).measurable
        (measurableSet_hemisphereDisagreement _ _)
    _ = surfaceAreaMeasure (hemisphereDisagreement u v) := by
      rw [preimage_hemisphereDisagreement_mapUnitSphere]

theorem exists_mapUnitSphere_eq_of_inner_eq (u v u' v' : UnitSphere)
    (h : inner ℝ u.1 v.1 = inner ℝ u'.1 v'.1) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3,
      mapUnitSphere Q u = u' ∧ mapUnitSphere Q v = v' := by
  let Q₁ := isometryBetweenUnitSphere u u'
  let w := mapUnitSphere Q₁ v
  have hu : mapUnitSphere Q₁ u = u' := by
    apply Subtype.ext
    exact isometryBetweenUnitSphere_apply u u'
  have hw : inner ℝ u'.1 w.1 = inner ℝ u'.1 v'.1 := by
    calc
      inner ℝ u'.1 w.1 = inner ℝ (mapUnitSphere Q₁ u).1
          (mapUnitSphere Q₁ v).1 := by rw [hu]
      _ = inner ℝ u.1 v.1 := inner_mapUnitSphere Q₁ u v
      _ = inner ℝ u'.1 v'.1 := h
  let Q₂ := isometryBetweenUnitSphere w v'
  have hfixSub : u'.1 ∈ (ℝ ∙ (w.1 - v'.1))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_left, real_inner_comm u'.1 w.1, real_inner_comm u'.1 v'.1]
    linarith [hw]
  have hfix : Q₂ u'.1 = u'.1 :=
    Submodule.reflection_mem_subspace_eq_self hfixSub
  have hv : mapUnitSphere Q₂ w = v' := by
    apply Subtype.ext
    exact isometryBetweenUnitSphere_apply w v'
  refine ⟨Q₁.trans Q₂, ?_, ?_⟩
  · apply Subtype.ext
    change Q₂ (Q₁ u.1) = u'.1
    rw [isometryBetweenUnitSphere_apply u u']
    exact hfix
  · apply Subtype.ext
    change Q₂ (Q₁ v.1) = v'.1
    exact congrArg Subtype.val hv

/-- The real-valued area of the one-sided hemisphere sign-disagreement region. -/
noncomputable def hemisphereDisagreementArea (u v : UnitSphere) : ℝ :=
  (surfaceAreaMeasure (hemisphereDisagreement u v)).toReal

theorem hemisphereDisagreementArea_nonneg (u v : UnitSphere) :
    0 ≤ hemisphereDisagreementArea u v := by
  exact ENNReal.toReal_nonneg

theorem hemisphereDisagreementArea_eq_of_geoDist_eq
    (u v u' v' : UnitSphere) (h : geoDist u v = geoDist u' v') :
    hemisphereDisagreementArea u v = hemisphereDisagreementArea u' v' := by
  obtain hinner := congrArg Real.cos h
  rw [cos_geoDist, cos_geoDist] at hinner
  obtain ⟨Q, hQu, hQv⟩ := exists_mapUnitSphere_eq_of_inner_eq u v u' v' hinner
  have hmeasure := surfaceAreaMeasure_hemisphereDisagreement_mapUnitSphere Q u v
  rw [hQu, hQv] at hmeasure
  exact congrArg ENNReal.toReal hmeasure.symm

theorem hemisphereDisagreementArea_comm (u v : UnitSphere) :
    hemisphereDisagreementArea u v = hemisphereDisagreementArea v u := by
  apply hemisphereDisagreementArea_eq_of_geoDist_eq
  exact geoDist_comm u v

theorem hemisphereDisagreementArea_self (u : UnitSphere) :
    hemisphereDisagreementArea u u = 0 := by
  simp [hemisphereDisagreementArea, hemisphereDisagreement_self]

theorem hemisphereDisagreementArea_antipode (u : UnitSphere) :
    hemisphereDisagreementArea u (antipode u) = 2 * Real.pi := by
  rw [hemisphereDisagreementArea, surfaceAreaMeasure_hemisphereDisagreement_antipode]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- A unit normal moving along the great circle in the first coordinate plane. -/
noncomputable def luneArc (t : ℝ) : UnitSphere :=
  ⟨vec3 (Real.cos t) (Real.sin t) 0, by
    have hsq : ‖vec3 (Real.cos t) (Real.sin t) 0‖ ^ 2 = 1 := by
      rw [norm_vec3_sq]
      nlinarith [Real.sin_sq_add_cos_sq t]
    have hn := norm_nonneg (vec3 (Real.cos t) (Real.sin t) 0)
    nlinarith⟩

theorem inner_luneArc (s t : ℝ) :
    inner ℝ (luneArc s).1 (luneArc t).1 = Real.cos (t - s) := by
  change inner ℝ (vec3 (Real.cos s) (Real.sin s) 0)
      (vec3 (Real.cos t) (Real.sin t) 0) = Real.cos (t - s)
  rw [inner_vec3]
  rw [Real.cos_sub]
  ring

theorem luneArc_zero : (luneArc 0).1 = vec3 1 0 0 := by
  simp [luneArc, vec3]

theorem luneArc_pi : (luneArc Real.pi).1 = - (luneArc 0).1 := by
  ext i
  fin_cases i <;> simp [luneArc, vec3]

theorem geoDist_luneArc (s t : ℝ) (hst : 0 ≤ t - s) (hts : t - s ≤ Real.pi) :
    geoDist (luneArc s) (luneArc t) = t - s := by
  rw [geoDist_eq_arccos_inner, inner_luneArc, Real.arccos_cos]
  all_goals assumption

/-- The disagreement area along the standard semicircle. -/
noncomputable def luneArcArea (t : ℝ) : ℝ :=
  hemisphereDisagreementArea (luneArc 0) (luneArc t)

theorem luneArcArea_zero : luneArcArea 0 = 0 := by
  simp [luneArcArea, hemisphereDisagreementArea_self]

theorem luneArc_pi_eq_antipode : luneArc Real.pi = antipode (luneArc 0) := by
  apply Subtype.ext
  exact luneArc_pi

theorem luneArcArea_pi : luneArcArea Real.pi = 2 * Real.pi := by
  rw [luneArcArea, luneArc_pi_eq_antipode, hemisphereDisagreementArea_antipode]

theorem luneArcArea_nonneg (t : ℝ) : 0 ≤ luneArcArea t :=
  hemisphereDisagreementArea_nonneg _ _

theorem hemisphereDisagreementArea_luneArc_eq (s t : ℝ)
    (hst : 0 ≤ t - s) (hts : t - s ≤ Real.pi) :
    hemisphereDisagreementArea (luneArc s) (luneArc t) = luneArcArea (t - s) := by
  apply hemisphereDisagreementArea_eq_of_geoDist_eq
  rw [geoDist_luneArc s t hst hts, geoDist_luneArc 0 (t - s) (by linarith)
    (by simpa using hts)]
  ring

theorem luneArc_positive_weights (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (ht : t < Real.pi) :
    0 < Real.sin (t - s) / Real.sin t ∧ 0 < Real.sin s / Real.sin t := by
  have hts : 0 < t - s := by linarith
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) ht
  exact ⟨div_pos (Real.sin_pos_of_pos_of_lt_pi hts (by linarith)) hsin_t,
    div_pos (Real.sin_pos_of_pos_of_lt_pi hs (by linarith)) hsin_t⟩

theorem luneArc_positive_combination (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (ht : t < Real.pi) :
    (luneArc s).1 =
      (Real.sin (t - s) / Real.sin t) • (luneArc 0).1 +
        (Real.sin s / Real.sin t) • (luneArc t).1 := by
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) ht).ne'
  rw [luneArc_zero]
  change vec3 (Real.cos s) (Real.sin s) 0 =
    (Real.sin (t - s) / Real.sin t) • vec3 1 0 0 +
      (Real.sin s / Real.sin t) • vec3 (Real.cos t) (Real.sin t) 0
  rw [vec3_smul, vec3_smul, vec3_add]
  apply vec3_congr
  · rw [Real.sin_sub]
    field_simp [hsin]
    ring
  · field_simp [hsin]
    ring
  · simp

theorem inner_luneArc_positive_combination (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (ht : t < Real.pi) (x : UnitSphere) :
    inner ℝ (luneArc s).1 x.1 =
      (Real.sin (t - s) / Real.sin t) * inner ℝ (luneArc 0).1 x.1 +
        (Real.sin s / Real.sin t) * inner ℝ (luneArc t).1 x.1 := by
  rw [luneArc_positive_combination s t hs hst ht]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem luneArc_inner_pos_of_endpoint_inner_pos (s t : ℝ) (hs : 0 < s)
    (hst : s < t) (ht : t < Real.pi) (x : UnitSphere)
    (h₀ : 0 < inner ℝ (luneArc 0).1 x.1)
    (h₁ : 0 < inner ℝ (luneArc t).1 x.1) :
    0 < inner ℝ (luneArc s).1 x.1 := by
  rw [inner_luneArc_positive_combination s t hs hst ht x]
  rcases luneArc_positive_weights s t hs hst ht with ⟨hα, hγ⟩
  exact add_pos (mul_pos hα h₀) (mul_pos hγ h₁)

theorem luneArc_inner_neg_of_endpoint_inner_neg (s t : ℝ) (hs : 0 < s)
    (hst : s < t) (ht : t < Real.pi) (x : UnitSphere)
    (h₀ : inner ℝ (luneArc 0).1 x.1 < 0)
    (h₁ : inner ℝ (luneArc t).1 x.1 < 0) :
    inner ℝ (luneArc s).1 x.1 < 0 := by
  rw [inner_luneArc_positive_combination s t hs hst ht x]
  rcases luneArc_positive_weights s t hs hst ht with ⟨hα, hγ⟩
  have hp₀ : 0 < -(inner ℝ (luneArc 0).1 x.1) := neg_pos.mpr h₀
  have hp₁ : 0 < -(inner ℝ (luneArc t).1 x.1) := neg_pos.mpr h₁
  nlinarith [mul_pos hα hp₀, mul_pos hγ hp₁]

/-- The three great circles where the endpoint or intermediate sign vanishes. -/
def luneArcBoundary (s t : ℝ) : Set UnitSphere :=
  {x | inner ℝ (luneArc 0).1 x.1 = 0} ∪
    {x | inner ℝ (luneArc s).1 x.1 = 0} ∪
    {x | inner ℝ (luneArc t).1 x.1 = 0}

theorem surfaceAreaMeasure_luneArcBoundary_zero (s t : ℝ) :
    surfaceAreaMeasure (luneArcBoundary s t) = 0 := by
  have h₀ : surfaceAreaMeasure {x : UnitSphere | inner ℝ (luneArc 0).1 x.1 = 0} = 0 :=
    surfaceAreaMeasure_greatCircle_zero (by
      intro h
      have hn := congrArg norm h
      have hunit := (luneArc 0).2
      simp [hunit] at hn)
  have hs : surfaceAreaMeasure {x : UnitSphere | inner ℝ (luneArc s).1 x.1 = 0} = 0 :=
    surfaceAreaMeasure_greatCircle_zero (by
      intro h
      have hn := congrArg norm h
      have hunit := (luneArc s).2
      simp [hunit] at hn)
  have ht : surfaceAreaMeasure {x : UnitSphere | inner ℝ (luneArc t).1 x.1 = 0} = 0 :=
    surfaceAreaMeasure_greatCircle_zero (by
      intro h
      have hn := congrArg norm h
      have hunit := (luneArc t).2
      simp [hunit] at hn)
  have hle : surfaceAreaMeasure (luneArcBoundary s t) ≤ 0 := calc
    surfaceAreaMeasure (luneArcBoundary s t) ≤
        surfaceAreaMeasure ({x | inner ℝ (luneArc 0).1 x.1 = 0} ∪
          {x | inner ℝ (luneArc s).1 x.1 = 0}) +
          surfaceAreaMeasure {x | inner ℝ (luneArc t).1 x.1 = 0} := measure_union_le _ _
    _ ≤ (surfaceAreaMeasure {x | inner ℝ (luneArc 0).1 x.1 = 0} +
          surfaceAreaMeasure {x | inner ℝ (luneArc s).1 x.1 = 0}) +
          surfaceAreaMeasure {x | inner ℝ (luneArc t).1 x.1 = 0} := by
          gcongr
          exact measure_union_le _ _
    _ = 0 := by rw [h₀, hs, ht]; simp
  exact le_antisymm hle bot_le

theorem mem_hemisphereDisagreement_luneArc_partition
    (s t : ℝ) (hs : 0 < s) (hst : s < t) (ht : t < Real.pi) (x : UnitSphere)
    (hx : x ∉ luneArcBoundary s t) :
    x ∈ hemisphereDisagreement (luneArc 0) (luneArc t) ↔
      x ∈ hemisphereDisagreement (luneArc 0) (luneArc s) ∨
        x ∈ hemisphereDisagreement (luneArc s) (luneArc t) := by
  have hzero : inner ℝ (luneArc s).1 x.1 ≠ 0 := by
    intro hz
    apply hx
    exact Or.inl (Or.inr hz)
  rcases luneArc_positive_weights s t hs hst ht with ⟨hα, hγ⟩
  have hcombo := inner_luneArc_positive_combination s t hs hst ht x
  change (0 < inner ℝ (luneArc 0).1 x.1 ∧ inner ℝ (luneArc t).1 x.1 < 0) ↔
    (0 < inner ℝ (luneArc 0).1 x.1 ∧ inner ℝ (luneArc s).1 x.1 < 0) ∨
      (0 < inner ℝ (luneArc s).1 x.1 ∧ inner ℝ (luneArc t).1 x.1 < 0)
  constructor
  · rintro ⟨h₀, ht'⟩
    rcases lt_or_gt_of_ne hzero with hsneg | hspos
    · exact Or.inl ⟨h₀, hsneg⟩
    · exact Or.inr ⟨hspos, ht'⟩
  · rintro (⟨h₀, hsneg⟩ | ⟨hspos, ht'⟩)
    · refine ⟨h₀, ?_⟩
      by_contra htn
      have ht_nonneg : 0 ≤ inner ℝ (luneArc t).1 x.1 := le_of_not_gt htn
      rw [hcombo] at hsneg
      nlinarith [mul_pos hα h₀, mul_nonneg (le_of_lt hγ) ht_nonneg]
    · refine ⟨?_, ht'⟩
      by_contra h₀n
      have h₀_nonpos : inner ℝ (luneArc 0).1 x.1 ≤ 0 := le_of_not_gt h₀n
      rw [hcombo] at hspos
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) h₀_nonpos,
        mul_neg_of_pos_of_neg hγ ht']

theorem disjoint_hemisphereDisagreement_luneArc (s t : ℝ) :
    Disjoint (hemisphereDisagreement (luneArc 0) (luneArc s))
      (hemisphereDisagreement (luneArc s) (luneArc t)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  change 0 < inner ℝ (luneArc 0).1 x.1 ∧ inner ℝ (luneArc s).1 x.1 < 0 at hx₁
  change 0 < inner ℝ (luneArc s).1 x.1 ∧ inner ℝ (luneArc t).1 x.1 < 0 at hx₂
  linarith

theorem surfaceAreaMeasure_hemisphereDisagreement_luneArc_add
    (s t : ℝ) (hs : 0 < s) (hst : s < t) (ht : t < Real.pi) :
    surfaceAreaMeasure (hemisphereDisagreement (luneArc 0) (luneArc t)) =
      surfaceAreaMeasure (hemisphereDisagreement (luneArc 0) (luneArc s)) +
        surfaceAreaMeasure (hemisphereDisagreement (luneArc s) (luneArc t)) := by
  let A := hemisphereDisagreement (luneArc 0) (luneArc t)
  let B₁ := hemisphereDisagreement (luneArc 0) (luneArc s)
  let B₂ := hemisphereDisagreement (luneArc s) (luneArc t)
  let B := B₁ ∪ B₂
  have hA_diff : A \ B ⊆ luneArcBoundary s t := by
    intro x hx
    by_contra hxN
    have hpart := mem_hemisphereDisagreement_luneArc_partition s t hs hst ht x hxN
    change x ∈ A ∧ x ∉ B at hx
    have hR : x ∈ B₁ ∨ x ∈ B₂ := by simpa [A, B, B₁, B₂] using hpart.mp hx.1
    exact hx.2 hR
  have hB_diff : B \ A ⊆ luneArcBoundary s t := by
    intro x hx
    by_contra hxN
    have hpart := mem_hemisphereDisagreement_luneArc_partition s t hs hst ht x hxN
    change x ∈ B ∧ x ∉ A at hx
    have hA : x ∈ A := hpart.mpr (by simpa [B, B₁, B₂] using hx.1)
    exact hx.2 hA
  have hAzero : surfaceAreaMeasure (A \ B) = 0 :=
    measure_mono_null hA_diff (surfaceAreaMeasure_luneArcBoundary_zero s t)
  have hBzero : surfaceAreaMeasure (B \ A) = 0 :=
    measure_mono_null hB_diff (surfaceAreaMeasure_luneArcBoundary_zero s t)
  have hAB : surfaceAreaMeasure A = surfaceAreaMeasure B := by
    have hIA : surfaceAreaMeasure (A ∩ B) = surfaceAreaMeasure A := by
      apply measure_eq_measure_of_null_sdiff inter_subset_left
      simpa [Set.sdiff_inter_self] using hAzero
    have hIB : surfaceAreaMeasure (A ∩ B) = surfaceAreaMeasure B := by
      apply measure_eq_measure_of_null_sdiff inter_subset_right
      simpa [Set.sdiff_inter_self, inter_comm] using hBzero
    exact hIA.symm.trans hIB
  have hunion : surfaceAreaMeasure B = surfaceAreaMeasure B₁ + surfaceAreaMeasure B₂ := by
    dsimp [B, B₁, B₂]
    exact measure_union (disjoint_hemisphereDisagreement_luneArc s t)
      (measurableSet_hemisphereDisagreement (luneArc s) (luneArc t))
  simpa [A, B, B₁, B₂] using hAB.trans hunion

theorem hemisphereDisagreementArea_luneArc_add
    (s t : ℝ) (hs : 0 < s) (hst : s < t) (ht : t < Real.pi) :
    hemisphereDisagreementArea (luneArc 0) (luneArc t) =
      hemisphereDisagreementArea (luneArc 0) (luneArc s) +
        hemisphereDisagreementArea (luneArc s) (luneArc t) := by
  unfold hemisphereDisagreementArea
  rw [surfaceAreaMeasure_hemisphereDisagreement_luneArc_add s t hs hst ht]
  rw [ENNReal.toReal_add]
  · exact (surfaceAreaMeasure_apply_lt_top _).ne
  · exact (surfaceAreaMeasure_apply_lt_top _).ne

theorem mem_hemisphereDisagreement_luneArc_partition_pi
    (s : ℝ) (_hs : 0 < s) (_hst : s < Real.pi) (x : UnitSphere)
    (hx : x ∉ luneArcBoundary s Real.pi) :
    x ∈ hemisphereDisagreement (luneArc 0) (luneArc Real.pi) ↔
      x ∈ hemisphereDisagreement (luneArc 0) (luneArc s) ∨
        x ∈ hemisphereDisagreement (luneArc s) (luneArc Real.pi) := by
  have hzero : inner ℝ (luneArc s).1 x.1 ≠ 0 := by
    intro hz
    apply hx
    exact Or.inl (Or.inr hz)
  change (0 < inner ℝ (luneArc 0).1 x.1 ∧
      inner ℝ (luneArc Real.pi).1 x.1 < 0) ↔
    (0 < inner ℝ (luneArc 0).1 x.1 ∧ inner ℝ (luneArc s).1 x.1 < 0) ∨
      (0 < inner ℝ (luneArc s).1 x.1 ∧
        inner ℝ (luneArc Real.pi).1 x.1 < 0)
  rw [luneArc_pi, inner_neg_left]
  constructor
  · rintro ⟨h₀, _⟩
    rcases lt_or_gt_of_ne hzero with hsneg | hspos
    · exact Or.inl ⟨h₀, hsneg⟩
    · exact Or.inr ⟨hspos, by linarith⟩
  · rintro (⟨h₀, hsneg⟩ | ⟨hspos, h₀neg⟩)
    · exact ⟨h₀, by linarith⟩
    · exact ⟨by linarith, h₀neg⟩

theorem surfaceAreaMeasure_hemisphereDisagreement_luneArc_add_pi
    (s : ℝ) (hs : 0 < s) (hst : s < Real.pi) :
    surfaceAreaMeasure (hemisphereDisagreement (luneArc 0) (luneArc Real.pi)) =
      surfaceAreaMeasure (hemisphereDisagreement (luneArc 0) (luneArc s)) +
        surfaceAreaMeasure (hemisphereDisagreement (luneArc s) (luneArc Real.pi)) := by
  let A := hemisphereDisagreement (luneArc 0) (luneArc Real.pi)
  let B₁ := hemisphereDisagreement (luneArc 0) (luneArc s)
  let B₂ := hemisphereDisagreement (luneArc s) (luneArc Real.pi)
  let B := B₁ ∪ B₂
  have hA_diff : A \ B ⊆ luneArcBoundary s Real.pi := by
    intro x hx
    by_contra hxN
    have hpart := mem_hemisphereDisagreement_luneArc_partition_pi s hs hst x hxN
    change x ∈ A ∧ x ∉ B at hx
    have hR : x ∈ B₁ ∨ x ∈ B₂ := by simpa [A, B, B₁, B₂] using hpart.mp hx.1
    exact hx.2 hR
  have hB_diff : B \ A ⊆ luneArcBoundary s Real.pi := by
    intro x hx
    by_contra hxN
    have hpart := mem_hemisphereDisagreement_luneArc_partition_pi s hs hst x hxN
    change x ∈ B ∧ x ∉ A at hx
    have hA : x ∈ A := hpart.mpr (by simpa [B, B₁, B₂] using hx.1)
    exact hx.2 hA
  have hAzero : surfaceAreaMeasure (A \ B) = 0 :=
    measure_mono_null hA_diff (surfaceAreaMeasure_luneArcBoundary_zero s Real.pi)
  have hBzero : surfaceAreaMeasure (B \ A) = 0 :=
    measure_mono_null hB_diff (surfaceAreaMeasure_luneArcBoundary_zero s Real.pi)
  have hAB : surfaceAreaMeasure A = surfaceAreaMeasure B := by
    have hIA : surfaceAreaMeasure (A ∩ B) = surfaceAreaMeasure A := by
      apply measure_eq_measure_of_null_sdiff inter_subset_left
      simpa [Set.sdiff_inter_self] using hAzero
    have hIB : surfaceAreaMeasure (A ∩ B) = surfaceAreaMeasure B := by
      apply measure_eq_measure_of_null_sdiff inter_subset_right
      simpa [Set.sdiff_inter_self, inter_comm] using hBzero
    exact hIA.symm.trans hIB
  have hunion : surfaceAreaMeasure B = surfaceAreaMeasure B₁ + surfaceAreaMeasure B₂ := by
    dsimp [B, B₁, B₂]
    exact measure_union (disjoint_hemisphereDisagreement_luneArc s Real.pi)
      (measurableSet_hemisphereDisagreement (luneArc s) (luneArc Real.pi))
  simpa [A, B, B₁, B₂] using hAB.trans hunion

theorem hemisphereDisagreementArea_luneArc_add_pi
    (s : ℝ) (hs : 0 < s) (hst : s < Real.pi) :
    hemisphereDisagreementArea (luneArc 0) (luneArc Real.pi) =
      hemisphereDisagreementArea (luneArc 0) (luneArc s) +
        hemisphereDisagreementArea (luneArc s) (luneArc Real.pi) := by
  unfold hemisphereDisagreementArea
  rw [surfaceAreaMeasure_hemisphereDisagreement_luneArc_add_pi s hs hst]
  rw [ENNReal.toReal_add]
  · exact (surfaceAreaMeasure_apply_lt_top _).ne
  · exact (surfaceAreaMeasure_apply_lt_top _).ne

theorem luneArcArea_add_at_pi (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = Real.pi) :
    luneArcArea Real.pi = luneArcArea a + luneArcArea b := by
  calc
    luneArcArea Real.pi =
        hemisphereDisagreementArea (luneArc 0) (luneArc Real.pi) := rfl
    _ = hemisphereDisagreementArea (luneArc 0) (luneArc a) +
          hemisphereDisagreementArea (luneArc a) (luneArc Real.pi) :=
      hemisphereDisagreementArea_luneArc_add_pi a ha (by linarith [hab])
    _ = luneArcArea a + luneArcArea b := by
      rw [hemisphereDisagreementArea_luneArc_eq a Real.pi (by linarith)
        (by linarith [Real.pi_pos])]
      rw [show Real.pi - a = b by linarith [hab]]
      simp [luneArcArea]

theorem luneArcArea_add_of_lt_pi (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < Real.pi) :
    luneArcArea (a + b) = luneArcArea a + luneArcArea b := by
  have hadd := hemisphereDisagreementArea_luneArc_add a (a + b) ha (by linarith) hab
  calc
    luneArcArea (a + b) =
        hemisphereDisagreementArea (luneArc 0) (luneArc (a + b)) := rfl
    _ = hemisphereDisagreementArea (luneArc 0) (luneArc a) +
          hemisphereDisagreementArea (luneArc a) (luneArc (a + b)) := hadd
    _ = luneArcArea a + luneArcArea b := by
      rw [hemisphereDisagreementArea_luneArc_eq a (a + b) (by linarith)
        (by linarith)]
      simp [luneArcArea]

theorem luneArcArea_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ Real.pi) :
    luneArcArea (a + b) = luneArcArea a + luneArcArea b := by
  by_cases ha0 : a = 0
  · subst a
    simp [luneArcArea_zero]
  by_cases hb0 : b = 0
  · subst b
    simp [luneArcArea_zero]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases hsum : a + b = Real.pi
  · rw [hsum]
    exact luneArcArea_add_at_pi a b ha' hb' hsum
  · have hab' : a + b < Real.pi := lt_of_le_of_ne hab hsum
    exact luneArcArea_add_of_lt_pi a b ha' hb' hab'

theorem monotone_luneArcArea_on_Icc :
    MonotoneOn luneArcArea (Set.Icc 0 Real.pi) := by
  intro x hx y hy hxy
  have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hadd := luneArcArea_add x (y - x) hx.1 hdiff (by linarith [hy.2])
  rw [show x + (y - x) = y by ring] at hadd
  rw [hadd]
  exact le_add_of_nonneg_right (luneArcArea_nonneg (y - x))

theorem luneArcArea_nat_mul (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hnx : (n : ℝ) * x ≤ Real.pi) :
    luneArcArea ((n : ℝ) * x) = (n : ℝ) * luneArcArea x := by
  induction n with
  | zero => simp [luneArcArea_zero]
  | succ n ih =>
      have hprev : (n : ℝ) * x ≤ Real.pi := by
        calc
          (n : ℝ) * x ≤ ((n + 1 : ℕ) : ℝ) * x := by
            gcongr
            exact_mod_cast Nat.le_succ n
          _ ≤ Real.pi := hnx
      have hsum : (n : ℝ) * x + x ≤ Real.pi := by
        simpa [Nat.cast_succ, add_mul] using hnx
      rw [Nat.cast_succ, add_mul, one_mul]
      rw [luneArcArea_add ((n : ℝ) * x) x (by positivity) hx hsum, ih hprev]
      ring

theorem luneArcArea_div_pi (n : ℕ) (hn : 0 < n) :
    luneArcArea (Real.pi / n) = 2 * Real.pi / n := by
  have hmul : (n : ℝ) * (Real.pi / n) = Real.pi := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp
  have hnat := luneArcArea_nat_mul n (Real.pi / n) (by positivity) (by rw [hmul])
  rw [hmul, luneArcArea_pi] at hnat
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp at hnat ⊢
  nlinarith

theorem luneArcArea_eq_two_mul (x : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) :
    luneArcArea x = 2 * x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxπ
  · rw [luneArcArea_pi]
  by_contra hneq
  have he : 0 < |luneArcArea x - 2 * x| := abs_pos.mpr (sub_ne_zero.mpr hneq)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * Real.pi / |luneArcArea x - 2 * x|)
  let n := n₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hratio : 2 * Real.pi / |luneArcArea x - 2 * x| < (n : ℝ) := by
    dsimp [n]
    exact lt_trans hn₀ (by exact_mod_cast Nat.lt_succ_self n₀)
  have hlarge : 2 * Real.pi < |luneArcArea x - 2 * x| * n :=
    by simpa [mul_comm] using (div_lt_iff₀ he).mp hratio
  let δ := Real.pi / (n : ℝ)
  let z := (n : ℝ) * x / Real.pi
  let k := Nat.floor z
  have hδ : 0 < δ := div_pos Real.pi_pos hnreal
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hnreal.le hx.1) Real.pi_pos.le
  have hfloor₁ : (k : ℝ) ≤ z := Nat.floor_le hz
  have hfloor₂ : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
  have hzd : z * δ = x := by
    dsimp [z, δ]
    field_simp [Real.pi_ne_zero, hnreal.ne']
  have hlow : (k : ℝ) * δ ≤ x := by
    calc
      (k : ℝ) * δ ≤ z * δ := mul_le_mul_of_nonneg_right hfloor₁ hδ.le
      _ = x := hzd
  have hxδ : x < ((k : ℝ) + 1) * δ := by
    calc
      x = z * δ := hzd.symm
      _ < ((k : ℝ) + 1) * δ := mul_lt_mul_of_pos_right hfloor₂ hδ
  have hz_lt : z < n := by
    dsimp [z]
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [hxπ, hnreal]
  have hklt : k < n := by
    exact_mod_cast (lt_of_le_of_lt hfloor₁ hz_lt)
  have hksucc : k + 1 ≤ n := Nat.succ_le_of_lt hklt
  have hklower : (k : ℝ) * δ ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · calc
        (k : ℝ) * δ ≤ (n : ℝ) * δ := by gcongr
        _ = Real.pi := by dsimp [δ]; field_simp [hnreal.ne']
  have hkupp : ((k : ℝ) + 1) * δ ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · calc
        ((k : ℝ) + 1) * δ ≤ (n : ℝ) * δ := by
          gcongr
          exact_mod_cast hksucc
        _ = Real.pi := by dsimp [δ]; field_simp [hnreal.ne']
  have hFδ : luneArcArea δ = 2 * δ := by
    dsimp [δ]
    rw [luneArcArea_div_pi n hn]
    ring
  have hFk := luneArcArea_nat_mul k δ hδ.le (by
    calc
      (k : ℝ) * δ ≤ (n : ℝ) * δ := by gcongr
      _ = Real.pi := by dsimp [δ]; field_simp [hnreal.ne'])
  have hFks := luneArcArea_nat_mul (k + 1) δ hδ.le (by
    calc
      ((k + 1 : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ := by
        gcongr
      _ = Real.pi := by dsimp [δ]; field_simp [hnreal.ne'])
  have hmono := monotone_luneArcArea_on_Icc
  have hFleft : (k : ℝ) * (2 * δ) ≤ luneArcArea x := by
    calc
      (k : ℝ) * (2 * δ) = luneArcArea ((k : ℝ) * δ) := by rw [← hFδ, hFk]
      _ ≤ luneArcArea x := hmono hklower hx hlow
  have hFright : luneArcArea x ≤ ((k : ℝ) + 1) * (2 * δ) := by
    calc
      luneArcArea x ≤ luneArcArea (((k : ℝ) + 1) * δ) := hmono hx hkupp hxδ.le
      _ = ((k : ℝ) + 1) * (2 * δ) := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by norm_num, hFks, hFδ]
  have hXleft : (k : ℝ) * (2 * δ) ≤ 2 * x := by nlinarith [hlow]
  have hXright : 2 * x ≤ ((k : ℝ) + 1) * (2 * δ) := by nlinarith [hxδ.le]
  have herror : |luneArcArea x - 2 * x| ≤ 2 * δ := by
    rw [abs_le]
    constructor <;> nlinarith [hFleft, hFright, hXleft, hXright]
  have hsmall : 2 * δ < |luneArcArea x - 2 * x| := by
    calc
      2 * δ = 2 * Real.pi / (n : ℝ) := by dsimp [δ]; ring
      _ < |luneArcArea x - 2 * x| := by
        rw [div_lt_iff₀ hnreal]
        nlinarith [hlarge]
  exact (not_lt_of_ge herror) hsmall

theorem surfaceAreaMeasure_hemisphereDisagreement (u v : UnitSphere) :
    hemisphereDisagreementArea u v = 2 * geoDist u v := by
  let β := geoDist u v
  have hβ0 : 0 ≤ β := geoDist_nonneg u v
  have hβπ : β ≤ Real.pi := geoDist_le_pi u v
  have harc : geoDist (luneArc 0) (luneArc β) = β := by
    rw [geoDist_luneArc 0 β (by linarith) (by simpa using hβπ)]
    ring
  calc
    hemisphereDisagreementArea u v =
        hemisphereDisagreementArea (luneArc 0) (luneArc β) :=
      hemisphereDisagreementArea_eq_of_geoDist_eq u v (luneArc 0) (luneArc β) harc.symm
    _ = luneArcArea β := rfl
    _ = 2 * β := luneArcArea_eq_two_mul β ⟨hβ0, hβπ⟩

theorem openSphericalLune_eq_hemisphereDisagreement (u v : UnitSphere) :
    openSphericalLune u v = hemisphereDisagreement u (antipode v) := by
  rw [hemisphereDisagreement_eq_openSphericalLune, antipode_antipode]

theorem sphericalLune_comm (u v : UnitSphere) :
    sphericalLune u v = sphericalLune v u := inter_comm _ _

theorem openSphericalLune_comm (u v : UnitSphere) :
    openSphericalLune u v = openSphericalLune v u := inter_comm _ _

theorem openSphericalLune_subset (u v : UnitSphere) :
    openSphericalLune u v ⊆ sphericalLune u v := by
  intro x hx
  change 0 < inner ℝ u.1 x.1 ∧ 0 < inner ℝ v.1 x.1 at hx
  change 0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ v.1 x.1
  exact ⟨hx.1.le, hx.2.le⟩

theorem sphericalLune_sdiff_open_subset_greatCircles (u v : UnitSphere) :
    sphericalLune u v \ openSphericalLune u v ⊆
      {x | inner ℝ u.1 x.1 = 0} ∪ {x | inner ℝ v.1 x.1 = 0} := by
  intro x hx
  change (0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ v.1 x.1) ∧
    ¬ (0 < inner ℝ u.1 x.1 ∧ 0 < inner ℝ v.1 x.1) at hx
  rcases hx.1 with ⟨hu, hv⟩
  by_cases hpos : 0 < inner ℝ u.1 x.1
  · right
    have hvnot : ¬ 0 < inner ℝ v.1 x.1 := by
      intro h
      exact hx.2 ⟨hpos, h⟩
    exact le_antisymm (not_lt.mp hvnot) hv
  · left
    exact le_antisymm (not_lt.mp hpos) hu

theorem surfaceAreaMeasure_sphericalLune_boundary_zero (u v : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u v \ openSphericalLune u v) = 0 := by
  have hu : surfaceAreaMeasure {x : UnitSphere | inner ℝ u.1 x.1 = 0} = 0 :=
    surfaceAreaMeasure_greatCircle_zero (by
      intro h
      have hn := congrArg norm h
      simp [u.2] at hn)
  have hv : surfaceAreaMeasure {x : UnitSphere | inner ℝ v.1 x.1 = 0} = 0 :=
    surfaceAreaMeasure_greatCircle_zero (by
      intro h
      have hn := congrArg norm h
      simp [v.2] at hn)
  have hle := measure_union_le (μ := surfaceAreaMeasure)
    ({x : UnitSphere | inner ℝ u.1 x.1 = 0})
    ({x : UnitSphere | inner ℝ v.1 x.1 = 0})
  rw [hu, hv] at hle
  have hnull : surfaceAreaMeasure
      ({x : UnitSphere | inner ℝ u.1 x.1 = 0} ∪
        {x : UnitSphere | inner ℝ v.1 x.1 = 0}) = 0 := by
    exact le_antisymm (by simpa using hle) bot_le
  exact measure_mono_null (sphericalLune_sdiff_open_subset_greatCircles u v) hnull

theorem surfaceAreaMeasure_sphericalLune_eq_open (u v : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u v) =
      surfaceAreaMeasure (openSphericalLune u v) := by
  have hsubset : openSphericalLune u v ⊆ sphericalLune u v :=
    openSphericalLune_subset u v
  have hdiff := MeasureTheory.measure_sdiff hsubset
    (measurableSet_openSphericalLune u v).nullMeasurableSet
    (surfaceAreaMeasure_apply_lt_top (openSphericalLune u v)).ne
  have hzero := surfaceAreaMeasure_sphericalLune_boundary_zero u v
  rw [hdiff] at hzero
  have hle : surfaceAreaMeasure (sphericalLune u v) ≤
      surfaceAreaMeasure (openSphericalLune u v) := by
    exact (tsub_eq_zero_iff_le).mp hzero
  exact le_antisymm hle (measure_mono hsubset)

/-- Coincident normals give the whole corresponding hemisphere. -/
theorem sphericalLune_self (u : UnitSphere) :
    sphericalLune u u = closedHemisphere u := by
  simp [sphericalLune]

/-- Opposite normals leave precisely their common great circle. -/
theorem sphericalLune_antipode_eq_greatCircle (u : UnitSphere) :
    sphericalLune u (antipode u) = {x | inner ℝ u.1 x.1 = 0} := by
  ext x
  change (0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ (-u.1) x.1) ↔
    inner ℝ u.1 x.1 = 0
  rw [inner_neg_left]
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith
  · intro h
    simp [h]

theorem surfaceAreaMeasure_sphericalLune_self (u : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u u) = ENNReal.ofReal (2 * Real.pi) := by
  rw [sphericalLune_self, closedHemisphere_eq_closedCap,
    surfaceAreaMeasure_closedCap_half_ennreal]

theorem surfaceAreaMeasure_sphericalLune_antipode (u : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u (antipode u)) = 0 := by
  rw [sphericalLune_antipode_eq_greatCircle]
  exact surfaceAreaMeasure_greatCircle_zero (by
    intro h
    have hn := congrArg norm h
    simp [u.2] at hn)

theorem surfaceAreaMeasure_sphericalLune (u v : UnitSphere) :
    (surfaceAreaMeasure (sphericalLune u v)).toReal =
      2 * (Real.pi - geoDist u v) := by
  have hdist : geoDist u (antipode v) = Real.pi - geoDist u v := by
    calc
      geoDist u (antipode v) = geoDist (antipode v) u := geoDist_comm _ _
      _ = Real.pi - geoDist v u := geoDist_antipode v u
      _ = Real.pi - geoDist u v := by rw [geoDist_comm]
  calc
    (surfaceAreaMeasure (sphericalLune u v)).toReal =
        (surfaceAreaMeasure (openSphericalLune u v)).toReal :=
      congrArg ENNReal.toReal (surfaceAreaMeasure_sphericalLune_eq_open u v)
    _ = (surfaceAreaMeasure (hemisphereDisagreement u (antipode v))).toReal := by
      rw [← openSphericalLune_eq_hemisphereDisagreement]
    _ = 2 * (Real.pi - geoDist u v) := by
      change hemisphereDisagreementArea u (antipode v) = _
      calc
        hemisphereDisagreementArea u (antipode v) =
            2 * geoDist u (antipode v) := surfaceAreaMeasure_hemisphereDisagreement u (antipode v)
        _ = 2 * (Real.pi - geoDist u v) := by rw [hdist]

theorem surfaceAreaMeasure_sphericalLune_ennreal (u v : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u v) =
      ENNReal.ofReal (2 * (Real.pi - geoDist u v)) := by
  rw [← ENNReal.ofReal_toReal (surfaceAreaMeasure_apply_lt_top _).ne,
    surfaceAreaMeasure_sphericalLune]

theorem surfaceAreaMeasure_sphericalLune_comm (u v : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u v) = surfaceAreaMeasure (sphericalLune v u) := by
  rw [surfaceAreaMeasure_sphericalLune_ennreal, surfaceAreaMeasure_sphericalLune_ennreal,
    geoDist_comm]

theorem surfaceAreaMeasure_sphericalLune_mapUnitSphere
    (Q : E3 ≃ₗᵢ[ℝ] E3) (u v : UnitSphere) :
    surfaceAreaMeasure (sphericalLune (mapUnitSphere Q u) (mapUnitSphere Q v)) =
      surfaceAreaMeasure (sphericalLune u v) := by
  rw [surfaceAreaMeasure_sphericalLune_ennreal, surfaceAreaMeasure_sphericalLune_ennreal,
    geoDist_mapUnitSphere]

theorem sphericalLune_complementary_union (u v : UnitSphere) :
    sphericalLune u v ∪ sphericalLune u (antipode v) = closedHemisphere u := by
  ext x
  change (0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ v.1 x.1) ∨
      (0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ (-v.1) x.1) ↔
    0 ≤ inner ℝ u.1 x.1
  rw [inner_neg_left]
  constructor
  · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  · intro hu
    by_cases hv : 0 ≤ inner ℝ v.1 x.1
    · exact Or.inl ⟨hu, hv⟩
    · right
      refine ⟨hu, ?_⟩
      linarith

theorem sphericalLune_complementary_inter_subset_greatCircle (u v : UnitSphere) :
    sphericalLune u v ∩ sphericalLune u (antipode v) ⊆
      {x | inner ℝ v.1 x.1 = 0} := by
  intro x hx
  change (0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ v.1 x.1) ∧
      (0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ (-v.1) x.1) at hx
  change inner ℝ v.1 x.1 = 0
  rw [inner_neg_left] at hx
  rcases hx with ⟨⟨_, hv⟩, ⟨_, hnv⟩⟩
  linarith

theorem surfaceAreaMeasure_sphericalLune_complementary_sum (u v : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u v) +
        surfaceAreaMeasure (sphericalLune u (antipode v)) =
      ENNReal.ofReal (2 * Real.pi) := by
  have hformula := measure_union_add_inter (μ := surfaceAreaMeasure)
    (sphericalLune u v) (measurableSet_sphericalLune u (antipode v))
  have hnull : surfaceAreaMeasure
      (sphericalLune u v ∩ sphericalLune u (antipode v)) = 0 :=
    measure_mono_null (sphericalLune_complementary_inter_subset_greatCircle u v)
      (surfaceAreaMeasure_greatCircle_zero (by
      intro h
      have hn := congrArg norm h
      simp [v.2] at hn))
  rw [sphericalLune_complementary_union, hnull, ← sphericalLune_self,
    surfaceAreaMeasure_sphericalLune_self] at hformula
  simpa [add_comm] using hformula.symm

theorem surfaceAreaMeasure_sphericalLune_zero_width :
    (surfaceAreaMeasure (sphericalLune (luneArc 0) (luneArc Real.pi))).toReal = 0 := by
  have hd : geoDist (luneArc 0) (luneArc Real.pi) = Real.pi := by
    rw [geoDist_luneArc 0 Real.pi (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  rw [surfaceAreaMeasure_sphericalLune, hd]
  ring

theorem surfaceAreaMeasure_sphericalLune_width_pi_div_three :
    (surfaceAreaMeasure (sphericalLune (luneArc 0) (luneArc (2 * Real.pi / 3)))).toReal =
      2 * Real.pi / 3 := by
  have hd : geoDist (luneArc 0) (luneArc (2 * Real.pi / 3)) = 2 * Real.pi / 3 := by
    rw [geoDist_luneArc 0 (2 * Real.pi / 3) (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  rw [surfaceAreaMeasure_sphericalLune, hd]
  ring

theorem surfaceAreaMeasure_sphericalLune_width_pi_div_two :
    (surfaceAreaMeasure (sphericalLune (luneArc 0) (luneArc (Real.pi / 2)))).toReal =
      Real.pi := by
  have hd : geoDist (luneArc 0) (luneArc (Real.pi / 2)) = Real.pi / 2 := by
    rw [geoDist_luneArc 0 (Real.pi / 2) (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  rw [surfaceAreaMeasure_sphericalLune, hd]
  ring

theorem surfaceAreaMeasure_sphericalLune_width_two_pi_div_three :
    (surfaceAreaMeasure (sphericalLune (luneArc 0) (luneArc (Real.pi / 3)))).toReal =
      4 * Real.pi / 3 := by
  have hd : geoDist (luneArc 0) (luneArc (Real.pi / 3)) = Real.pi / 3 := by
    rw [geoDist_luneArc 0 (Real.pi / 3) (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  rw [surfaceAreaMeasure_sphericalLune, hd]
  ring

theorem surfaceAreaMeasure_sphericalLune_width_pi :
    (surfaceAreaMeasure (sphericalLune (luneArc 0) (luneArc 0))).toReal =
      2 * Real.pi := by
  rw [surfaceAreaMeasure_sphericalLune, geoDist_self]
  ring

end Geodesy.Spherical
