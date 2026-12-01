import LeanGeodesy.Spherical.Lune

/-!
# Intersections of three spherical hemispheres

The measurable region cut out by three closed hemispheres, including its
boundary and antipodal-measure properties.
-/

namespace Geodesy.Spherical

open Real Set MeasureTheory

/-- The intersection of three closed hemispheres with the given inward normals. -/
def hemisphereTripleIntersection (u v w : UnitSphere) : Set UnitSphere :=
  closedHemisphere u ∩ closedHemisphere v ∩ closedHemisphere w

/-- The intersection of three open hemispheres. -/
def openHemisphereTripleIntersection (u v w : UnitSphere) : Set UnitSphere :=
  openHemisphere u ∩ openHemisphere v ∩ openHemisphere w

theorem measurableSet_hemisphereTripleIntersection (u v w : UnitSphere) :
    MeasurableSet (hemisphereTripleIntersection u v w) := by
  exact ((measurableSet_closedHemisphere u).inter
    (measurableSet_closedHemisphere v)).inter (measurableSet_closedHemisphere w)

theorem measurableSet_openHemisphereTripleIntersection (u v w : UnitSphere) :
    MeasurableSet (openHemisphereTripleIntersection u v w) := by
  exact ((measurableSet_openHemisphere u).inter
    (measurableSet_openHemisphere v)).inter (measurableSet_openHemisphere w)

theorem hemisphereTripleIntersection_sdiff_open_subset_greatCircles
    (u v w : UnitSphere) :
    hemisphereTripleIntersection u v w \ openHemisphereTripleIntersection u v w ⊆
      ({x | inner ℝ u.1 x.1 = 0} ∪ {x | inner ℝ v.1 x.1 = 0}) ∪
        {x | inner ℝ w.1 x.1 = 0} := by
  intro x hx
  change ((0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ v.1 x.1) ∧
      0 ≤ inner ℝ w.1 x.1) ∧
    ¬ ((0 < inner ℝ u.1 x.1 ∧ 0 < inner ℝ v.1 x.1) ∧
      0 < inner ℝ w.1 x.1) at hx
  rcases hx.1 with ⟨⟨hu, hv⟩, hw⟩
  by_cases hu0 : inner ℝ u.1 x.1 = 0
  · exact Or.inl (Or.inl hu0)
  · by_cases hv0 : inner ℝ v.1 x.1 = 0
    · exact Or.inl (Or.inr hv0)
    · by_cases hw0 : inner ℝ w.1 x.1 = 0
      · exact Or.inr hw0
      · have hu' : 0 < inner ℝ u.1 x.1 := lt_of_le_of_ne hu (Ne.symm hu0)
        have hv' : 0 < inner ℝ v.1 x.1 := lt_of_le_of_ne hv (Ne.symm hv0)
        have hw' : 0 < inner ℝ w.1 x.1 := lt_of_le_of_ne hw (Ne.symm hw0)
        exact (hx.2 ⟨⟨hu', hv'⟩, hw'⟩).elim

theorem surfaceAreaMeasure_hemisphereTripleIntersection_sdiff_open_zero
    (u v w : UnitSphere) :
    surfaceAreaMeasure
      (hemisphereTripleIntersection u v w \ openHemisphereTripleIntersection u v w) = 0 := by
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
  have hw : surfaceAreaMeasure {x : UnitSphere | inner ℝ w.1 x.1 = 0} = 0 :=
    surfaceAreaMeasure_greatCircle_zero (by
      intro h
      have hn := congrArg norm h
      simp [w.2] at hn)
  have hnull : surfaceAreaMeasure
      (({x : UnitSphere | inner ℝ u.1 x.1 = 0} ∪
        {x | inner ℝ v.1 x.1 = 0}) ∪
        {x | inner ℝ w.1 x.1 = 0}) = 0 := by
    have h1 := measure_union_le (μ := surfaceAreaMeasure)
      ({x : UnitSphere | inner ℝ u.1 x.1 = 0} ∪ {x | inner ℝ v.1 x.1 = 0})
      {x | inner ℝ w.1 x.1 = 0}
    have h2 := measure_union_le (μ := surfaceAreaMeasure)
      {x : UnitSphere | inner ℝ u.1 x.1 = 0} {x | inner ℝ v.1 x.1 = 0}
    have hle : surfaceAreaMeasure
        (({x : UnitSphere | inner ℝ u.1 x.1 = 0} ∪
          {x | inner ℝ v.1 x.1 = 0}) ∪
          {x | inner ℝ w.1 x.1 = 0}) ≤ 0 := calc
      surfaceAreaMeasure
          (({x : UnitSphere | inner ℝ u.1 x.1 = 0} ∪
            {x | inner ℝ v.1 x.1 = 0}) ∪
            {x | inner ℝ w.1 x.1 = 0})
          ≤ surfaceAreaMeasure
              ({x : UnitSphere | inner ℝ u.1 x.1 = 0} ∪
                {x | inner ℝ v.1 x.1 = 0}) +
              surfaceAreaMeasure {x | inner ℝ w.1 x.1 = 0} := h1
      _ ≤ (surfaceAreaMeasure {x : UnitSphere | inner ℝ u.1 x.1 = 0} +
            surfaceAreaMeasure {x | inner ℝ v.1 x.1 = 0}) +
            surfaceAreaMeasure {x | inner ℝ w.1 x.1 = 0} := add_le_add h2 le_rfl
      _ = 0 := by rw [hu, hv, hw]; simp
    exact le_antisymm hle bot_le
  exact measure_mono_null
    (hemisphereTripleIntersection_sdiff_open_subset_greatCircles u v w) hnull

theorem surfaceAreaMeasure_hemisphereTripleIntersection_eq_open
    (u v w : UnitSphere) :
    surfaceAreaMeasure (hemisphereTripleIntersection u v w) =
      surfaceAreaMeasure (openHemisphereTripleIntersection u v w) := by
  have hsubset : openHemisphereTripleIntersection u v w ⊆
      hemisphereTripleIntersection u v w := by
    intro x hx
    change ((0 < inner ℝ u.1 x.1 ∧ 0 < inner ℝ v.1 x.1) ∧
      0 < inner ℝ w.1 x.1) at hx
    exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.le⟩
  have hzero := surfaceAreaMeasure_hemisphereTripleIntersection_sdiff_open_zero u v w
  rw [measure_sdiff hsubset
    (measurableSet_openHemisphereTripleIntersection u v w).nullMeasurableSet
    (surfaceAreaMeasure_apply_lt_top _).ne] at hzero
  apply le_antisymm
  · exact (tsub_eq_zero_iff_le).mp hzero
  · exact measure_mono hsubset

theorem openHemisphereTripleIntersection_compl (u v w : UnitSphere) :
    (closedHemisphere u ∪ closedHemisphere v ∪ closedHemisphere w)ᶜ =
      openHemisphereTripleIntersection (antipode u) (antipode v) (antipode w) := by
  ext x
  simp [closedHemisphere, openHemisphereTripleIntersection, openHemisphere,
    antipode, inner_neg_left]


theorem surfaceAreaMeasure_hemisphereTripleIntersection_antipode
    (u v w : UnitSphere) :
    surfaceAreaMeasure (hemisphereTripleIntersection (antipode u) (antipode v) (antipode w)) =
      surfaceAreaMeasure (hemisphereTripleIntersection u v w) := by
  -- The antipodal map is the restriction of the linear isometry `-1`.
  let Q : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
  have hmap (x : UnitSphere) : mapUnitSphere Q x = antipode x := by
    apply Subtype.ext
    change (LinearEquiv.neg ℝ) x.1 = -x.1
    rfl
  have hpre : (mapUnitSphere Q) ⁻¹'
      hemisphereTripleIntersection (mapUnitSphere Q u) (mapUnitSphere Q v)
        (mapUnitSphere Q w) =
        hemisphereTripleIntersection u v w := by
    ext x
    change ((0 ≤ inner ℝ (mapUnitSphere Q u).1 (mapUnitSphere Q x).1 ∧
        0 ≤ inner ℝ (mapUnitSphere Q v).1 (mapUnitSphere Q x).1) ∧
        0 ≤ inner ℝ (mapUnitSphere Q w).1 (mapUnitSphere Q x).1) ↔
      ((0 ≤ inner ℝ u.1 x.1 ∧ 0 ≤ inner ℝ v.1 x.1) ∧
        0 ≤ inner ℝ w.1 x.1)
    simp only [inner_mapUnitSphere]

  calc
    surfaceAreaMeasure (hemisphereTripleIntersection (antipode u) (antipode v) (antipode w)) =
        surfaceAreaMeasure (hemisphereTripleIntersection (mapUnitSphere Q u)
          (mapUnitSphere Q v) (mapUnitSphere Q w)) := by rw [hmap, hmap, hmap]
    _ = (Measure.map (mapUnitSphere Q) surfaceAreaMeasure)
        (hemisphereTripleIntersection (mapUnitSphere Q u) (mapUnitSphere Q v)
          (mapUnitSphere Q w)) := by
            exact congrArg (fun μ : Measure UnitSphere =>
              μ (hemisphereTripleIntersection (mapUnitSphere Q u)
                (mapUnitSphere Q v) (mapUnitSphere Q w)))
              (surfaceAreaMeasure_mapUnitSphere Q).symm
    _ = surfaceAreaMeasure ((mapUnitSphere Q) ⁻¹'
        hemisphereTripleIntersection (mapUnitSphere Q u) (mapUnitSphere Q v)
          (mapUnitSphere Q w)) := by
          exact Measure.map_apply
            (Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _).measurable
            (measurableSet_hemisphereTripleIntersection _ _ _)
    _ = surfaceAreaMeasure (hemisphereTripleIntersection u v w) := by rw [hpre]

private theorem surfaceAreaMeasure_real_union_add_inter (A B : Set UnitSphere)
    (hB : MeasurableSet B) :
    (surfaceAreaMeasure (A ∪ B)).toReal +
        (surfaceAreaMeasure (A ∩ B)).toReal =
      (surfaceAreaMeasure A).toReal + (surfaceAreaMeasure B).toReal := by
  have h := congrArg ENNReal.toReal
    (measure_union_add_inter (μ := surfaceAreaMeasure) A hB)
  rw [ENNReal.toReal_add (surfaceAreaMeasure_apply_lt_top _).ne
      (surfaceAreaMeasure_apply_lt_top _).ne] at h
  rw [ENNReal.toReal_add (surfaceAreaMeasure_apply_lt_top _).ne
      (surfaceAreaMeasure_apply_lt_top _).ne] at h
  exact h

private theorem surfaceAreaMeasure_real_triple_inclusion_exclusion
    (A B C : Set UnitSphere) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (_hAC : MeasurableSet (A ∩ C)) (hBC : MeasurableSet (B ∩ C)) :
    (surfaceAreaMeasure (A ∪ B ∪ C)).toReal +
        (surfaceAreaMeasure (A ∩ B)).toReal +
        (surfaceAreaMeasure (A ∩ C)).toReal +
        (surfaceAreaMeasure (B ∩ C)).toReal =
      (surfaceAreaMeasure A).toReal + (surfaceAreaMeasure B).toReal +
        (surfaceAreaMeasure C).toReal +
        (surfaceAreaMeasure (A ∩ B ∩ C)).toReal := by
  have hAB := surfaceAreaMeasure_real_union_add_inter A B hB
  have hABC := surfaceAreaMeasure_real_union_add_inter (A ∪ B) C hC
  have hParts := surfaceAreaMeasure_real_union_add_inter (A ∩ C) (B ∩ C) hBC
  have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [mem_inter_iff, mem_union]
    tauto
  have hinter : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [hdist] at hABC
  rw [hinter] at hParts
  linarith

theorem surfaceAreaMeasure_hemisphereTripleIntersection (u v w : UnitSphere) :
    (surfaceAreaMeasure (hemisphereTripleIntersection u v w)).toReal =
      2 * Real.pi - geoDist u v - geoDist v w - geoDist w u := by
  let A := closedHemisphere u
  let B := closedHemisphere v
  let C := closedHemisphere w
  let T := hemisphereTripleIntersection u v w
  let U := A ∪ B ∪ C
  have hIE := surfaceAreaMeasure_real_triple_inclusion_exclusion A B C
    (measurableSet_closedHemisphere v) (measurableSet_closedHemisphere w)
    ((measurableSet_closedHemisphere u).inter (measurableSet_closedHemisphere w))
    ((measurableSet_closedHemisphere v).inter (measurableSet_closedHemisphere w))
  have hA : (surfaceAreaMeasure A).toReal = 2 * Real.pi := by
    dsimp [A]
    rw [closedHemisphere_eq_closedCap, surfaceAreaMeasure_closedCap_half_ennreal]
    norm_num [ENNReal.toReal_ofReal, Real.pi_pos.le]
  have hB : (surfaceAreaMeasure B).toReal = 2 * Real.pi := by
    dsimp [B]
    rw [closedHemisphere_eq_closedCap, surfaceAreaMeasure_closedCap_half_ennreal]
    norm_num [ENNReal.toReal_ofReal, Real.pi_pos.le]
  have hC : (surfaceAreaMeasure C).toReal = 2 * Real.pi := by
    dsimp [C]
    rw [closedHemisphere_eq_closedCap, surfaceAreaMeasure_closedCap_half_ennreal]
    norm_num [ENNReal.toReal_ofReal, Real.pi_pos.le]
  have hAB : (surfaceAreaMeasure (A ∩ B)).toReal =
      2 * (Real.pi - geoDist u v) := by
    simpa [A, B, sphericalLune] using surfaceAreaMeasure_sphericalLune u v
  have hBC : (surfaceAreaMeasure (B ∩ C)).toReal =
      2 * (Real.pi - geoDist v w) := by
    simpa [B, C, sphericalLune] using surfaceAreaMeasure_sphericalLune v w
  have hCA : (surfaceAreaMeasure (C ∩ A)).toReal =
      2 * (Real.pi - geoDist w u) := by
    simpa [C, A, sphericalLune] using surfaceAreaMeasure_sphericalLune w u
  have hAC : (surfaceAreaMeasure (A ∩ C)).toReal =
      2 * (Real.pi - geoDist w u) := by
    rw [inter_comm]
    exact hCA
  have hT : A ∩ B ∩ C = T := rfl
  have hUcomp : Uᶜ = openHemisphereTripleIntersection
      (antipode u) (antipode v) (antipode w) := by
    dsimp [U, A, B, C]
    exact openHemisphereTripleIntersection_compl u v w
  have hcompMeasure : (surfaceAreaMeasure Uᶜ).toReal =
      (surfaceAreaMeasure T).toReal := by
    rw [hUcomp]
    calc
      (surfaceAreaMeasure (openHemisphereTripleIntersection
          (antipode u) (antipode v) (antipode w))).toReal =
          (surfaceAreaMeasure (hemisphereTripleIntersection
            (antipode u) (antipode v) (antipode w))).toReal := by
              exact congrArg ENNReal.toReal
                (surfaceAreaMeasure_hemisphereTripleIntersection_eq_open _ _ _).symm
      _ = (surfaceAreaMeasure T).toReal := by
            rw [surfaceAreaMeasure_hemisphereTripleIntersection_antipode]
  have htotal : (surfaceAreaMeasure U).toReal +
      (surfaceAreaMeasure T).toReal = 4 * Real.pi := by
    have hUmeas : MeasurableSet U := by
      dsimp [U, A, B, C]
      exact (measurableSet_closedHemisphere u).union
        (measurableSet_closedHemisphere v) |>.union (measurableSet_closedHemisphere w)
    have h := surfaceAreaMeasure_real_union_add_inter U Uᶜ hUmeas.compl
    have hUI : U ∪ Uᶜ = Set.univ := Set.union_compl_self U
    have hInt : U ∩ Uᶜ = ∅ := Set.inter_compl_self U
    rw [hUI, hInt] at h
    have huniv : (surfaceAreaMeasure Set.univ).toReal = 4 * Real.pi := by
      simpa [Measure.real] using surfaceAreaMeasure_univ
    rw [huniv] at h
    simp only [measure_empty, ENNReal.toReal_zero] at h
    rw [hcompMeasure] at h
    linarith
  have hIE' := hIE
  rw [hT] at hIE'
  rw [hAB, hBC, hAC, hA, hB, hC] at hIE'
  -- Replace the union term by the complementary-area identity and solve over ℝ.
  linarith

/-- The ENNReal-valued area formula for the intersection of three hemispheres. -/
theorem surfaceAreaMeasure_hemisphereTripleIntersection_ennreal
    (u v w : UnitSphere) :
    surfaceAreaMeasure (hemisphereTripleIntersection u v w) =
      ENNReal.ofReal
        (2 * Real.pi - geoDist u v - geoDist v w - geoDist w u) := by
  have hfinite := (surfaceAreaMeasure_apply_lt_top
    (hemisphereTripleIntersection u v w)).ne
  have hreal := surfaceAreaMeasure_hemisphereTripleIntersection u v w
  rw [← ENNReal.ofReal_toReal hfinite, hreal]

/-- The perimeter of any three points on the sphere is at most `2π`, as a
consequence of the nonnegativity of their triple-hemisphere intersection. -/
theorem geoDist_sum_le_two_pi (u v w : UnitSphere) :
    geoDist u v + geoDist v w + geoDist w u ≤ 2 * Real.pi := by
  have h := surfaceAreaMeasure_hemisphereTripleIntersection u v w
  have hn := ENNReal.toReal_nonneg
    (a := surfaceAreaMeasure (hemisphereTripleIntersection u v w))
  linarith

end Geodesy.Spherical
