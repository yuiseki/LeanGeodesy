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

end Geodesy.Spherical
