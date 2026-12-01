import LeanGeodesy.SphereEllipsoid
import LeanGeodesy.Spherical.Packing
import LeanGeodesy.Spherical.Topology
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Surface measure on the unit sphere

Transport Mathlib's polar surface measure on the metric sphere in `E3` to the
library's `UnitSphere`. Its total mass is the familiar surface area `4π`.
The coordinate-integral cap-area formula is already proved in
`Geodesy.Projection.capArea_eq`; identifying that formula with the value of this
measure on a spherical cap remains open.
-/

namespace Geodesy.Spherical

open MeasureTheory Set
open scoped Pointwise

/-- The standard polar surface measure on `UnitSphere`, transported from
Mathlib's metric sphere by the existing homeomorphism. -/
noncomputable def surfaceAreaMeasure : Measure UnitSphere :=
  Measure.map SphereEllipsoid.unitSphereHomeomorph.symm volume.toSphere

/-- The unit sphere in three-dimensional Euclidean space has surface measure
`4π` under Mathlib's polar sphere measure. -/
theorem volume_unitSphere_toSphere_real_univ :
    volume.toSphere.real (Set.univ : Set (Metric.sphere (0 : E3) 1)) = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ]
  rw [show Module.finrank ℝ E3 = 3 by exact finrank_euclideanSpace_fin]
  rw [Measure.real]
  rw [EuclideanSpace.volume_ball_fin_three (0 : E3) 1]
  rw [ENNReal.toReal_mul]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_one]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring_nf

/-- The transported surface measure on the library's unit sphere has total
mass `4π`. -/
theorem surfaceAreaMeasure_univ :
    surfaceAreaMeasure.real Set.univ = 4 * Real.pi := by
  rw [surfaceAreaMeasure, Measure.real]
  rw [Measure.map_apply SphereEllipsoid.unitSphereHomeomorph.symm.measurable
    MeasurableSet.univ]
  simpa only [Set.preimage_univ, Measure.real] using
    volume_unitSphere_toSphere_real_univ

/-- The total surface measure as an `ENNReal`, before converting to real
values. -/
theorem surfaceAreaMeasure_univ_ennreal :
    surfaceAreaMeasure Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [surfaceAreaMeasure, Measure.map_apply SphereEllipsoid.unitSphereHomeomorph.symm.measurable
    MeasurableSet.univ, Set.preimage_univ]
  rw [Measure.toSphere_apply_univ]
  rw [show Module.finrank ℝ E3 = 3 by exact finrank_euclideanSpace_fin]
  rw [EuclideanSpace.volume_ball_fin_three (0 : E3) 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have h3 : (↑(3 : ℕ) : ENNReal) = ENNReal.ofReal (3 : ℝ) := by norm_num
  rw [h3]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ))]
  congr 1
  ring

/-- The transported polar surface measure is finite, since its total mass is
finite. -/
theorem surfaceAreaMeasure_isFinite : IsFiniteMeasure surfaceAreaMeasure := by
  rw [isFiniteMeasure_iff, surfaceAreaMeasure_univ_ennreal]
  exact ENNReal.ofReal_lt_top

/-- Every subset has measure at most the total surface area. -/
theorem surfaceAreaMeasure_apply_le_univ (s : Set UnitSphere) :
    surfaceAreaMeasure s ≤ surfaceAreaMeasure Set.univ :=
  measure_mono (Set.subset_univ s)

/-- Every subset of the unit sphere has finite surface measure. -/
theorem surfaceAreaMeasure_apply_lt_top (s : Set UnitSphere) :
    surfaceAreaMeasure s < ⊤ := by
  let hfinite : IsFiniteMeasure surfaceAreaMeasure := surfaceAreaMeasure_isFinite
  exact lt_of_le_of_lt (measure_mono (Set.subset_univ s)) hfinite.measure_univ_lt_top

private theorem continuous_geoDist_from (c : UnitSphere) :
    Continuous (fun x : UnitSphere => geoDist c x) := by
  convert continuous_geoDist.comp (continuous_const.prodMk continuous_id) using 1
  ext x
  rfl

/-- A closed spherical cap is closed in `UnitSphere`. -/
theorem isClosed_closedCap (c : UnitSphere) (r : ℝ) : IsClosed (closedCap c r) := by
  exact isClosed_Iic.preimage (continuous_geoDist_from c)

/-- A closed spherical cap is compact because the unit sphere is compact. -/
theorem isCompact_closedCap (c : UnitSphere) (r : ℝ) : IsCompact (closedCap c r) := by
  exact isCompact_univ.of_isClosed_subset (isClosed_closedCap c r) (Set.subset_univ _)

/-- A closed spherical cap is measurable. -/
theorem measurableSet_closedCap (c : UnitSphere) (r : ℝ) :
    MeasurableSet (closedCap c r) :=
  (isClosed_closedCap c r).measurableSet

/-- An open spherical cap is open in `UnitSphere`. -/
theorem isOpen_openCap (c : UnitSphere) (r : ℝ) : IsOpen (openCap c r) := by
  exact isOpen_Iio.preimage (continuous_geoDist_from c)

/-- An open spherical cap is measurable. -/
theorem measurableSet_openCap (c : UnitSphere) (r : ℝ) : MeasurableSet (openCap c r) :=
  (isOpen_openCap c r).measurableSet

/-- The distance level set forming the boundary of a cap is measurable. -/
theorem measurableSet_geoDist_eq (c : UnitSphere) (r : ℝ) :
    MeasurableSet {x : UnitSphere | geoDist c x = r} := by
  exact (continuous_geoDist_from c).measurable (measurableSet_singleton r)

private noncomputable def metricSphereMap (Q : E3 ≃ₗᵢ[ℝ] E3) :
    Metric.sphere (0 : E3) 1 → Metric.sphere (0 : E3) 1 := fun x =>
  ⟨Q x.1, by
    have hx : ‖x.1‖ = 1 := by
      have hx := x.2
      change dist x.1 0 = 1 at hx
      rw [dist_eq_norm] at hx
      simpa only [sub_zero] using hx
    apply (Metric.mem_sphere).2
    simp [dist_eq_norm, Q.norm_map, hx]⟩

/-- The radial cone inside the open unit ball over a subset of the metric unit
sphere. -/
def radialCone (s : Set (Metric.sphere (0 : E3) 1)) : Set E3 :=
  Set.Ioo (0 : ℝ) 1 • ((↑) : Metric.sphere (0 : E3) 1 → E3) '' s

/-- Every radial cone over the metric unit sphere lies in the open unit ball. -/
theorem radialCone_subset_openBall (s : Set (Metric.sphere (0 : E3) 1)) :
    radialCone s ⊆ Metric.ball (0 : E3) 1 := by
  intro x hx
  rcases Set.mem_smul.mp hx with ⟨r, hr, y, hy, hxy⟩
  rcases (Set.mem_image _ _ _).mp hy with ⟨z, hz, rfl⟩
  have hz_norm : ‖z.1‖ = 1 := by
    have hz' := z.2
    change dist z.1 0 = 1 at hz'
    rw [dist_eq_norm] at hz'
    simpa only [sub_zero] using hz'
  rw [Metric.mem_ball, dist_eq_norm, sub_zero, ← hxy, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr.1, hz_norm]
  simpa using hr.2

/-- The radial cone omits the origin because its radial parameter is positive. -/
theorem zero_not_mem_radialCone (s : Set (Metric.sphere (0 : E3) 1)) :
    (0 : E3) ∉ radialCone s := by
  intro hx
  rcases Set.mem_smul.mp hx with ⟨r, hr, y, hy, hxy⟩
  rcases (Set.mem_image _ _ _).mp hy with ⟨z, hz, rfl⟩
  have hz_norm : ‖z.1‖ = 1 := by
    have hz' := z.2
    change dist z.1 0 = 1 at hz'
    rw [dist_eq_norm] at hz'
    simpa only [sub_zero] using hz'
  have hnorm : ‖r • z.1‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hz_norm, mul_one]
  rw [hxy] at hnorm
  simp at hnorm
  exact (ne_of_gt hr.1) hnorm.symm

/-- Mathlib's polar surface measure of a measurable subset of the metric unit
sphere is three times the volume of its radial cone. -/
theorem volume_toSphere_apply_radialCone (s : Set (Metric.sphere (0 : E3) 1))
    (hs : MeasurableSet s) :
    volume.toSphere s = (3 : ENNReal) * volume (radialCone s) := by
  rw [Measure.toSphere_apply' volume hs]
  rw [show Module.finrank ℝ E3 = 3 by exact finrank_euclideanSpace_fin]
  simp [radialCone]

/-- The radial cone over a subset of the library's `UnitSphere`. -/
noncomputable def unitSphereRadialCone (s : Set UnitSphere) : Set E3 :=
  radialCone (SphereEllipsoid.unitSphereHomeomorph '' s)

private theorem radialCone_preimage (Q : E3 ≃ₗᵢ[ℝ] E3)
    (s : Set (Metric.sphere (0 : E3) 1)) :
    Q ⁻¹' radialCone s = radialCone (metricSphereMap Q ⁻¹' s) := by
  ext x
  change Q x ∈ Set.Ioo (0 : ℝ) 1 • ((↑) '' s) ↔
    x ∈ Set.Ioo (0 : ℝ) 1 • ((↑) '' (metricSphereMap Q ⁻¹' s))
  constructor
  · intro hx
    rcases Set.mem_smul.mp hx with ⟨r, hr, y, hy, hEq⟩
    rcases (Set.mem_image _ _ _).mp hy with ⟨z, hz, rfl⟩
    apply Set.mem_smul.mpr
    refine ⟨r, hr, (metricSphereMap Q.symm z).val, ?_, ?_⟩
    · apply (Set.mem_image _ _ _).mpr
      refine ⟨metricSphereMap Q.symm z, ?_, rfl⟩
      apply Set.mem_preimage.mpr
      simpa [metricSphereMap] using hz
    · apply Q.injective
      calc
        Q (r • (metricSphereMap Q.symm z).val) = r • z.1 := by simp [metricSphereMap]
        _ = Q x := hEq
  · intro hx
    rcases Set.mem_smul.mp hx with ⟨r, hr, y, hy, hEq⟩
    rcases (Set.mem_image _ _ _).mp hy with ⟨z, hz, rfl⟩
    have hz' : metricSphereMap Q z ∈ s := Set.mem_preimage.mp hz
    apply Set.mem_smul.mpr
    refine ⟨r, hr, (metricSphereMap Q z).val, ?_, ?_⟩
    · exact (Set.mem_image _ _ _).mpr ⟨metricSphereMap Q z, hz', rfl⟩
    · calc
        r • (metricSphereMap Q z).val = Q (r • z.1) := by simp [metricSphereMap]
        _ = Q x := congrArg Q hEq

private theorem metricSphereMap_continuous (Q : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (metricSphereMap Q) :=
  Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _

/-- The radial cone of a measurable subset of the metric sphere is measurable
in `E3`. -/
theorem measurableSet_radialCone (s : Set (Metric.sphere (0 : E3) 1))
    (hs : MeasurableSet s) : MeasurableSet (radialCone s) := by
  let H := homeomorphUnitSphereProd E3
  let pol : (Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ)) → E3 := Subtype.val ∘ H.symm
  have hpol : MeasurableEmbedding pol :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp H.symm.measurableEmbedding
  have hp : MeasurableSet (s ×ˢ (Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set (Ioi (0 : ℝ)))) :=
    hs.prod measurableSet_Iio
  have heq : radialCone s = pol '' (s ×ˢ (Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set (Ioi (0 : ℝ)))) := by
    ext x
    change x ∈ Set.Ioo (0 : ℝ) 1 • ((↑) '' s) ↔
      x ∈ pol '' (s ×ˢ (Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩ : Set (Ioi (0 : ℝ))))
    constructor
    · intro hx
      rcases Set.mem_smul.mp hx with ⟨r, ⟨hr0, hr1⟩, y, hy, hxy⟩
      rcases (Set.mem_image _ _ _).mp hy with ⟨z, hz, rfl⟩
      apply (Set.mem_image _ _ _).mpr
      refine ⟨(z, ⟨r, hr0⟩), ⟨hz, hr1⟩, ?_⟩
      simp [pol, H, homeomorphUnitSphereProd_symm_apply_coe, hxy]
    · rintro ⟨⟨z, r⟩, ⟨hz, hr1⟩, hxr⟩
      have hr0 : 0 < (r : ℝ) := r.2
      have hr1' : (r : ℝ) < 1 := hr1
      apply Set.mem_smul.mpr
      refine ⟨r, ⟨hr0, hr1'⟩, z.1, ?_, ?_⟩
      · exact (Set.mem_image _ _ _).mpr ⟨z, hz, rfl⟩
      · simpa [pol, H, homeomorphUnitSphereProd_symm_apply_coe] using hxr
  rw [heq]
  exact hpol.measurableSet_image' hp

/-- The radial cone over a measurable subset of `UnitSphere` is measurable. -/
theorem measurableSet_unitSphereRadialCone (s : Set UnitSphere) (hs : MeasurableSet s) :
    MeasurableSet (unitSphereRadialCone s) := by
  apply measurableSet_radialCone
  exact SphereEllipsoid.unitSphereHomeomorph.measurableEmbedding.measurableSet_image' hs

/-- The transported surface measure of a measurable set in `UnitSphere` is
three times the volume of its radial cone. -/
theorem surfaceAreaMeasure_apply_eq_three_mul_volume (s : Set UnitSphere)
    (hs : MeasurableSet s) :
    surfaceAreaMeasure s = (3 : ENNReal) * volume (unitSphereRadialCone s) := by
  rw [surfaceAreaMeasure]
  rw [Measure.map_apply SphereEllipsoid.unitSphereHomeomorph.symm.measurable hs]
  have hpre : SphereEllipsoid.unitSphereHomeomorph.symm ⁻¹' s =
      SphereEllipsoid.unitSphereHomeomorph '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨SphereEllipsoid.unitSphereHomeomorph.symm x, hx,
        SphereEllipsoid.unitSphereHomeomorph.apply_symm_apply x⟩
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy]
      simpa using hy
  rw [hpre]
  rw [volume_toSphere_apply_radialCone _
    (SphereEllipsoid.unitSphereHomeomorph.measurableEmbedding.measurableSet_image' hs)]
  rfl

private theorem radialCone_volume_invariant (Q : E3 ≃ₗᵢ[ℝ] E3)
    (s : Set (Metric.sphere (0 : E3) 1)) (hs : MeasurableSet s) :
    volume (radialCone (metricSphereMap Q ⁻¹' s)) = volume (radialCone s) := by
  have hQ : MeasurePreserving Q volume volume := Q.measurePreserving
  calc
    volume (radialCone (metricSphereMap Q ⁻¹' s)) = volume (Q ⁻¹' radialCone s) := by
      rw [radialCone_preimage]
    _ = (Measure.map Q volume) (radialCone s) := by
      rw [Measure.map_apply Q.continuous.measurable (measurableSet_radialCone s hs)]
    _ = volume (radialCone s) := by rw [hQ.map_eq]

private theorem volume_toSphere_map_metricSphereMap (Q : E3 ≃ₗᵢ[ℝ] E3) :
    Measure.map (metricSphereMap Q) (volume.toSphere : Measure (Metric.sphere (0 : E3) 1)) =
      volume.toSphere := by
  ext s hs
  rw [Measure.map_apply (metricSphereMap_continuous Q).measurable hs]
  rw [Measure.toSphere_apply' volume (hs.preimage (metricSphereMap_continuous Q).measurable)]
  rw [Measure.toSphere_apply' volume hs]
  rw [show Module.finrank ℝ E3 = 3 by exact finrank_euclideanSpace_fin]
  have hvol := radialCone_volume_invariant Q s hs
  simpa [radialCone] using congrArg (fun z : ENNReal => 3 * z) hvol

private theorem mapUnitSphere_eq_metricSphereMap (Q : E3 ≃ₗᵢ[ℝ] E3) (x : UnitSphere) :
    mapUnitSphere Q x = SphereEllipsoid.unitSphereHomeomorph.symm
      (metricSphereMap Q (SphereEllipsoid.unitSphereHomeomorph x)) := by
  apply Subtype.ext
  rfl

private theorem mapUnitSphere_continuous (Q : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (mapUnitSphere Q : UnitSphere → UnitSphere) := by
  apply Continuous.congr (g := fun x => SphereEllipsoid.unitSphereHomeomorph.symm
    (metricSphereMap Q (SphereEllipsoid.unitSphereHomeomorph x)))
  · exact SphereEllipsoid.unitSphereHomeomorph.continuous_invFun.comp
      ((metricSphereMap_continuous Q).comp SphereEllipsoid.unitSphereHomeomorph.continuous_toFun)
  · intro x
    exact (mapUnitSphere_eq_metricSphereMap Q x).symm

/-- The polar surface measure on the unit sphere is invariant under every
orthogonal linear transformation of `E3`. -/
theorem surfaceAreaMeasure_mapUnitSphere (Q : E3 ≃ₗᵢ[ℝ] E3) :
    Measure.map (mapUnitSphere Q) surfaceAreaMeasure = surfaceAreaMeasure := by
  rw [surfaceAreaMeasure]
  calc
    Measure.map (mapUnitSphere Q) (Measure.map SphereEllipsoid.unitSphereHomeomorph.symm volume.toSphere) =
        Measure.map (mapUnitSphere Q ∘ SphereEllipsoid.unitSphereHomeomorph.symm) volume.toSphere := by
      rw [Measure.map_map (mapUnitSphere_continuous Q).measurable
        SphereEllipsoid.unitSphereHomeomorph.symm.measurable]
    _ = Measure.map (SphereEllipsoid.unitSphereHomeomorph.symm ∘ metricSphereMap Q) volume.toSphere := by
      rfl
    _ = Measure.map SphereEllipsoid.unitSphereHomeomorph.symm
        (Measure.map (metricSphereMap Q) volume.toSphere) := by
      rw [Measure.map_map SphereEllipsoid.unitSphereHomeomorph.symm.measurable
        (metricSphereMap_continuous Q).measurable]
    _ = Measure.map SphereEllipsoid.unitSphereHomeomorph.symm volume.toSphere := by
      rw [volume_toSphere_map_metricSphereMap]

/-- Every pair of points on the unit sphere is related by an orthogonal
linear isometry. This uses Mathlib's reflection in the orthogonal complement
of the span of their difference. -/
noncomputable def isometryBetweenUnitSphere (c d : UnitSphere) : E3 ≃ₗᵢ[ℝ] E3 :=
  Submodule.reflection (ℝ ∙ (c.1 - d.1))ᗮ

theorem isometryBetweenUnitSphere_apply (c d : UnitSphere) :
    isometryBetweenUnitSphere c d c.1 = d.1 := by
  apply Submodule.reflection_sub
  rw [c.2, d.2]

/-- An orthogonal map sends the cap about its image center back to the
original cap under inverse image. -/
theorem preimage_closedCap_mapUnitSphere (Q : E3 ≃ₗᵢ[ℝ] E3)
    (c : UnitSphere) (r : ℝ) :
    (mapUnitSphere Q) ⁻¹' closedCap (mapUnitSphere Q c) r = closedCap c r := by
  ext x
  change geoDist (mapUnitSphere Q c) (mapUnitSphere Q x) ≤ r ↔ geoDist c x ≤ r
  rw [geoDist_mapUnitSphere]

/-- Surface measure is unchanged when a cap and its center are both mapped by
an orthogonal linear isometry. -/
theorem surfaceAreaMeasure_closedCap_mapUnitSphere (Q : E3 ≃ₗᵢ[ℝ] E3)
    (c : UnitSphere) (r : ℝ) :
    surfaceAreaMeasure (closedCap (mapUnitSphere Q c) r) =
      surfaceAreaMeasure (closedCap c r) := by
  calc
    surfaceAreaMeasure (closedCap (mapUnitSphere Q c) r) =
        (Measure.map (mapUnitSphere Q) surfaceAreaMeasure)
          (closedCap (mapUnitSphere Q c) r) := by
            rw [surfaceAreaMeasure_mapUnitSphere]
    _ = surfaceAreaMeasure ((mapUnitSphere Q) ⁻¹'
        closedCap (mapUnitSphere Q c) r) :=
      Measure.map_apply (mapUnitSphere_continuous Q).measurable
        (measurableSet_closedCap (mapUnitSphere Q c) r)
    _ = surfaceAreaMeasure (closedCap c r) := by
      rw [preimage_closedCap_mapUnitSphere]

/-- The measure of a spherical cap does not depend on its center. -/
theorem surfaceAreaMeasure_closedCap_center_independent (c d : UnitSphere) (r : ℝ) :
    surfaceAreaMeasure (closedCap c r) = surfaceAreaMeasure (closedCap d r) := by
  let Q := isometryBetweenUnitSphere c d
  have hQ : mapUnitSphere Q c = d := by
    apply Subtype.ext
    exact isometryBetweenUnitSphere_apply c d
  rw [← hQ]
  exact (surfaceAreaMeasure_closedCap_mapUnitSphere Q c r).symm

end Geodesy.Spherical
