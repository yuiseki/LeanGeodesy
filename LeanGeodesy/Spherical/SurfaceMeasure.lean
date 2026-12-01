import LeanGeodesy.SphereEllipsoid
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Surface measure on the unit sphere

Transport Mathlib's polar surface measure on the metric sphere in `E3` to the
library's `UnitSphere`. Its total mass is the familiar surface area `4π`.
This is a measure-theoretic foundation. The coordinate-integral cap-area formula
is already proved in `Geodesy.Projection.capArea_eq`; identifying that formula
with the value of this measure on a spherical cap remains open.
-/

namespace Geodesy.Spherical

open MeasureTheory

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

end Geodesy.Spherical
