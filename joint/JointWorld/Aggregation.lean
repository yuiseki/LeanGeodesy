import LeanGeospatial
import LeanSpatialStatistics

/-!
# Joint E: spatial weights from region adjacency (LeanGeospatial × LeanSpatialStatistics)

Spatial units given as regions `R : ι → Set M` (LeanGeospatial) define the
contiguity weights `wᵢⱼ = 1` when `i ≠ j` and the regions intersect (share at
least a point, LeanGeospatial's `Intersects`), else `0`
(`intersectionWeights`). They are nonnegative, symmetric and have zero
diagonal (`intersectionWeights_props`), the properties LeanSpatialStatistics'
Moran and Geary theorems use. A coarser partition merges units; totals of an
additive quantity are preserved by any regrouping (`sum_zoneTotal`), while
means, variances and slopes change (`maup_variance`, `maup_slope`).
-/

namespace JointWorld

open SpatialStatistics Geospatial

variable {M ι : Type*} [DecidableEq ι]

open Classical in
/-- Contiguity weights from region intersection. -/
noncomputable def intersectionWeights (R : ι → Set M) : Matrix ι ι ℝ :=
  fun i j => if i ≠ j ∧ Intersects (R i) (R j) then 1 else 0

theorem intersectionWeights_props (R : ι → Set M) :
    WNonneg (intersectionWeights R) ∧ (intersectionWeights R).IsSymm ∧
      ZeroDiag (intersectionWeights R) := by
  classical
  refine ⟨fun i j => ?_, ?_, fun i => by simp [intersectionWeights]⟩
  · unfold intersectionWeights; split_ifs <;> norm_num
  · ext i j
    simp only [Matrix.transpose_apply, intersectionWeights]
    congr 1
    exact propext ⟨fun h => ⟨Ne.symm h.1, intersects_symm h.2⟩, fun h => ⟨Ne.symm h.1, intersects_symm h.2⟩⟩

end JointWorld
