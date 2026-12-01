import LeanGeodesy.Spherical.HemisphereIntersection
import LeanGeodesy.Spherical.RadialCone
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Tangent angles and inward normals for spherical triangles

This module records the vertex-based construction and proves the local
supplementary-angle identity needed to connect it to Girard's formula.
-/

namespace Geodesy.Spherical

open Real Matrix WithLp InnerProductGeometry
open scoped RealInnerProductSpace

/-- The Euclidean cross product, transported to `E3`. -/
noncomputable def sphericalCross (a b : E3) : E3 :=
  toLp 2 (crossProduct (ofLp a) (ofLp b))

/-- The tangent direction at `a` toward the great-circle arc to `b`. -/
noncomputable def sphericalTangent (a b : UnitSphere) : E3 :=
  b.1 - inner ℝ a.1 b.1 • a.1

/-- The inward unit normal to the oriented great circle from `a` to `b`. -/
noncomputable def inwardEdgeNormal (a b : UnitSphere)
    (hab : sphericalCross a.1 b.1 ≠ 0) : UnitSphere :=
  normalizeUnitSphere (sphericalCross a.1 b.1) hab

/-- The angle at vertex `a`, defined from the two tangent directions. -/
noncomputable def sphericalInteriorAngle (a b c : UnitSphere) : ℝ :=
  InnerProductGeometry.angle (sphericalTangent a b) (sphericalTangent a c)

private theorem inner_sphericalCross (a b c d : E3) :
    inner ℝ (sphericalCross a b) (sphericalCross c d) =
      inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    cross_dot_cross, dotProduct_comm]

private theorem inner_left_sphericalCross_zero (a b : E3) :
    inner ℝ a (sphericalCross a b) = 0 := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, dot_self_cross]

private theorem inner_right_sphericalCross_zero (a b : E3) :
    inner ℝ b (sphericalCross a b) = 0 := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, dot_cross_self]

private theorem inner_sphericalTriple_cyclic (a b c : E3) :
    inner ℝ a (sphericalCross b c) = inner ℝ b (sphericalCross c a) := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
  exact triple_product_permutation (ofLp a) (ofLp b) (ofLp c)

private theorem inner_sphericalTriple_cyclic' (a b c : E3) :
    inner ℝ a (sphericalCross b c) = inner ℝ c (sphericalCross a b) := by
  calc
    inner ℝ a (sphericalCross b c) = inner ℝ b (sphericalCross c a) :=
      inner_sphericalTriple_cyclic a b c
    _ = inner ℝ c (sphericalCross a b) := inner_sphericalTriple_cyclic b c a

private theorem inner_inwardEdgeNormal_formula (a b x : UnitSphere)
    (hab : sphericalCross a.1 b.1 ≠ 0) :
    inner ℝ x.1 (inwardEdgeNormal a b hab).1 =
      inner ℝ x.1 (sphericalCross a.1 b.1) / ‖sphericalCross a.1 b.1‖ := by
  have hnorm : ‖sphericalCross a.1 b.1‖ ≠ 0 := (norm_pos_iff.mpr hab).ne'
  simp [inwardEdgeNormal, normalizeUnitSphere, real_inner_smul_right,
    div_eq_mul_inv]
  ring

private theorem inner_sphericalTangent (a b c : UnitSphere) :
    inner ℝ (sphericalTangent a b) (sphericalTangent a c) =
      inner ℝ b.1 c.1 - inner ℝ a.1 b.1 * inner ℝ a.1 c.1 := by
  simp [sphericalTangent, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm b.1 a.1, a.2]
  ring

private theorem norm_sphericalCross_eq_tangent (a b : UnitSphere) :
    ‖sphericalCross a.1 b.1‖ = ‖sphericalTangent a b‖ := by
  have hc := inner_sphericalCross a.1 b.1 a.1 b.1
  have ht := inner_sphericalTangent a b b
  have ha : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
  have hb : inner ℝ b.1 b.1 = 1 := by rw [real_inner_self_eq_norm_sq, b.2]; norm_num
  have hs : inner ℝ a.1 b.1 = inner ℝ b.1 a.1 := real_inner_comm _ _
  have hn1 := real_inner_self_eq_norm_sq (sphericalCross a.1 b.1)
  have hn2 := real_inner_self_eq_norm_sq (sphericalTangent a b)
  rw [ha, hb, hs] at hc
  rw [hb, hs] at ht
  rw [hn1] at hc
  rw [hn2] at ht
  nlinarith [norm_nonneg (sphericalCross a.1 b.1),
    norm_nonneg (sphericalTangent a b)]

private theorem inner_inwardEdgeNormals_eq_neg_cos_angle
    (a b c : UnitSphere)
    (hab : sphericalCross a.1 b.1 ≠ 0)
    (hca : sphericalCross c.1 a.1 ≠ 0) :
    inner ℝ (inwardEdgeNormal a b hab).1 (inwardEdgeNormal c a hca).1 =
      -Real.cos (sphericalInteriorAngle a b c) := by
  have hta : ‖sphericalTangent a b‖ ≠ 0 := by
    intro h
    apply hab
    have := norm_sphericalCross_eq_tangent a b
    rw [h] at this
    exact norm_eq_zero.mp this
  have htc : ‖sphericalTangent a c‖ ≠ 0 := by
    intro h
    apply hca
    have hanti : sphericalCross c.1 a.1 = -sphericalCross a.1 c.1 := by
      have hraw := cross_anticomm (ofLp a.1) (ofLp c.1)
      change toLp 2 (crossProduct (ofLp c.1) (ofLp a.1)) =
        -toLp 2 (crossProduct (ofLp a.1) (ofLp c.1))
      rw [← WithLp.toLp_neg]
      exact congrArg (toLp 2) hraw.symm
    have hcross : ‖sphericalCross c.1 a.1‖ = ‖sphericalTangent a c‖ := by
      rw [hanti, norm_neg, norm_sphericalCross_eq_tangent]
    rw [h] at hcross
    exact norm_eq_zero.mp hcross
  have hnormab : ‖sphericalCross a.1 b.1‖ = ‖sphericalTangent a b‖ :=
    norm_sphericalCross_eq_tangent a b
  have hnormca : ‖sphericalCross c.1 a.1‖ = ‖sphericalTangent a c‖ := by
    have hanti : sphericalCross c.1 a.1 = -sphericalCross a.1 c.1 := by
      have hraw := cross_anticomm (ofLp a.1) (ofLp c.1)
      change toLp 2 (crossProduct (ofLp c.1) (ofLp a.1)) =
        -toLp 2 (crossProduct (ofLp a.1) (ofLp c.1))
      rw [← WithLp.toLp_neg]
      exact congrArg (toLp 2) hraw.symm
    rw [hanti, norm_neg, norm_sphericalCross_eq_tangent]
  have hcrossdot : inner ℝ (sphericalCross a.1 b.1)
      (sphericalCross c.1 a.1) =
      -inner ℝ (sphericalTangent a b) (sphericalTangent a c) := by
    rw [inner_sphericalCross, inner_sphericalTangent]
    have haa : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
    rw [haa, real_inner_comm b.1 a.1, real_inner_comm c.1 a.1]
    ring
  have hnormprod : ‖sphericalCross a.1 b.1‖ * ‖sphericalCross c.1 a.1‖ =
      ‖sphericalTangent a b‖ * ‖sphericalTangent a c‖ := by
    rw [hnormab, hnormca]
  have hcos := cos_angle_mul_norm_mul_norm
    (sphericalTangent a b) (sphericalTangent a c)
  unfold sphericalInteriorAngle
  simp only [inwardEdgeNormal, normalizeUnitSphere]
  rw [real_inner_smul_left, real_inner_smul_right, hcrossdot]
  field_simp [hta, htc] at hcos ⊢
  rw [hnormab, hnormca]
  linarith

/-- At a vertex, the angle between the two tangent directions is supplementary
to the spherical distance between the corresponding inward edge normals. -/
theorem sphericalInteriorAngle_eq_pi_sub_normalGeoDist
    (a b c : UnitSphere)
    (hab : sphericalCross a.1 b.1 ≠ 0)
    (hca : sphericalCross c.1 a.1 ≠ 0) :
    sphericalInteriorAngle a b c =
      Real.pi - geoDist (inwardEdgeNormal a b hab) (inwardEdgeNormal c a hca) := by
  have hangle0 : 0 ≤ sphericalInteriorAngle a b c := angle_nonneg _ _
  have hangleπ : sphericalInteriorAngle a b c ≤ Real.pi := angle_le_pi _ _
  rw [geoDist_eq_arccos_inner,
    inner_inwardEdgeNormals_eq_neg_cos_angle a b c hab hca,
    Real.arccos_neg, Real.arccos_cos hangle0 hangleπ]
  ring

/-- A positively oriented nondegenerate spherical triangle configuration.
The nonzero edge-normal conditions make every edge great circle and every
vertex tangent direction well-defined. The determinant condition selects the
positive cyclic orientation used to call the resulting region a triangle. -/
def IsPositiveSphericalTriangle (a b c : UnitSphere) : Prop :=
  0 < inner ℝ a.1 (sphericalCross b.1 c.1) ∧
    sphericalCross a.1 b.1 ≠ 0 ∧
    sphericalCross b.1 c.1 ≠ 0 ∧
    sphericalCross c.1 a.1 ≠ 0

/-- The closed vertex-defined spherical triangle, given by the inward
hemispheres of its three oriented great-circle edges. -/
noncomputable def vertexSphericalTriangle (a b c : UnitSphere)
    (h : IsPositiveSphericalTriangle a b c) : Set UnitSphere :=
  hemisphereTripleIntersection
    (inwardEdgeNormal a b h.2.1)
    (inwardEdgeNormal b c h.2.2.1)
    (inwardEdgeNormal c a h.2.2.2)

/-- The strict interior cut out by the three inward edge hemispheres. -/
noncomputable def openVertexSphericalTriangle (a b c : UnitSphere)
    (h : IsPositiveSphericalTriangle a b c) : Set UnitSphere :=
  openHemisphereTripleIntersection
    (inwardEdgeNormal a b h.2.1)
    (inwardEdgeNormal b c h.2.2.1)
    (inwardEdgeNormal c a h.2.2.2)

theorem measurableSet_vertexSphericalTriangle (a b c : UnitSphere)
    (h : IsPositiveSphericalTriangle a b c) :
    MeasurableSet (vertexSphericalTriangle a b c h) :=
  measurableSet_hemisphereTripleIntersection _ _ _

theorem measurableSet_openVertexSphericalTriangle (a b c : UnitSphere)
    (h : IsPositiveSphericalTriangle a b c) :
    MeasurableSet (openVertexSphericalTriangle a b c h) :=
  measurableSet_openHemisphereTripleIntersection _ _ _

theorem surfaceAreaMeasure_vertexSphericalTriangle_eq_open (a b c : UnitSphere)
    (h : IsPositiveSphericalTriangle a b c) :
    surfaceAreaMeasure (vertexSphericalTriangle a b c h) =
      surfaceAreaMeasure (openVertexSphericalTriangle a b c h) :=
  surfaceAreaMeasure_hemisphereTripleIntersection_eq_open _ _ _

/-- The geometric interior angles of a vertex-defined spherical triangle. -/
noncomputable def vertexInteriorAngleA (a b c : UnitSphere) : ℝ :=
  sphericalInteriorAngle a b c

noncomputable def vertexInteriorAngleB (a b c : UnitSphere) : ℝ :=
  sphericalInteriorAngle b c a

noncomputable def vertexInteriorAngleC (a b c : UnitSphere) : ℝ :=
  sphericalInteriorAngle c a b

/-- The three vertices lie on the corresponding closed hemispheres. -/
theorem vertexSphericalTriangle_vertices (a b c : UnitSphere)
    (h : IsPositiveSphericalTriangle a b c) :
    a ∈ vertexSphericalTriangle a b c h ∧
      b ∈ vertexSphericalTriangle a b c h ∧
      c ∈ vertexSphericalTriangle a b c h := by
  let nAB := inwardEdgeNormal a b h.2.1
  let nBC := inwardEdgeNormal b c h.2.2.1
  let nCA := inwardEdgeNormal c a h.2.2.2
  have hABa : inner ℝ a.1 nAB.1 = 0 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_left_sphericalCross_zero]
    simp
  have hABb : inner ℝ b.1 nAB.1 = 0 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_right_sphericalCross_zero]
    simp
  have hBCb : inner ℝ b.1 nBC.1 = 0 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_left_sphericalCross_zero]
    simp
  have hBCc : inner ℝ c.1 nBC.1 = 0 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_right_sphericalCross_zero]
    simp
  have hCAc : inner ℝ c.1 nCA.1 = 0 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_left_sphericalCross_zero]
    simp
  have hCAa : inner ℝ a.1 nCA.1 = 0 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_right_sphericalCross_zero]
    simp
  have hBCa : 0 < inner ℝ a.1 nBC.1 := by
    rw [inner_inwardEdgeNormal_formula]
    exact div_pos h.1 (norm_pos_iff.mpr h.2.2.1)
  have hCA_b : 0 < inner ℝ b.1 nCA.1 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_sphericalTriple_cyclic' b.1 c.1 a.1]
    exact div_pos h.1 (norm_pos_iff.mpr h.2.2.2)
  have hABc : 0 < inner ℝ c.1 nAB.1 := by
    rw [inner_inwardEdgeNormal_formula]
    rw [inner_sphericalTriple_cyclic' c.1 a.1 b.1,
      inner_sphericalTriple_cyclic' b.1 c.1 a.1]
    exact div_pos h.1 (norm_pos_iff.mpr h.2.1)
  refine ⟨?_, ?_, ?_⟩
  · change (0 ≤ inner ℝ nAB.1 a.1 ∧ 0 ≤ inner ℝ nBC.1 a.1) ∧
      0 ≤ inner ℝ nCA.1 a.1
    exact ⟨⟨by simpa [real_inner_comm] using hABa.ge,
      by simpa [real_inner_comm] using hBCa.le⟩,
      by simpa [real_inner_comm] using hCAa.ge⟩
  · change (0 ≤ inner ℝ nAB.1 b.1 ∧ 0 ≤ inner ℝ nBC.1 b.1) ∧
      0 ≤ inner ℝ nCA.1 b.1
    exact ⟨⟨by simpa [real_inner_comm] using hABb.ge,
      by simpa [real_inner_comm] using hBCb.ge⟩,
      by simpa [real_inner_comm] using hCA_b.le⟩
  · change (0 ≤ inner ℝ nAB.1 c.1 ∧ 0 ≤ inner ℝ nBC.1 c.1) ∧
      0 ≤ inner ℝ nCA.1 c.1
    exact ⟨⟨by simpa [real_inner_comm] using hABc.le,
      by simpa [real_inner_comm] using hBCc.ge⟩,
      by simpa [real_inner_comm] using hCAc.ge⟩

/-- A positive determinant supplies a point in the strict interior of all
three edge hemispheres. -/
theorem exists_mem_open_vertexSphericalTriangle (a b c : UnitSphere)
    (h : IsPositiveSphericalTriangle a b c) :
    ∃ x : UnitSphere,
      0 < inner ℝ (inwardEdgeNormal a b h.2.1).1 x.1 ∧
      0 < inner ℝ (inwardEdgeNormal b c h.2.2.1).1 x.1 ∧
      0 < inner ℝ (inwardEdgeNormal c a h.2.2.2).1 x.1 := by
  let s : E3 := a.1 + b.1 + c.1
  have hsAB : 0 < inner ℝ s (sphericalCross a.1 b.1) := by
    dsimp [s]
    rw [inner_add_left, inner_add_left]
    rw [inner_left_sphericalCross_zero, inner_right_sphericalCross_zero]
    rw [inner_sphericalTriple_cyclic' c.1 a.1 b.1,
      inner_sphericalTriple_cyclic' b.1 c.1 a.1]
    linarith [h.1]
  have hsBC : 0 < inner ℝ s (sphericalCross b.1 c.1) := by
    dsimp [s]
    rw [inner_add_left, inner_add_left]
    rw [inner_left_sphericalCross_zero, inner_right_sphericalCross_zero]
    linarith [h.1]
  have hsCA : 0 < inner ℝ s (sphericalCross c.1 a.1) := by
    dsimp [s]
    rw [inner_add_left, inner_add_left]
    rw [inner_right_sphericalCross_zero c.1 a.1,
      inner_sphericalTriple_cyclic' b.1 c.1 a.1,
      inner_left_sphericalCross_zero c.1 a.1]
    linarith [h.1]
  have hs : s ≠ 0 := by
    intro hz
    have hz' := congrArg (fun x : E3 => inner ℝ x (sphericalCross a.1 b.1)) hz
    simp only [inner_zero_left] at hz'
    linarith [hsAB]
  let x := normalizeUnitSphere s hs
  refine ⟨x, ?_, ?_, ?_⟩
  · have hpos : 0 < inner ℝ x.1 (sphericalCross a.1 b.1) := by
      simp [x, normalizeUnitSphere, real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hs)) hsAB
    have hnormal := inner_inwardEdgeNormal_formula a b x h.2.1
    rw [real_inner_comm, inner_inwardEdgeNormal_formula]
    exact div_pos hpos (norm_pos_iff.mpr h.2.1)
  · have hpos : 0 < inner ℝ x.1 (sphericalCross b.1 c.1) := by
      simp [x, normalizeUnitSphere, real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hs)) hsBC
    have hnormal := inner_inwardEdgeNormal_formula b c x h.2.2.1
    rw [real_inner_comm, inner_inwardEdgeNormal_formula]
    exact div_pos hpos (norm_pos_iff.mpr h.2.2.1)
  · have hpos : 0 < inner ℝ x.1 (sphericalCross c.1 a.1) := by
      simp [x, normalizeUnitSphere, real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hs)) hsCA
    have hnormal := inner_inwardEdgeNormal_formula c a x h.2.2.2
    rw [real_inner_comm, inner_inwardEdgeNormal_formula]
    exact div_pos hpos (norm_pos_iff.mpr h.2.2.2)

/-- The area of the vertex-defined triangle is its spherical excess. -/
theorem surfaceAreaMeasure_vertexSphericalTriangle_girard
    (a b c : UnitSphere) (h : IsPositiveSphericalTriangle a b c) :
    (surfaceAreaMeasure (vertexSphericalTriangle a b c h)).toReal =
      vertexInteriorAngleA a b c + vertexInteriorAngleB a b c +
        vertexInteriorAngleC a b c - Real.pi := by
  let nAB := inwardEdgeNormal a b h.2.1
  let nBC := inwardEdgeNormal b c h.2.2.1
  let nCA := inwardEdgeNormal c a h.2.2.2
  have hA := sphericalInteriorAngle_eq_pi_sub_normalGeoDist
    a b c h.2.1 h.2.2.2
  have hB := sphericalInteriorAngle_eq_pi_sub_normalGeoDist
    b c a h.2.2.1 h.2.1
  have hC := sphericalInteriorAngle_eq_pi_sub_normalGeoDist
    c a b h.2.2.2 h.2.2.1
  have hArea := surfaceAreaMeasure_hemisphereTripleIntersection nAB nBC nCA
  change (surfaceAreaMeasure (hemisphereTripleIntersection nAB nBC nCA)).toReal = _
  change sphericalInteriorAngle b c a =
      Real.pi - geoDist nBC (inwardEdgeNormal a b h.2.1) at hB
  change sphericalInteriorAngle c a b =
      Real.pi - geoDist nCA nBC at hC
  change sphericalInteriorAngle a b c = Real.pi - geoDist nAB nCA at hA
  rw [hArea]
  rw [geoDist_comm nAB nCA] at hA
  rw [geoDist_comm nBC nAB] at hB
  rw [geoDist_comm nCA nBC] at hC
  dsimp [vertexInteriorAngleA, vertexInteriorAngleB, vertexInteriorAngleC]
  rw [hA, hB, hC]
  linarith

/-- ENNReal form of Girard's formula for the vertex-defined triangle. -/
theorem surfaceAreaMeasure_vertexSphericalTriangle_girard_ennreal
    (a b c : UnitSphere) (h : IsPositiveSphericalTriangle a b c) :
    surfaceAreaMeasure (vertexSphericalTriangle a b c h) =
      ENNReal.ofReal (vertexInteriorAngleA a b c + vertexInteriorAngleB a b c +
        vertexInteriorAngleC a b c - Real.pi) := by
  rw [← ENNReal.ofReal_toReal
    (surfaceAreaMeasure_apply_lt_top (vertexSphericalTriangle a b c h)).ne,
    surfaceAreaMeasure_vertexSphericalTriangle_girard]

/-- The positive coordinate-axis vertices, used to check the octant case. -/
private theorem unitVec3 {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖vec3 x y z‖ = 1 := by
  have hs : ‖vec3 x y z‖ ^ 2 = 1 := by rw [norm_vec3_sq]; exact h
  have hn := norm_nonneg (vec3 x y z)
  nlinarith

noncomputable def octantVertexX : UnitSphere :=
  ⟨vec3 1 0 0, unitVec3 (by norm_num)⟩

noncomputable def octantVertexY : UnitSphere :=
  ⟨vec3 0 1 0, unitVec3 (by norm_num)⟩

noncomputable def octantVertexZ : UnitSphere :=
  ⟨vec3 0 0 1, unitVec3 (by norm_num)⟩

theorem sphericalCross_octantXY :
    sphericalCross octantVertexX.1 octantVertexY.1 = octantVertexZ.1 := by
  ext i
  fin_cases i <;> simp [sphericalCross, octantVertexX, octantVertexY,
    octantVertexZ, cross_apply, vec3]

theorem sphericalCross_octantYZ :
    sphericalCross octantVertexY.1 octantVertexZ.1 = octantVertexX.1 := by
  ext i
  fin_cases i <;> simp [sphericalCross, octantVertexX, octantVertexY,
    octantVertexZ, cross_apply, vec3]

theorem sphericalCross_octantZX :
    sphericalCross octantVertexZ.1 octantVertexX.1 = octantVertexY.1 := by
  ext i
  fin_cases i <;> simp [sphericalCross, octantVertexX, octantVertexY,
    octantVertexZ, cross_apply, vec3]

theorem octant_isPositiveSphericalTriangle :
    IsPositiveSphericalTriangle octantVertexX octantVertexY octantVertexZ := by
  have hx : octantVertexX.1 ≠ 0 := by
    intro h
    have hi := congrArg (fun x : E3 => x 0) h
    norm_num [octantVertexX, vec3] at hi
  have hy : octantVertexY.1 ≠ 0 := by
    intro h
    have hi := congrArg (fun x : E3 => x 1) h
    norm_num [octantVertexY, vec3] at hi
  have hz : octantVertexZ.1 ≠ 0 := by
    intro h
    have hi := congrArg (fun x : E3 => x 2) h
    norm_num [octantVertexZ, vec3] at hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sphericalCross_octantYZ]
    change 0 < inner ℝ (vec3 1 0 0) (vec3 1 0 0)
    rw [real_inner_self_eq_norm_sq, norm_vec3_sq]
    norm_num
  · rw [sphericalCross_octantXY]
    exact hz
  · rw [sphericalCross_octantYZ]
    exact hx
  · rw [sphericalCross_octantZX]
    exact hy

theorem vertexInteriorAngleA_octant :
    vertexInteriorAngleA octantVertexX octantVertexY octantVertexZ = Real.pi / 2 := by
  norm_num [vertexInteriorAngleA, sphericalInteriorAngle, sphericalTangent,
    octantVertexX, octantVertexY, octantVertexZ, inner_vec3, angle]

theorem vertexInteriorAngleB_octant :
    vertexInteriorAngleB octantVertexX octantVertexY octantVertexZ = Real.pi / 2 := by
  norm_num [vertexInteriorAngleB, sphericalInteriorAngle, sphericalTangent,
    octantVertexX, octantVertexY, octantVertexZ, inner_vec3, angle]

theorem vertexInteriorAngleC_octant :
    vertexInteriorAngleC octantVertexX octantVertexY octantVertexZ = Real.pi / 2 := by
  norm_num [vertexInteriorAngleC, sphericalInteriorAngle, sphericalTangent,
    octantVertexX, octantVertexY, octantVertexZ, inner_vec3, angle]

theorem surfaceAreaMeasure_octant_girard :
    (surfaceAreaMeasure (vertexSphericalTriangle octantVertexX octantVertexY
      octantVertexZ octant_isPositiveSphericalTriangle)).toReal = Real.pi / 2 := by
  rw [surfaceAreaMeasure_vertexSphericalTriangle_girard,
    vertexInteriorAngleA_octant, vertexInteriorAngleB_octant, vertexInteriorAngleC_octant]
  ring

end Geodesy.Spherical
