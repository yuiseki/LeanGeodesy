import LeanGeodesy.Spherical.TriangleAngle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Convex polygons on the sphere

The vertices are `v 0, …, v n` on the unit sphere, counterclockwise seen from outside; `tri a b c` is the
determinant of three vectors. The region is the intersection of the hemispheres on the left of the sides.

* `isConvex_of_left`: if every vertex lies on the left of each side that it does not belong to, any three
  vertices in their order turn left (`IsConvex`).
* `polygonRegion_succ`: a polygon is the polygon without its last vertex and one triangle.
* `area_polygonRegion`: **the area is the sum of the interior angles less `(number of vertices - 2) π`.**
* `area_compl_polygonRegion`: the other side of the same ring.
* `centroidRegion_eq`, `centroidRegion_reverse`: **choosing for each side the hemisphere that contains the sum
  of the vertices gives this region, for both directions of the ring.**
-/

namespace Geodesy.Spherical

open Real Set MeasureTheory

/-- The determinant of three vectors. -/
noncomputable def tri (a b c : E3) : ℝ := inner ℝ (sphericalCross a b) c

theorem tri_eq (a b c : E3) : tri a b c =
    a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp only [tri, sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross_apply,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem tri_cyclic (a b c : E3) : tri a b c = tri b c a := by simp only [tri_eq]; ring
theorem tri_swap (a b c : E3) : tri b a c = -tri a b c := by simp only [tri_eq]; ring
theorem tri_left (a b : E3) : tri a b a = 0 := by simp only [tri_eq]; ring
theorem tri_right (a b : E3) : tri a b b = 0 := by simp only [tri_eq]; ring

/-- Cramer's rule. -/
theorem cramer (a b c x : E3) : tri a b c • x = tri b c x • a + tri c a x • b + tri a b x • c := by
  ext i
  simp only [tri_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring

/-- The relation of Plücker for the lines through one point. -/
theorem plucker (o a i j k : E3) :
    tri o a j * tri o i k = tri o a i * tri o j k + tri o a k * tri o i j := by
  simp only [tri_eq]; ring

theorem cross_ne_zero_of_tri {a b c : E3} (h : 0 < tri a b c) : sphericalCross a b ≠ 0 := fun h0 => by
  rw [tri, h0, inner_zero_left] at h; exact lt_irrefl _ h

/-- The closed triangle, as conditions on determinants. -/
def triangleRegion (a b c : UnitSphere) : Set UnitSphere :=
  {x | 0 ≤ tri a.1 b.1 x.1 ∧ 0 ≤ tri b.1 c.1 x.1 ∧ 0 ≤ tri c.1 a.1 x.1}

theorem tri_comb (a b c x p q : E3) :
    tri a b c * tri p q x = tri b c x * tri p q a + tri c a x * tri p q b + tri a b x * tri p q c := by
  simp only [tri_eq]; ring

/-- A side that has the three corners on its left has the triangle on its left. -/
theorem tri_nonneg_of_mem {a b c x : UnitSphere} {p q : E3} (h : 0 < tri a.1 b.1 c.1)
    (hx : x ∈ triangleRegion a b c) (ha : 0 ≤ tri p q a.1) (hb : 0 ≤ tri p q b.1) (hc : 0 ≤ tri p q c.1) :
    0 ≤ tri p q x.1 := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine nonneg_of_mul_nonneg_right ?_ h
  rw [tri_comb]; positivity

variable (v : ℕ → UnitSphere)

/-- Any three vertices, in their order, turn left. -/
def IsConvex (n : ℕ) : Prop := ∀ i j k, i < j → j < k → k ≤ n → 0 < tri (v i).1 (v j).1 (v k).1

/-- **It is enough that the vertices lie on the left of the sides.** -/
theorem isConvex_of_left {n : ℕ}
    (h : ∀ i < n, ∀ j ≤ n, j ≠ i → j ≠ i + 1 → 0 < tri (v i).1 (v (i + 1)).1 (v j).1) : IsConvex v n := by
  intro i j k hij hjk hk
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [← tri_cyclic]
    have := h j (by omega) i (by omega) (by omega) (by omega)
    rw [tri_cyclic, tri_cyclic] at this
    rwa [tri_cyclic]
  | succ k hjk ih =>
    have hjk' : j < k := hjk
    have h1 := ih (by omega)
    have h2 : 0 < tri (v i).1 (v k).1 (v (k + 1)).1 := by
      have := h k (by omega) i (by omega) (by omega) (by omega)
      rwa [← tri_cyclic] at this
    have hk1 := h i (by omega) (k + 1) hk (by omega) (by omega)
    have hk0 := h i (by omega) k (by omega) (by omega) (by omega)
    rcases eq_or_ne j (i + 1) with rfl | hj
    · exact hk1
    have hj0 := h i (by omega) j (by omega) (by omega) hj
    have hp := plucker (v i).1 (v (i + 1)).1 (v j).1 (v k).1 (v (k + 1)).1
    refine (mul_pos_iff_of_pos_left hk0).mp ?_
    rw [hp]; positivity

/-- The region of the polygon with the vertices `v 0, …, v n`. -/
def polygonRegion (n : ℕ) : Set UnitSphere :=
  {x | (∀ i < n, 0 ≤ tri (v i).1 (v (i + 1)).1 x.1) ∧ 0 ≤ tri (v n).1 (v 0).1 x.1}

variable {v}

theorem polygonRegion_two : polygonRegion v 2 = triangleRegion (v 0) (v 1) (v 2) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1 0 (by norm_num), h1 1 (by norm_num), h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, h3⟩
    interval_cases i
    · exact h1
    · exact h2

theorem IsConvex.mono {n m : ℕ} (h : IsConvex v n) (hm : m ≤ n) : IsConvex v m :=
  fun i j k h1 h2 h3 => h i j k h1 h2 (h3.trans hm)

theorem IsConvex.left {n : ℕ} (h : IsConvex v n) {i j : ℕ} (hi : i < n) (hj : j ≤ n) :
    0 ≤ tri (v i).1 (v (i + 1)).1 (v j).1 := by
  rcases lt_trichotomy j i with h1 | h1 | h1
  · rw [← tri_cyclic]; exact (h j i (i + 1) h1 (by omega) (by omega)).le
  · rw [h1, tri_left]
  · rcases eq_or_ne j (i + 1) with h2 | h2
    · rw [h2, tri_right]
    · exact (h i (i + 1) j (by omega) (by omega) hj).le

theorem IsConvex.left_last {n : ℕ} (h : IsConvex v n) {j : ℕ} (hj : j ≤ n) :
    0 ≤ tri (v n).1 (v 0).1 (v j).1 := by
  rcases Nat.eq_zero_or_pos j with h1 | h1
  · rw [h1, tri_right]
  · rcases eq_or_ne j n with h2 | h2
    · rw [h2, tri_left]
    · rw [tri_cyclic]; exact (h 0 j n h1 (by omega) le_rfl).le

/-- Each point lies in a triangle of the fan from the first vertex. -/
theorem exists_fan {n : ℕ} (hn : 2 ≤ n) {x : UnitSphere} (hx : x ∈ polygonRegion v n) :
    ∃ i, 1 ≤ i ∧ i < n ∧ x ∈ triangleRegion (v 0) (v i) (v (i + 1)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [polygonRegion_two] at hx; exact ⟨1, le_rfl, by norm_num, hx⟩
  | succ n hn ih =>
    rcases le_total 0 (tri (v 0).1 (v n).1 x.1) with h | h
    · exact ⟨n, by omega, by omega, h, hx.1 n (by omega), hx.2⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih ⟨fun i hi => hx.1 i (by omega), by rw [tri_swap]; linarith⟩
      exact ⟨i, h1, by omega, h3⟩

/-- **A polygon is the one without its last vertex and a triangle.** -/
theorem polygonRegion_succ {n : ℕ} (hn : 2 ≤ n) (h : IsConvex v (n + 1)) :
    polygonRegion v (n + 1) = polygonRegion v n ∪ triangleRegion (v 0) (v n) (v (n + 1)) := by
  ext x
  constructor
  · intro hx
    rcases le_total 0 (tri (v 0).1 (v n).1 x.1) with h0 | h0
    · exact Or.inr ⟨h0, hx.1 n (by omega), hx.2⟩
    · exact Or.inl ⟨fun i hi => hx.1 i (by omega), by rw [tri_swap]; linarith⟩
  · rintro (hx | hx)
    · obtain ⟨i, h1, h2, h3⟩ := exists_fan hn hx
      have hp := h 0 i (i + 1) (by omega) (by omega) (by omega)
      refine ⟨fun j hj => ?_, ?_⟩
      · exact tri_nonneg_of_mem hp h3 (h.left hj (by omega)) (h.left hj (by omega)) (h.left hj (by omega))
      · exact tri_nonneg_of_mem hp h3 (h.left_last (by omega)) (h.left_last (by omega)) (h.left_last (by omega))
    · have hp := h 0 n (n + 1) (by omega) (by omega) le_rfl
      refine ⟨fun j hj => ?_, hx.2.2⟩
      exact tri_nonneg_of_mem hp hx (h.left hj (by omega)) (h.left hj (by omega)) (h.left hj le_rfl)

/-! ## Areas -/

theorem measurable_tri (a b : E3) : Measurable fun x : UnitSphere => tri a b x.1 :=
  (continuous_const.inner continuous_subtype_val).measurable

theorem measurableSet_triangleRegion (a b c : UnitSphere) : MeasurableSet (triangleRegion a b c) :=
  (measurableSet_le measurable_const (measurable_tri _ _)).inter
    ((measurableSet_le measurable_const (measurable_tri _ _)).inter
      (measurableSet_le measurable_const (measurable_tri _ _)))

theorem measurableSet_polygonRegion (n : ℕ) : MeasurableSet (polygonRegion v n) := by
  have : polygonRegion v n = (⋂ i ∈ Finset.range n, {x | 0 ≤ tri (v i).1 (v (i + 1)).1 x.1}) ∩
      {x | 0 ≤ tri (v n).1 (v 0).1 x.1} := by
    ext x; simp [polygonRegion]
  rw [this]
  exact ((Finset.range n).measurableSet_biInter fun i _ =>
    measurableSet_le measurable_const (measurable_tri _ _)).inter
      (measurableSet_le measurable_const (measurable_tri _ _))

theorem isPositive_of_tri {a b c : UnitSphere} (h : 0 < tri a.1 b.1 c.1) : IsPositiveSphericalTriangle a b c := by
  refine ⟨?_, cross_ne_zero_of_tri h, cross_ne_zero_of_tri (by rwa [← tri_cyclic]),
    cross_ne_zero_of_tri (c := b.1) (by rwa [tri_cyclic])⟩
  rw [real_inner_comm]
  change 0 < tri b.1 c.1 a.1
  rwa [← tri_cyclic]

theorem nonneg_inwardEdgeNormal_iff (a b x : UnitSphere) (h : sphericalCross a.1 b.1 ≠ 0) :
    0 ≤ (inner ℝ (inwardEdgeNormal a b h).1 x.1 : ℝ) ↔ 0 ≤ tri a.1 b.1 x.1 := by
  have hp : 0 < ‖sphericalCross a.1 b.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h)
  rw [show (inwardEdgeNormal a b h).1 = ‖sphericalCross a.1 b.1‖⁻¹ • sphericalCross a.1 b.1 from rfl,
    real_inner_smul_left, mul_nonneg_iff_of_pos_left hp, tri]

theorem triangleRegion_eq {a b c : UnitSphere} (h : 0 < tri a.1 b.1 c.1) :
    triangleRegion a b c = vertexSphericalTriangle a b c (isPositive_of_tri h) := by
  ext x
  change _ ↔ (0 ≤ (inner ℝ (inwardEdgeNormal a b _).1 x.1 : ℝ) ∧ 0 ≤ (inner ℝ (inwardEdgeNormal b c _).1 x.1 : ℝ)) ∧
    0 ≤ (inner ℝ (inwardEdgeNormal c a _).1 x.1 : ℝ)
  simp only [nonneg_inwardEdgeNormal_iff, and_assoc]
  rfl

/-- **Angles add** at a vertex, if the middle direction lies between the others. -/
theorem sphericalInteriorAngle_add {o p m q : UnitSphere} (h : 0 < tri o.1 p.1 q.1) (h1 : 0 < tri o.1 p.1 m.1)
    (h2 : 0 < tri o.1 m.1 q.1) :
    sphericalInteriorAngle o p q = sphericalInteriorAngle o p m + sphericalInteriorAngle o m q := by
  have hoo : (inner ℝ o.1 o.1 : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, o.2]; norm_num
  have ht : tri o.1 p.1 q.1 • sphericalTangent o m =
      tri o.1 m.1 q.1 • sphericalTangent o p + tri o.1 p.1 m.1 • sphericalTangent o q := by
    have hc := cramer o.1 p.1 q.1 m.1
    have hi := congrArg (fun y => (inner ℝ o.1 y : ℝ)) hc
    simp only [inner_add_right, inner_smul_right, hoo] at hi
    have e : tri q.1 o.1 m.1 = tri o.1 m.1 q.1 := tri_cyclic _ _ _
    rw [e] at hc hi
    simp only [sphericalTangent, smul_sub, smul_smul, hc, hi]
    module
  have hm : sphericalTangent o m ≠ 0 := fun h0 => by
    have : m.1 = (inner ℝ o.1 m.1 : ℝ) • o.1 := sub_eq_zero.mp h0
    rw [this, tri_eq] at h1
    simp only [PiLp.smul_apply, smul_eq_mul] at h1
    ring_nf at h1
    exact lt_irrefl _ h1
  refine InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hm (Submodule.mem_span_pair.mpr
    ⟨⟨tri o.1 m.1 q.1 / tri o.1 p.1 q.1, by positivity⟩, ⟨tri o.1 p.1 m.1 / tri o.1 p.1 q.1, by positivity⟩, ?_⟩)
  change (tri o.1 m.1 q.1 / tri o.1 p.1 q.1) • sphericalTangent o p +
    (tri o.1 p.1 m.1 / tri o.1 p.1 q.1) • sphericalTangent o q = sphericalTangent o m
  rw [← inv_smul_smul₀ h.ne' (sphericalTangent o m), ht, smul_add, smul_smul, smul_smul, inv_mul_eq_div,
    inv_mul_eq_div]

theorem sphericalInteriorAngle_comm (a b c : UnitSphere) :
    sphericalInteriorAngle a b c = sphericalInteriorAngle a c b := InnerProductGeometry.angle_comm _ _

variable (v)

/-- The sum of the interior angles of the polygon with the vertices `v 0, …, v n`. -/
noncomputable def angleSum (n : ℕ) : ℝ :=
  sphericalInteriorAngle (v 0) (v n) (v 1) +
    ∑ i ∈ Finset.Ico 1 n, sphericalInteriorAngle (v i) (v (i - 1)) (v (i + 1)) +
    sphericalInteriorAngle (v n) (v (n - 1)) (v 0)

variable {v}

/-- **The area of a convex polygon on the unit sphere** with `n + 1` vertices. -/
theorem area_polygonRegion {n : ℕ} (hn : 2 ≤ n) (h : IsConvex v n) :
    surfaceAreaMeasure.real (polygonRegion v n) = angleSum v n - (n - 1) * π := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp := h 0 1 2 (by norm_num) (by norm_num) le_rfl
    rw [polygonRegion_two, triangleRegion_eq hp, Measure.real,
      surfaceAreaMeasure_vertexSphericalTriangle_girard, angleSum]
    simp only [vertexInteriorAngleA, vertexInteriorAngleB, vertexInteriorAngleC, Nat.Ico_succ_singleton,
      Finset.sum_singleton]
    rw [sphericalInteriorAngle_comm (v 0) (v 2) (v 1), sphericalInteriorAngle_comm (v 1) (v (1 - 1)),
      sphericalInteriorAngle_comm (v 2) (v (2 - 1))]
    norm_num
  | succ n hn ih =>
    have hp := h 0 n (n + 1) (by omega) (by omega) le_rfl
    have hnull : surfaceAreaMeasure (polygonRegion v n ∩ triangleRegion (v 0) (v n) (v (n + 1))) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (surfaceAreaMeasure_greatCircle_zero (cross_ne_zero_of_tri hp))
      have h1 := hx.1.2
      rw [tri_swap] at h1
      have h2 : tri (v 0).1 (v n).1 x.1 ≤ 0 := by linarith
      exact le_antisymm h2 hx.2.1
    have hf : ∀ s, surfaceAreaMeasure s ≠ ⊤ := fun s => (surfaceAreaMeasure_apply_lt_top s).ne
    have ha := measureReal_union_add_inter (μ := surfaceAreaMeasure) (s := polygonRegion v n)
      (measurableSet_triangleRegion (v 0) (v n) (v (n + 1))) (hf _) (hf _)
    rw [measureReal_def _ (polygonRegion v n ∩ _), hnull, ENNReal.toReal_zero, add_zero] at ha
    have hT : surfaceAreaMeasure.real (triangleRegion (v 0) (v n) (v (n + 1))) =
        sphericalInteriorAngle (v 0) (v n) (v (n + 1)) + sphericalInteriorAngle (v n) (v (n + 1)) (v 0) +
          sphericalInteriorAngle (v (n + 1)) (v 0) (v n) - π := by
      rw [triangleRegion_eq hp, Measure.real, surfaceAreaMeasure_vertexSphericalTriangle_girard]; rfl
    have a0 := sphericalInteriorAngle_add (o := v 0) (p := v 1) (m := v n) (q := v (n + 1))
      (h 0 1 (n + 1) (by omega) (by omega) le_rfl) (h 0 1 n (by omega) (by omega) (by omega)) hp
    have an := sphericalInteriorAngle_add (o := v n) (p := v (n + 1)) (m := v 0) (q := v (n - 1))
      (by rw [← tri_cyclic]; exact h (n - 1) n (n + 1) (by omega) (by omega) le_rfl)
      (by rw [← tri_cyclic]; exact hp)
      (by rw [tri_cyclic]; exact h 0 (n - 1) n (by omega) (by omega) (by omega))
    rw [polygonRegion_succ hn h, ha, ih (h.mono (by omega)), hT]
    simp only [angleSum, Finset.sum_Ico_succ_top (show 1 ≤ n by omega), Nat.add_sub_cancel]
    rw [sphericalInteriorAngle_comm (v 0) (v (n + 1)) (v 1), a0, sphericalInteriorAngle_comm (v 0) (v n) (v 1),
      sphericalInteriorAngle_comm (v n) (v (n - 1)) (v (n + 1)), an,
      sphericalInteriorAngle_comm (v n) (v 0) (v (n - 1)), sphericalInteriorAngle_comm (v (n + 1)) (v n) (v 0)]
    push_cast
    ring

/-- The other side of the ring. -/
theorem area_compl_polygonRegion (n : ℕ) :
    surfaceAreaMeasure.real (polygonRegion v n)ᶜ = 4 * π - surfaceAreaMeasure.real (polygonRegion v n) := by
  have := surfaceAreaMeasure_isFinite
  rw [measureReal_compl (measurableSet_polygonRegion n), surfaceAreaMeasure_univ]

/-! ## The side of the sum of the vertices -/

variable (v)

/-- The sum of the vertices. -/
noncomputable def vertexSum (n : ℕ) : E3 := ∑ j ∈ Finset.range (n + 1), (v j).1

/-- For each side, the hemisphere that contains the sum of the vertices. -/
def centroidRegion (n : ℕ) : Set UnitSphere :=
  {x | (∀ i < n, 0 ≤ tri (v i).1 (v (i + 1)).1 (vertexSum v n) * tri (v i).1 (v (i + 1)).1 x.1) ∧
    0 ≤ tri (v n).1 (v 0).1 (vertexSum v n) * tri (v n).1 (v 0).1 x.1}

variable {v}

theorem tri_vertexSum (p q : E3) (n : ℕ) :
    tri p q (vertexSum v n) = ∑ j ∈ Finset.range (n + 1), tri p q (v j).1 := by
  simp only [tri, vertexSum, inner_sum]

/-- The sum of the vertices lies strictly on the left of each side. -/
theorem tri_vertexSum_pos {n : ℕ} (hn : 2 ≤ n) (h : IsConvex v n) {i : ℕ} (hi : i < n) :
    0 < tri (v i).1 (v (i + 1)).1 (vertexSum v n) := by
  rw [tri_vertexSum]
  refine Finset.sum_pos' (fun j hj => h.left hi (by simpa [Nat.lt_succ_iff] using hj)) ?_
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact ⟨2, by simp; omega, h 0 1 2 (by norm_num) (by norm_num) hn⟩
  · refine ⟨0, by simp, ?_⟩
    rw [← tri_cyclic]; exact h 0 i (i + 1) h0 (by omega) hi

theorem tri_vertexSum_last_pos {n : ℕ} (hn : 2 ≤ n) (h : IsConvex v n) :
    0 < tri (v n).1 (v 0).1 (vertexSum v n) := by
  rw [tri_vertexSum]
  refine Finset.sum_pos' (fun j hj => h.left_last (by simpa [Nat.lt_succ_iff] using hj))
    ⟨1, by simp; omega, ?_⟩
  rw [tri_cyclic]; exact h 0 1 n (by norm_num) (by omega) le_rfl

/-- **Taking the side of the sum of the vertices gives the polygon.** -/
theorem centroidRegion_eq {n : ℕ} (hn : 2 ≤ n) (h : IsConvex v n) : centroidRegion v n = polygonRegion v n := by
  ext x
  refine and_congr (forall₂_congr fun i hi => ?_) ?_
  · exact mul_nonneg_iff_of_pos_left (tri_vertexSum_pos hn h hi)
  · exact mul_nonneg_iff_of_pos_left (tri_vertexSum_last_pos hn h)

/-- **The direction of the ring does not matter for it.** -/
theorem centroidRegion_reverse (n : ℕ) : centroidRegion (fun i => v (n - i)) n = centroidRegion v n := by
  have hs : vertexSum (fun i => v (n - i)) n = vertexSum v n := by
    have := Finset.sum_range_reflect (fun j => (v j).1) (n + 1)
    simpa [vertexSum] using this
  have e : ∀ p q s x : E3, tri p q s * tri p q x = tri q p s * tri q p x := fun p q s x => by
    rw [tri_swap q p s, tri_swap q p x]; ring
  ext x
  simp only [centroidRegion, hs, mem_ofPred_eq, Nat.sub_self, Nat.sub_zero]
  refine and_congr ⟨fun h i hi => ?_, fun h i hi => ?_⟩ (by rw [e])
  · have := h (n - 1 - i) (by omega)
    rw [show n - (n - 1 - i) = i + 1 by omega, show n - (n - 1 - i + 1) = i by omega] at this
    rwa [e]
  · have := h (n - (i + 1)) (by omega)
    rw [show n - (i + 1) + 1 = n - i by omega] at this
    rwa [e]

end Geodesy.Spherical
