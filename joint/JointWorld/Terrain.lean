import LeanComputationalGeometry
import LeanSpatialStatistics

/-!
# Joint B: statistically generated terrain (LeanComputationalGeometry × LeanSpatialStatistics)

A triangle `a b c` of the plane with heights `z` at its vertices defines the
affine interpolant `f(p) = Σ λᵥ(p) zᵥ`, with barycentric weights written with
LeanComputationalGeometry's `orient` (`baryA`, `baryB`, `baryC`).

* The weights sum to one (`bary_sum`), reproduce the vertices
  (`bary_vertex_*`) and every affine function (`interp_affine`), and are
  nonnegative inside a counterclockwise triangle, so the height lies between
  the vertex heights (`interp_mem_Icc`).
* **Continuity across a shared edge**: on the edge `b c` the weights are those
  of the segment, whatever the third vertex (`bary_on_edge`); two triangles
  `a b c` and `d b c` therefore give the same height along their common edge
  (`interp_edge_agree`). A piecewise affine surface built on a triangulation
  with matching edges is continuous across edges.
* **Random heights**: if the vertex heights are a second-order random field
  `Z` with covariance `C`, the interpolated height is a random variable with
  variance `Σᵤᵥ λᵤ λᵥ C(u, v)` (`variance_interp`); the interpolated field's
  covariance is again PSD, being a pullback of `C` along the weights.
-/

namespace JointWorld

open ComputationalGeometry SpatialStatistics MeasureTheory ProbabilityTheory

variable (a b c : Point2D)

/-- Barycentric weight of `a`. -/
noncomputable def baryA (p : Point2D) : ℝ := orient p b c / orient a b c
/-- Barycentric weight of `b`. -/
noncomputable def baryB (p : Point2D) : ℝ := orient a p c / orient a b c
/-- Barycentric weight of `c`. -/
noncomputable def baryC (p : Point2D) : ℝ := orient a b p / orient a b c

/-- The affine interpolant of heights `za, zb, zc`. -/
noncomputable def interp (za zb zc : ℝ) (p : Point2D) : ℝ :=
  baryA a b c p * za + baryB a b c p * zb + baryC a b c p * zc

variable {a b c}

theorem bary_sum (h : orient a b c ≠ 0) (p : Point2D) :
    baryA a b c p + baryB a b c p + baryC a b c p = 1 := by
  simp only [baryA, baryB, baryC]
  field_simp
  simp only [orient_def]; ring

theorem bary_vertex_a (h : orient a b c ≠ 0) :
    baryA a b c a = 1 ∧ baryB a b c a = 0 ∧ baryC a b c a = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [baryA, baryB, baryC]
  · rw [div_self h]
  · rw [show orient a a c = 0 by simp, zero_div]
  · rw [show orient a b a = 0 by simp, zero_div]

/-- **Affine functions are reproduced exactly.** -/
theorem interp_affine (h : orient a b c ≠ 0) (α β γ : ℝ) (p : Point2D) :
    interp a b c (α * a.x + β * a.y + γ) (α * b.x + β * b.y + γ) (α * c.x + β * c.y + γ) p =
      α * p.x + β * p.y + γ := by
  simp only [interp, baryA, baryB, baryC]
  field_simp
  simp only [orient_def]; ring

/-- **Heights stay between the vertex heights** inside a counterclockwise
triangle. -/
theorem interp_mem_Icc (h : 0 < orient a b c) {p : Point2D} (hp1 : 0 ≤ orient p b c)
    (hp2 : 0 ≤ orient a p c) (hp3 : 0 ≤ orient a b p) {za zb zc lo hi : ℝ}
    (hz : lo ≤ za ∧ za ≤ hi ∧ lo ≤ zb ∧ zb ≤ hi ∧ lo ≤ zc ∧ zc ≤ hi) :
    lo ≤ interp a b c za zb zc p ∧ interp a b c za zb zc p ≤ hi := by
  have hs := bary_sum h.ne' p
  have h1 : 0 ≤ baryA a b c p := div_nonneg hp1 h.le
  have h2 : 0 ≤ baryB a b c p := div_nonneg hp2 h.le
  have h3 : 0 ≤ baryC a b c p := div_nonneg hp3 h.le
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
  have hlo : baryA a b c p * lo + baryB a b c p * lo + baryC a b c p * lo = lo := by
    rw [← add_mul, ← add_mul, hs, one_mul]
  have hhi : baryA a b c p * hi + baryB a b c p * hi + baryC a b c p * hi = hi := by
    rw [← add_mul, ← add_mul, hs, one_mul]
  simp only [interp]
  constructor <;> linarith [mul_le_mul_of_nonneg_left z1 h1, mul_le_mul_of_nonneg_left z2 h1,
    mul_le_mul_of_nonneg_left z3 h2, mul_le_mul_of_nonneg_left z4 h2,
    mul_le_mul_of_nonneg_left z5 h3, mul_le_mul_of_nonneg_left z6 h3]

/-- **On the edge `b c` the weights are those of the segment**, independent of
the third vertex. -/
theorem bary_on_edge (h : orient a b c ≠ 0) (s : ℝ) :
    baryA a b c ((1 - s) • b + s • c) = 0 ∧ baryB a b c ((1 - s) • b + s • c) = 1 - s ∧
      baryC a b c ((1 - s) • b + s • c) = s := by
  simp only [baryA, baryB, baryC]
  refine ⟨?_, ?_, ?_⟩
  · rw [orient_lineMap₁]; simp [orient_def]
  · rw [show orient a ((1 - s) • b + s • c) c = (1 - s) * orient a b c by
      simp only [orient_def, Point2D.x_add, Point2D.y_add, Point2D.x_smul, Point2D.y_smul]; ring]
    field_simp
  · rw [orient_lineMap, show orient a b b = 0 by simp, mul_zero, zero_add]
    field_simp

/-- **Continuity across a shared edge**: triangles `a b c` and `d b c` give
the same height on the common edge. -/
theorem interp_edge_agree {d : Point2D} (h : orient a b c ≠ 0) (h' : orient d b c ≠ 0)
    (za zd zb zc s : ℝ) :
    interp a b c za zb zc ((1 - s) • b + s • c) = interp d b c zd zb zc ((1 - s) • b + s • c) := by
  obtain ⟨a1, a2, a3⟩ := bary_on_edge (a := a) h s
  obtain ⟨d1, d2, d3⟩ := bary_on_edge (a := d) h' s
  simp only [interp, a1, a2, a3, d1, d2, d3]; ring

/-- **The variance of an interpolated random height** is the covariance
quadratic form in the barycentric weights. -/
theorem variance_interp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : RandomField Point2D Ω} (hZ : SecondOrder Z μ) (p : Point2D) :
    Var[fun ω => interp a b c (Z a ω) (Z b ω) (Z c ω) p; μ] =
      ∑ i, ∑ j, (![baryA a b c p, baryB a b c p, baryC a b c p] : Fin 3 → ℝ) i *
        (![baryA a b c p, baryB a b c p, baryC a b c p] : Fin 3 → ℝ) j *
          covFn Z μ ((![a, b, c] : Fin 3 → Point2D) i) ((![a, b, c] : Fin 3 → Point2D) j) := by
  rw [← variance_linComb hZ]
  congr 1
  funext ω
  simp [interp, Fin.sum_univ_three]

end JointWorld
