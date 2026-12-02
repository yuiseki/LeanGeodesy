import LeanGeodesy.Spherical.CapAreaAll
import LeanGeodesy.Spherical.GeneralPositionReduction
import LeanGeodesy.Spherical.InscribedTriangleGeometry
import Mathlib.Analysis.Convex.Caratheodory

/-!
# 3D convex hull facets, circumradius bounds, and spherical area partition (P4, P5, P6.1)

For a finite spherical configuration `q : Fin n → UnitSphere` in general position
that acutely covers `S²` (`0 ≤ r < π / 2`), this module:

1. Enumerates the oriented triangular facets of `conv(q)` as canonical triples
   `(i, j, k)` with `i < j`, `i < k`, `j ≠ k`, positive orientation
   `⟨q i, q j × q k⟩ > 0`, and strict support condition
   `⟨(q j - q i) × (q k - q i), q m - q i⟩ < 0` for all `m ∉ {i, j, k}`.
2. Proves the circumradius height bound `cos r ≤ h < 1` for every facet (P5).
3. Proves the Cramer-rule equivalence between `openVertexSphericalTriangle` and
   strictly positive linear combinations of the three vertices.
4. Proves that the open spherical triangles of distinct facets are pairwise
   disjoint, and cover `S²` up to the null union of the `n(n-1)` edge great
   circles (P4).
5. Concludes that the sum of the actual `surfaceAreaMeasure` values of all
   facets equals `4π` (P6.1).
-/

namespace Geodesy.Spherical

open Real Matrix
open scoped RealInnerProductSpace

/-! ## Section 1: Cramer's rule and open spherical triangles -/

/-- Vector Cramer's rule in `ℝ³`:
`⟨a, b × c⟩ • x = ⟨x, b × c⟩ • a + ⟨x, c × a⟩ • b + ⟨x, a × b⟩ • c`. -/
theorem cramer_triple_E3 (a b c x : E3) :
    inner ℝ a (sphericalCross b c) • x =
      inner ℝ x (sphericalCross b c) • a +
      inner ℝ x (sphericalCross c a) • b +
      inner ℝ x (sphericalCross a b) • c := by
  ext m; fin_cases m <;>
    simp [inner_E3, sphericalCross, cross_apply] <;> ring

/-- Membership in `openVertexSphericalTriangle a b c hpos` is equivalent to having strictly
positive inner products with the three oriented edge cross products. -/
theorem mem_openVertexSphericalTriangle_iff (a b c : UnitSphere)
    (hpos : IsPositiveSphericalTriangle a b c) (x : UnitSphere) :
    x ∈ openVertexSphericalTriangle a b c hpos ↔
      0 < inner ℝ x.1 (sphericalCross a.1 b.1) ∧
      0 < inner ℝ x.1 (sphericalCross b.1 c.1) ∧
      0 < inner ℝ x.1 (sphericalCross c.1 a.1) := by
  have hmem_open : ∀ (u v : UnitSphere) (huv : sphericalCross u.1 v.1 ≠ 0),
      0 < inner ℝ (inwardEdgeNormal u v huv).1 x.1 ↔
        0 < inner ℝ x.1 (sphericalCross u.1 v.1) := by
    intro u v huv
    have hnorm : 0 < ‖sphericalCross u.1 v.1‖ := norm_pos_iff.mpr huv
    have hinner : inner ℝ (inwardEdgeNormal u v huv).1 x.1 =
        inner ℝ x.1 (sphericalCross u.1 v.1) / ‖sphericalCross u.1 v.1‖ := by
      rw [real_inner_comm]
      simp [inwardEdgeNormal, normalizeUnitSphere, real_inner_smul_right, div_eq_mul_inv]
      ring
    rw [hinner]
    exact div_pos_iff_of_pos_right hnorm
  simp only [openVertexSphericalTriangle, openHemisphereTripleIntersection, openHemisphere,
    Set.mem_inter_iff, Set.mem_ofPred_eq, hmem_open, and_assoc]

/-- Any point `x` in `openVertexSphericalTriangle a b c hpos` is a strictly positive linear
combination of `a, b, c`. -/
theorem exists_pos_comb_of_mem_openVertexSphericalTriangle (a b c : UnitSphere)
    (hpos : IsPositiveSphericalTriangle a b c) {x : UnitSphere}
    (hx : x ∈ openVertexSphericalTriangle a b c hpos) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      x.1 = c₁ • a.1 + c₂ • b.1 + c₃ • c.1 := by
  have ⟨hab, hbc, hca⟩ := (mem_openVertexSphericalTriangle_iff a b c hpos x).mp hx
  set Δ := inner ℝ a.1 (sphericalCross b.1 c.1)
  have hΔ : 0 < Δ := hpos.1
  refine ⟨inner ℝ x.1 (sphericalCross b.1 c.1) / Δ,
          inner ℝ x.1 (sphericalCross c.1 a.1) / Δ,
          inner ℝ x.1 (sphericalCross a.1 b.1) / Δ,
          div_pos hbc hΔ, div_pos hca hΔ, div_pos hab hΔ, ?_⟩
  have hcr := cramer_triple_E3 a.1 b.1 c.1 x.1
  have hscale : Δ⁻¹ • (Δ • x.1) = x.1 := by rw [smul_smul, inv_mul_cancel₀ hΔ.ne', one_smul]
  conv_lhs => rw [← hscale, hcr]
  simp only [smul_add, smul_smul, div_eq_inv_mul]

/-- Conversely, if `t • x` (`t > 0`) is a strictly positive linear combination of `a, b, c`,
then `x ∈ openVertexSphericalTriangle a b c hpos`. -/
theorem mem_openVertexSphericalTriangle_of_pos_comb (a b c : UnitSphere)
    (hpos : IsPositiveSphericalTriangle a b c) {x : UnitSphere} {t c₁ c₂ c₃ : ℝ}
    (ht : 0 < t) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (heq : t • x.1 = c₁ • a.1 + c₂ • b.1 + c₃ • c.1) :
    x ∈ openVertexSphericalTriangle a b c hpos := by
  rw [mem_openVertexSphericalTriangle_iff]
  have hΔ : 0 < inner ℝ a.1 (sphericalCross b.1 c.1) := hpos.1
  have hcyc1 : inner ℝ b.1 (sphericalCross c.1 a.1) = inner ℝ a.1 (sphericalCross b.1 c.1) := by
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact (triple_product_permutation (WithLp.ofLp a.1) (WithLp.ofLp b.1) (WithLp.ofLp c.1)).symm
  have hcyc2 : inner ℝ c.1 (sphericalCross a.1 b.1) = inner ℝ a.1 (sphericalCross b.1 c.1) := by
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have h1 := triple_product_permutation (WithLp.ofLp a.1) (WithLp.ofLp b.1) (WithLp.ofLp c.1)
    have h2 := triple_product_permutation (WithLp.ofLp b.1) (WithLp.ofLp c.1) (WithLp.ofLp a.1)
    linarith
  have h0l : ∀ u v : E3, inner ℝ u (sphericalCross u v) = 0 := fun u v => by
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, dot_self_cross]
  have h0r : ∀ u v : E3, inner ℝ v (sphericalCross u v) = 0 := fun u v => by
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, dot_cross_self]
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun z => inner ℝ z (sphericalCross a.1 b.1)) heq
    simp only [real_inner_smul_left, inner_add_left, h0l, h0r, hcyc2, mul_zero, add_zero, zero_add] at h
    have hpos_rhs : 0 < c₃ * inner ℝ a.1 (sphericalCross b.1 c.1) := mul_pos hc₃ hΔ
    nlinarith
  · have h := congrArg (fun z => inner ℝ z (sphericalCross b.1 c.1)) heq
    simp only [real_inner_smul_left, inner_add_left, h0l, h0r, mul_zero, add_zero] at h
    have hpos_rhs : 0 < c₁ * inner ℝ a.1 (sphericalCross b.1 c.1) := mul_pos hc₁ hΔ
    nlinarith
  · have h := congrArg (fun z => inner ℝ z (sphericalCross c.1 a.1)) heq
    simp only [real_inner_smul_left, inner_add_left, h0l, h0r, hcyc1, mul_zero, add_zero, zero_add] at h
    have hpos_rhs : 0 < c₂ * inner ℝ a.1 (sphericalCross b.1 c.1) := mul_pos hc₂ hΔ
    nlinarith

/-! ## Section 2: Canonical facets of a general-position hull and circumradius bound (P5) -/

/-- Outward unnormalized normal `(q j - q i) × (q k - q i)` of an oriented triple `(i, j, k)`. -/
noncomputable def facetRawNormal {n : ℕ} (q : Fin n → UnitSphere)
    (f : Fin n × Fin n × Fin n) : E3 :=
  sphericalCross ((q f.2.1).1 - (q f.1).1) ((q f.2.2).1 - (q f.1).1)

/-- Canonical facet predicate for a general-position configuration:
`f = (i, j, k)` with `i < j`, `i < k`, `j ≠ k`, positive orientation `⟨q i, q j × q k⟩ > 0`,
and all other points strictly behind the plane through `q i, q j, q k`. -/
def IsFacet {n : ℕ} (q : Fin n → UnitSphere) (f : Fin n × Fin n × Fin n) : Prop :=
  f.1 < f.2.1 ∧ f.1 < f.2.2 ∧ f.2.1 ≠ f.2.2 ∧
  0 < inner ℝ (q f.1).1 (sphericalCross (q f.2.1).1 (q f.2.2).1) ∧
  ∀ m : Fin n, m ≠ f.1 → m ≠ f.2.1 → m ≠ f.2.2 →
    inner ℝ (facetRawNormal q f) ((q m).1 - (q f.1).1) < 0

/-- The finite set of all canonical facets of `q`. -/
noncomputable def facets {n : ℕ} (q : Fin n → UnitSphere) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (IsFacet q)

theorem mem_facets_iff {n : ℕ} (q : Fin n → UnitSphere) (f : Fin n × Fin n × Fin n) :
    f ∈ facets q ↔ IsFacet q f := by
  classical
  simp [facets]

/-- Every canonical facet defines a positively oriented spherical triangle. -/
theorem facet_isPositive {n : ℕ} {q : Fin n → UnitSphere} (hgp : InGeneralPosition q)
    {f : Fin n × Fin n × Fin n} (hf : IsFacet q f) :
    IsPositiveSphericalTriangle (q f.1) (q f.2.1) (q f.2.2) :=
  ⟨hf.2.2.2.1, hgp.cross_ne_zero hf.1.ne, hgp.cross_ne_zero hf.2.2.1,
    hgp.cross_ne_zero hf.2.1.ne'⟩

/-- The raw normal of a canonical facet is nonzero and satisfies
`⟨rawNormal, q i⟩ = ⟨rawNormal, q j⟩ = ⟨rawNormal, q k⟩ = ⟨q i, q j × q k⟩ > 0`. -/
theorem facetRawNormal_props {n : ℕ} {q : Fin n → UnitSphere}
    {f : Fin n × Fin n × Fin n} (hf : IsFacet q f) :
    facetRawNormal q f ≠ 0 ∧
    inner ℝ (facetRawNormal q f) (q f.1).1 =
      inner ℝ (q f.1).1 (sphericalCross (q f.2.1).1 (q f.2.2).1) ∧
    inner ℝ (facetRawNormal q f) (q f.2.1).1 =
      inner ℝ (facetRawNormal q f) (q f.1).1 ∧
    inner ℝ (facetRawNormal q f) (q f.2.2).1 =
      inner ℝ (facetRawNormal q f) (q f.1).1 := by
  have h1 : inner ℝ (facetRawNormal q f) (q f.1).1 =
      inner ℝ (q f.1).1 (sphericalCross (q f.2.1).1 (q f.2.2).1) := by
    simp [facetRawNormal, inner_E3, sphericalCross, cross_apply]; ring
  have h2 : inner ℝ (facetRawNormal q f) ((q f.2.1).1 - (q f.1).1) = 0 := by
    simp [facetRawNormal, inner_E3, sphericalCross, cross_apply]; ring
  have h3 : inner ℝ (facetRawNormal q f) ((q f.2.2).1 - (q f.1).1) = 0 := by
    simp [facetRawNormal, inner_E3, sphericalCross, cross_apply]; ring
  have hne : facetRawNormal q f ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at h1
    linarith [hf.2.2.2.1]
  rw [inner_sub_right] at h2 h3
  exact ⟨hne, h1, by linarith, by linarith⟩

/-- Unit outward normal of a canonical facet. -/
noncomputable def facetUnitNormal {n : ℕ} {q : Fin n → UnitSphere}
    {f : Fin n × Fin n × Fin n} (hf : IsFacet q f) : UnitSphere :=
  normalizeUnitSphere (facetRawNormal q f) (facetRawNormal_props hf).1

/-- Height `h = ⟨u, q i⟩` of a canonical facet's supporting plane from the origin. -/
noncomputable def facetHeight {n : ℕ} {q : Fin n → UnitSphere}
    {f : Fin n × Fin n × Fin n} (hf : IsFacet q f) : ℝ :=
  inner ℝ (facetUnitNormal hf).1 (q f.1).1

/-- P5: Every facet's three vertices lie on the circle `⟨u, x⟩ = h`, every vertex of `q`
satisfies `⟨u, q m⟩ ≤ h` (strictly for `m ∉ f`), and for any acute covering of radius `r`,
`cos r ≤ h < 1`. -/
theorem facet_support_and_height {n : ℕ} {q : Fin n → UnitSphere} (hgp : InGeneralPosition q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) (hcov : IsCovering q r)
    {f : Fin n × Fin n × Fin n} (hf : IsFacet q f) :
    inner ℝ (facetUnitNormal hf).1 (q f.1).1 = facetHeight hf ∧
    inner ℝ (facetUnitNormal hf).1 (q f.2.1).1 = facetHeight hf ∧
    inner ℝ (facetUnitNormal hf).1 (q f.2.2).1 = facetHeight hf ∧
    (∀ m : Fin n, inner ℝ (facetUnitNormal hf).1 (q m).1 ≤ facetHeight hf) ∧
    (∀ m : Fin n, m ≠ f.1 → m ≠ f.2.1 → m ≠ f.2.2 →
      inner ℝ (facetUnitNormal hf).1 (q m).1 < facetHeight hf) ∧
    Real.cos r ≤ facetHeight hf ∧ facetHeight hf < 1 := by
  have hp := facetRawNormal_props hf
  have hnorm : 0 < ‖facetRawNormal q f‖ := norm_pos_iff.mpr hp.1
  have hu_inner : ∀ z : E3, inner ℝ (facetUnitNormal hf).1 z =
      ‖facetRawNormal q f‖⁻¹ * inner ℝ (facetRawNormal q f) z := by
    intro z
    simp [facetUnitNormal, normalizeUnitSphere, real_inner_smul_left]
  have h2 : inner ℝ (facetUnitNormal hf).1 (q f.2.1).1 = facetHeight hf := by
    dsimp [facetHeight]; rw [hu_inner, hu_inner, hp.2.2.1]
  have h3 : inner ℝ (facetUnitNormal hf).1 (q f.2.2).1 = facetHeight hf := by
    dsimp [facetHeight]; rw [hu_inner, hu_inner, hp.2.2.2]
  have hstrict : ∀ m : Fin n, m ≠ f.1 → m ≠ f.2.1 → m ≠ f.2.2 →
      inner ℝ (facetUnitNormal hf).1 (q m).1 < facetHeight hf := by
    intro m hm1 hm2 hm3
    dsimp [facetHeight]
    rw [hu_inner, hu_inner]
    have hlt := hf.2.2.2.2 m hm1 hm2 hm3
    rw [inner_sub_right] at hlt
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hnorm)
  have hle : ∀ m : Fin n, inner ℝ (facetUnitNormal hf).1 (q m).1 ≤ facetHeight hf := by
    intro m
    by_cases h1 : m = f.1
    · rw [h1]; exact le_rfl
    · by_cases h2' : m = f.2.1
      · rw [h2']; exact h2.le
      · by_cases h3' : m = f.2.2
        · rw [h3']; exact h3.le
        · exact (hstrict m h1 h2' h3').le
  have hcos : Real.cos r ≤ facetHeight hf :=
    cos_le_of_supportPlane hr0 (by linarith [Real.pi_pos]) hcov (facetUnitNormal hf)
      (fun m => by rw [real_inner_comm]; exact hle m)
  have hlt1 : facetHeight hf < 1 := by
    have hle1 : facetHeight hf ≤ 1 := by
      calc facetHeight hf = inner ℝ (facetUnitNormal hf).1 (q f.1).1 := rfl
        _ ≤ ‖(facetUnitNormal hf).1‖ * ‖(q f.1).1‖ := real_inner_le_norm _ _
        _ = 1 := by rw [(facetUnitNormal hf).2, (q f.1).2, mul_one]
    by_contra hge
    push Not at hge
    have heq1 : facetHeight hf = 1 := le_antisymm hle1 hge
    -- If ⟨u, q i⟩ = ⟨u, q j⟩ = 1, then q i = u = q j, contradicting i < j
    have hqi : (q f.1).1 = (facetUnitNormal hf).1 := by
      have hsq : ‖(q f.1).1 - (facetUnitNormal hf).1‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, (q f.1).2, (facetUnitNormal hf).2, real_inner_comm]
        change 1 ^ 2 - 2 * facetHeight hf + 1 ^ 2 = 0
        rw [heq1]; norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg ((q f.1).1 - (facetUnitNormal hf).1)]))
    have hqj : (q f.2.1).1 = (facetUnitNormal hf).1 := by
      have hsq : ‖(q f.2.1).1 - (facetUnitNormal hf).1‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, (q f.2.1).2, (facetUnitNormal hf).2, real_inner_comm, h2, heq1]
        norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg ((q f.2.1).1 - (facetUnitNormal hf).1)]))
    have heq_ij : f.1 = f.2.1 := hgp.injective (Subtype.ext (hqi.trans hqj.symm))
    exact hf.1.ne heq_ij
  exact ⟨rfl, h2, h3, hle, hstrict, hcos, hlt1⟩

/-! ## Section 3: Pairwise disjointness and almost-everywhere covering (P4) -/

/-- Auxiliary: if `z ∈ conv(q)` lies on a facet's supporting plane `⟨u, z⟩ = h`, then
any positive convex combination `z = ∑ w_i q_i` must be supported on `{f.1, f.2.1, f.2.2}`. -/
private theorem facet_unique_of_common_open_point {n : ℕ} {q : Fin n → UnitSphere}
    (hgp : InGeneralPosition q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    (hcov : IsCovering q r)
    {f₁ f₂ : Fin n × Fin n × Fin n} (hf₁ : IsFacet q f₁) (hf₂ : IsFacet q f₂)
    {x : UnitSphere}
    (hx₁ : x ∈ openVertexSphericalTriangle (q f₁.1) (q f₁.2.1) (q f₁.2.2) (facet_isPositive hgp hf₁))
    (hx₂ : x ∈ openVertexSphericalTriangle (q f₂.1) (q f₂.2.1) (q f₂.2.2) (facet_isPositive hgp hf₂)) :
    f₁ = f₂ := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hx1_eq⟩ :=
    exists_pos_comb_of_mem_openVertexSphericalTriangle _ _ _ (facet_isPositive hgp hf₁) hx₁
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, hx2_eq⟩ :=
    exists_pos_comb_of_mem_openVertexSphericalTriangle _ _ _ (facet_isPositive hgp hf₂) hx₂
  have hs₁ := facet_support_and_height hgp hr0 hr hcov hf₁
  have hs₂ := facet_support_and_height hgp hr0 hr hcov hf₂
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hh₁_pos : 0 < facetHeight hf₁ := lt_of_lt_of_le hcos_pos hs₁.2.2.2.2.2.1
  have hh₂_pos : 0 < facetHeight hf₂ := lt_of_lt_of_le hcos_pos hs₂.2.2.2.2.2.1
  -- Compute ⟨u₁, x⟩ and ⟨u₂, x⟩ in two ways:
  have hu1_x1 : inner ℝ (facetUnitNormal hf₁).1 x.1 = (c₁ + c₂ + c₃) * facetHeight hf₁ := by
    rw [hx1_eq]; simp only [inner_add_right, real_inner_smul_right, hs₁.1, hs₁.2.1, hs₁.2.2.1]; ring
  have hu1_x2 : inner ℝ (facetUnitNormal hf₁).1 x.1 ≤ (d₁ + d₂ + d₃) * facetHeight hf₁ := by
    rw [hx2_eq]; simp only [inner_add_right, real_inner_smul_right]
    have h1 := hs₁.2.2.2.1 f₂.1; have h2 := hs₁.2.2.2.1 f₂.2.1; have h3 := hs₁.2.2.2.1 f₂.2.2
    nlinarith only [hd₁, hd₂, hd₃, h1, h2, h3]
  have hu2_x2 : inner ℝ (facetUnitNormal hf₂).1 x.1 = (d₁ + d₂ + d₃) * facetHeight hf₂ := by
    rw [hx2_eq]; simp only [inner_add_right, real_inner_smul_right, hs₂.1, hs₂.2.1, hs₂.2.2.1]; ring
  have hu2_x1 : inner ℝ (facetUnitNormal hf₂).1 x.1 ≤ (c₁ + c₂ + c₃) * facetHeight hf₂ := by
    rw [hx1_eq]; simp only [inner_add_right, real_inner_smul_right]
    have h1 := hs₂.2.2.2.1 f₁.1; have h2 := hs₂.2.2.2.1 f₁.2.1; have h3 := hs₂.2.2.2.1 f₁.2.2
    nlinarith only [hc₁, hc₂, hc₃, h1, h2, h3]
  have hsum_eq : c₁ + c₂ + c₃ = d₁ + d₂ + d₃ := by
    nlinarith only [hu1_x1, hu1_x2, hu2_x1, hu2_x2, hh₁_pos, hh₂_pos]
  -- Therefore equality holds in hu2_x1, forcing f₁.1, f₁.2.1, f₁.2.2 ∈ {f₂.1, f₂.2.1, f₂.2.2}!
  have heq_u2 : c₁ * inner ℝ (facetUnitNormal hf₂).1 (q f₁.1).1 +
      c₂ * inner ℝ (facetUnitNormal hf₂).1 (q f₁.2.1).1 +
      c₃ * inner ℝ (facetUnitNormal hf₂).1 (q f₁.2.2).1 =
      (c₁ + c₂ + c₃) * facetHeight hf₂ := by
    have h := hu2_x2
    rw [← hsum_eq] at h
    rw [hx1_eq] at h
    simpa only [inner_add_right, real_inner_smul_right] using h
  have hmem : ∀ m : Fin n, inner ℝ (facetUnitNormal hf₂).1 (q m).1 = facetHeight hf₂ →
      m = f₂.1 ∨ m = f₂.2.1 ∨ m = f₂.2.2 := by
    intro m hm
    by_contra hnot
    push Not at hnot
    linarith [hs₂.2.2.2.2.1 m hnot.1 hnot.2.1 hnot.2.2]
  have hle1 := hs₂.2.2.2.1 f₁.1
  have hle2 := hs₂.2.2.2.1 f₁.2.1
  have hle3 := hs₂.2.2.2.1 f₁.2.2
  have hm1 : f₁.1 = f₂.1 ∨ f₁.1 = f₂.2.1 ∨ f₁.1 = f₂.2.2 :=
    hmem f₁.1 (by nlinarith only [hc₁, hc₂, hc₃, heq_u2, hle1, hle2, hle3])
  have hm2 : f₁.2.1 = f₂.1 ∨ f₁.2.1 = f₂.2.1 ∨ f₁.2.1 = f₂.2.2 :=
    hmem f₁.2.1 (by nlinarith only [hc₁, hc₂, hc₃, heq_u2, hle1, hle2, hle3])
  have hm3 : f₁.2.2 = f₂.1 ∨ f₁.2.2 = f₂.2.1 ∨ f₁.2.2 = f₂.2.2 :=
    hmem f₁.2.2 (by nlinarith only [hc₁, hc₂, hc₃, heq_u2, hle1, hle2, hle3])
  -- Since f₁.1 < f₁.2.1, f₁.1 < f₁.2.2, and f₂.1 < f₂.2.1, f₂.1 < f₂.2.2, we must have f₁.1 = f₂.1!
  have hf1_eq : f₁.1 = f₂.1 := by
    rcases hm1 with h | h | h
    · exact h
    · exfalso
      have hgt : f₂.1 < f₁.1 := h ▸ hf₂.1
      have hne2 : f₁.2.1 ≠ f₂.1 := (lt_trans hgt hf₁.1).ne'
      have hne3 : f₁.2.2 ≠ f₂.1 := (lt_trans hgt hf₁.2.1).ne'
      rcases hm2 with h2 | h2 | h2
      · exact hne2 h2
      · exact hf₁.1.ne (h.trans h2.symm)
      · rcases hm3 with h3 | h3 | h3
        · exact hne3 h3
        · exact hf₁.2.1.ne (h.trans h3.symm)
        · exact hf₁.2.2.1 (h2.trans h3.symm)
    · exfalso
      have hgt : f₂.1 < f₁.1 := h ▸ hf₂.2.1
      have hne2 : f₁.2.1 ≠ f₂.1 := (lt_trans hgt hf₁.1).ne'
      have hne3 : f₁.2.2 ≠ f₂.1 := (lt_trans hgt hf₁.2.1).ne'
      rcases hm2 with h2 | h2 | h2
      · exact hne2 h2
      · rcases hm3 with h3 | h3 | h3
        · exact hne3 h3
        · exact hf₁.2.2.1 (h2.trans h3.symm)
        · exact hf₁.2.1.ne (h.trans h3.symm)
      · exact hf₁.1.ne (h.trans h2.symm)
  -- Now {f₁.2.1, f₁.2.2} = {f₂.2.1, f₂.2.2}, and orientation ⟨q i, q j × q k⟩ > 0 fixes the order!
  have hrem2 : f₁.2.1 = f₂.2.1 ∨ f₁.2.1 = f₂.2.2 := by
    rcases hm2 with h | h | h
    · exfalso; exact hf₁.1.ne (hf1_eq.trans h.symm)
    · left; exact h
    · right; exact h
  have hrem3 : f₁.2.2 = f₂.2.1 ∨ f₁.2.2 = f₂.2.2 := by
    rcases hm3 with h | h | h
    · exfalso; exact hf₁.2.1.ne (hf1_eq.trans h.symm)
    · left; exact h
    · right; exact h
  rcases hrem2 with h2 | h2
  · rcases hrem3 with h3 | h3
    · exfalso; exact hf₁.2.2.1 (h2.trans h3.symm)
    · exact Prod.ext hf1_eq (Prod.ext h2 h3)
  · rcases hrem3 with h3 | h3
    · -- Swapped orientation contradicts both hf₁.2.2.2.1 and hf₂.2.2.2.1 > 0
      exfalso
      have h1 := hf₁.2.2.2.1
      have h2' := hf₂.2.2.2.1
      rw [hf1_eq, h2, h3] at h1
      have hanti : sphericalCross (q f₂.2.2).1 (q f₂.2.1).1 =
          -sphericalCross (q f₂.2.1).1 (q f₂.2.2).1 := by
        ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
      rw [hanti, inner_neg_right] at h1
      linarith
    · exfalso; exact hf₁.2.2.1 (h2.trans h3.symm)

/-- The union of all edge great circles `{x ∈ S² | ⟨x, q i × q j⟩ = 0}` for `i ≠ j`. -/
def edgeGreatCircles {n : ℕ} (q : Fin n → UnitSphere) : Set UnitSphere :=
  ⋃ (i : Fin n), ⋃ (j : Fin n), ⋃ (_ : i ≠ j),
    {x : UnitSphere | inner ℝ x.1 (sphericalCross (q i).1 (q j).1) = 0}

/-- The union of all edge great circles has `surfaceAreaMeasure` zero. -/
theorem surfaceAreaMeasure_edgeGreatCircles_zero {n : ℕ} {q : Fin n → UnitSphere}
    (hgp : InGeneralPosition q) :
    surfaceAreaMeasure (edgeGreatCircles q) = 0 := by
  unfold edgeGreatCircles
  rw [MeasureTheory.measure_iUnion_null_iff]; intro i
  rw [MeasureTheory.measure_iUnion_null_iff]; intro j
  rw [MeasureTheory.measure_iUnion_null_iff]; intro hij
  let c : UnitSphere := inwardEdgeNormal (q i) (q j) (hgp.cross_ne_zero hij)
  have hsub : {x : UnitSphere | inner ℝ x.1 (sphericalCross (q i).1 (q j).1) = 0} ⊆
      {x : UnitSphere | geoDist c x = Real.pi / 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [geoDist_eq_arccos_inner]
    have hinner : inner ℝ c.1 x.1 = 0 := by
      dsimp [c, inwardEdgeNormal, normalizeUnitSphere]
      rw [real_inner_smul_left, real_inner_comm, hx, mul_zero]
    rw [hinner, Real.arccos_zero]
  exact MeasureTheory.measure_mono_null hsub (surfaceAreaMeasure_geoDist_eq_zero c (Real.pi / 2))

/-- Supporting hyperplane at a boundary point of a nonempty compact convex set `K ⊆ E3`. -/
private theorem exists_supporting_unit_normal_at_frontier {K : Set E3}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hne : K.Nonempty)
    {z : E3} (hz : z ∈ frontier K) :
    ∃ v : UnitSphere, ∀ y ∈ K, inner ℝ v.1 y ≤ inner ℝ v.1 z := by
  -- For each m : ℕ, find y_m ∈ ball z (1/(m+1)) \ K
  have hseq : ∀ m : ℕ, ∃ y : E3, ‖y - z‖ < 1 / ((m : ℝ) + 1) ∧ y ∉ K := by
    intro m
    have hnot_int : z ∉ interior K := hz.2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hnot_int
    push Not at hnot_int
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.mp (hnot_int (1 / ((m : ℝ) + 1)) hpos)
    exact ⟨y, by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball, hy_not⟩
  choose y hy_dist hy_not using hseq
  have hsep : ∀ m : ℕ, ∃ v : UnitSphere, ∀ w ∈ K, inner ℝ v.1 w < inner ℝ v.1 (y m) := by
    intro m
    obtain ⟨v, hv_ne, hv_lt⟩ := exists_separating_vector_of_not_mem_compact_convex hconv hcomp hne (hy_not m)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']⟩, ?_⟩
    intro w hw
    simp only [real_inner_smul_left]
    exact mul_lt_mul_of_pos_left (hv_lt w hw) (inv_pos.mpr hnv)
  choose v hv_lt using hsep
  -- UnitSphere is compact, so v has a convergent subsequence
  have hScomp : IsCompact (Set.univ : Set UnitSphere) := isCompact_univ
  obtain ⟨v₀, -, φ, hφ_mono, hφ_lim⟩ :=
    hScomp.tendsto_subseq (fun m => Set.mem_univ (v m))
  refine ⟨v₀, fun w hw => ?_⟩
  have hlim_y : Filter.Tendsto (fun m => y (φ m)) Filter.atTop (nhds z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => ?_⟩
    have hle : (N : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
      have : N ≤ φ m := le_trans hm (hφ_mono.id_le m)
      exact_mod_cast Nat.add_le_add_right this 1
    have h1 : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    rw [dist_eq_norm]
    exact lt_trans (hy_dist (φ m)) (lt_of_le_of_lt h1 hN)
  have hlim_v : Filter.Tendsto (fun m => (v (φ m)).1) Filter.atTop (nhds v₀.1) :=
    (continuous_subtype_val.tendsto v₀).comp hφ_lim
  have hlim_lhs : Filter.Tendsto (fun m => inner ℝ (v (φ m)).1 w) Filter.atTop
      (nhds (inner ℝ v₀.1 w)) :=
    hlim_v.inner tendsto_const_nhds
  have hlim_rhs : Filter.Tendsto (fun m => inner ℝ (v (φ m)).1 (y (φ m))) Filter.atTop
      (nhds (inner ℝ v₀.1 z)) :=
    hlim_v.inner hlim_y
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.Eventually.of_forall fun m => (hv_lt (φ m) w hw).le)

/-- Vector triple product identity `(u₁ × u₂) × u₃ = ⟨u₁, u₃⟩ u₂ - ⟨u₂, u₃⟩ u₁` in `E3`. -/
private theorem sphericalCross_cross (u₁ u₂ u₃ : E3) :
    sphericalCross (sphericalCross u₁ u₂) u₃ =
      inner ℝ u₁ u₃ • u₂ - inner ℝ u₂ u₃ • u₁ := by
  ext m
  fin_cases m <;> simp [sphericalCross, cross_apply, inner_E3] <;> ring

private theorem sphericalCross_zero_left (v : E3) : sphericalCross 0 v = 0 := by
  ext m; fin_cases m <;> simp [sphericalCross]

/-- P4 core covering theorem: every point `x ∈ S²` outside `edgeGreatCircles q` belongs to
`openVertexSphericalTriangle` of some canonical facet `f ∈ facets q`. -/
theorem exists_facet_mem_openVertexSphericalTriangle {n : ℕ} {q : Fin n → UnitSphere}
    (hgp : InGeneralPosition q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    (hcov : IsCovering q r) {x : UnitSphere} (hx : x ∉ edgeGreatCircles q) :
    ∃ (f : Fin n × Fin n × Fin n) (hf : IsFacet q f),
      x ∈ openVertexSphericalTriangle (q f.1) (q f.2.1) (q f.2.2) (facet_isPositive hgp hf) := by
  let K : Set E3 := convexHull ℝ (Set.range (fun i => (q i).1))
  have hconv : Convex ℝ K := convex_convexHull ℝ _
  have hcomp : IsCompact K := (Set.finite_range (fun i => (q i).1)).isCompact_convexHull (𝕜 := ℝ)
  have hclosed : IsClosed K := hcomp.isClosed
  have hball := closedBall_subset_convexHull_of_acute_covering q hr0 hr hcov
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hne : K.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hcos_pos.le)⟩
  -- Ray {t • x | t ≥ 0} intersects K in a closed bounded interval [0, tMax]
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • x.1 ∈ K}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hball (Metric.mem_closedBall_self hcos_pos.le)⟩
  have hK_le1 : ∀ y ∈ K, ‖y‖ ≤ 1 := by
    intro y hy
    have hsub : K ⊆ Metric.closedBall (0 : E3) 1 :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; simp [(q i).2]) (convex_closedBall 0 1)
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hy
  have hS_bdd : BddAbove S := ⟨1, fun t ⟨ht0, htK⟩ => by
    have := hK_le1 (t • x.1) htK
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, x.2, mul_one] at this⟩
  set tMax := sSup S
  have htMax_ge : Real.cos r ≤ tMax := by
    apply le_csSup hS_bdd
    refine ⟨hcos_pos.le, hball ?_⟩
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hcos_pos, x.2]
  have htMax_pos : 0 < tMax := lt_of_lt_of_le hcos_pos htMax_ge
  have hzK : tMax • x.1 ∈ K := by
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (hclosed.preimage (continuous_id.smul continuous_const))
    exact (hS_closed.csSup_mem hS_ne hS_bdd).2
  have hz_front : tMax • x.1 ∈ frontier K := by
    refine ⟨subset_closure hzK, ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball_sub⟩ := hint
    have hmem_K : (tMax + ε / 2) • x.1 ∈ K := by
      apply hball_sub
      rw [Metric.mem_ball, dist_eq_norm, ← sub_smul]
      have hsub : tMax + ε / 2 - tMax = ε / 2 := by ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), x.2, mul_one]
      linarith
    have hle : tMax + ε / 2 ≤ tMax := le_csSup hS_bdd ⟨by linarith, hmem_K⟩
    linarith
  -- Supporting unit normal v at z = tMax • x
  obtain ⟨v, hv_supp⟩ := exists_supporting_unit_normal_at_frontier hconv hcomp hne hz_front
  set h := inner ℝ v.1 (tMax • x.1)
  have hh_pos : 0 < h := by
    have hmem_ball : (Real.cos r) • v.1 ∈ K := by
      apply hball
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hcos_pos, v.2]
    have hle := hv_supp _ hmem_ball
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, v.2] at hle
    linarith
  -- Express z = tMax • x as a convex combination of vertices in Fin n
  rw [show K = convexHull ℝ (Set.range fun i => (q i).1) from rfl,
    convexHull_range_eq_exists_affineCombination] at hzK
  obtain ⟨s_comb, w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := hzK
  let w : Fin n → ℝ := fun i => if i ∈ s_comb then w₀ i else 0
  have hw0 : ∀ i : Fin n, 0 ≤ w i := fun i => by
    dsimp only [w]; split_ifs with hi
    · exact hw₀_nn i hi
    · exact le_rfl
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    dsimp only [w]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hw₀_sum
  have hw_eq : ∑ i : Fin n, w i • (q i).1 = tMax • x.1 := by
    have hlin : s_comb.affineCombination ℝ (fun i => (q i).1) w₀ =
        ∑ i ∈ s_comb, w₀ i • (q i).1 :=
      s_comb.affineCombination_eq_linear_combination (fun i => (q i).1) w₀ hw₀_sum
    rw [← hw₀_eq, hlin]
    dsimp only [w]
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  -- Support indices I = {i | 0 < w i} all satisfy ⟨v, q i⟩ = h!
  have hv_le : ∀ i : Fin n, inner ℝ v.1 (q i).1 ≤ h := fun i =>
    hv_supp (q i).1 (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hv_eq_of_pos : ∀ i : Fin n, 0 < w i → inner ℝ v.1 (q i).1 = h := by
    intro i hwi
    by_contra hne_h
    have hlt : inner ℝ v.1 (q i).1 < h := lt_of_le_of_ne (hv_le i) hne_h
    have hsum_lt : ∑ j : Fin n, w j * inner ℝ v.1 (q j).1 < ∑ j : Fin n, w j * h := by
      apply Finset.sum_lt_sum
      · intro j _; exact mul_le_mul_of_nonneg_left (hv_le j) (hw0 j)
      · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hwi⟩
    have hlhs : ∑ j : Fin n, w j * inner ℝ v.1 (q j).1 = h := by
      have h1 : inner ℝ v.1 (∑ j : Fin n, w j • (q j).1) = h := by
        simpa [Finset.centerMass, hw_sum] using congrArg (inner ℝ v.1) hw_eq
      rw [inner_sum] at h1
      simpa only [real_inner_smul_right] using h1
    rw [← Finset.sum_mul, hw_sum, one_mul] at hsum_lt
    linarith
  -- Let supp = Finset.univ.filter (fun i => 0 < w i).
  -- By general position (no 4 coplanar), supp.card ≤ 3!
  classical
  let supp : Finset (Fin n) := Finset.univ.filter (fun i => 0 < w i)
  have hsupp_eq : ∑ i ∈ supp, w i • (q i).1 = tMax • x.1 := by
    rw [← hw_eq]
    have hzero : ∀ i ∈ Finset.univ, i ∉ supp → w i • (q i).1 = 0 := by
      intro i _ hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have h0 : w i = 0 := le_antisymm hi (hw0 i)
      rw [h0, zero_smul]
    exact Finset.sum_subset (Finset.subset_univ supp) hzero
  -- All i ∈ supp lie on ⟨v, q i⟩ = h, so no 4 distinct elements can be in supp
  have hcard_le3 : supp.card ≤ 3 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨s4, hs4_sub, hs4_card⟩ := Finset.exists_subset_card_eq (show 4 ≤ supp.card by omega)
    -- Extract 4 distinct elements a, b, c, d ∈ s4
    obtain ⟨a, ha, s3, hs3_card, hnot_a, rfl⟩ :
        ∃ a ∈ s4, ∃ s3 : Finset (Fin n), s3.card = 3 ∧ a ∉ s3 ∧ s4 = insert a s3 := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s4.card)
      refine ⟨a, ha, s4.erase a, by rw [Finset.card_erase_of_mem ha, hs4_card],
        Finset.notMem_erase a s4, (Finset.insert_erase ha).symm⟩
    obtain ⟨b, hb, s2, hs2_card, hnot_b, rfl⟩ :
        ∃ b ∈ s3, ∃ s2 : Finset (Fin n), s2.card = 2 ∧ b ∉ s2 ∧ s3 = insert b s2 := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s3.card)
      refine ⟨b, hb, s3.erase b, by rw [Finset.card_erase_of_mem hb, hs3_card],
        Finset.notMem_erase b s3, (Finset.insert_erase hb).symm⟩
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hs2_card
    have ha_s : a ∈ supp := hs4_sub (by simp)
    have hb_s : b ∈ supp := hs4_sub (by simp)
    have hc_s : c ∈ supp := hs4_sub (by simp)
    have hd_s : d ∈ supp := hs4_sub (by simp)
    have hab : a ≠ b := fun h => hnot_a (by simp [h])
    have hac : a ≠ c := fun h => hnot_a (by simp [h])
    have had : a ≠ d := fun h => hnot_a (by simp [h])
    have hbc : b ≠ c := fun h => hnot_b (by simp [h])
    have hbd : b ≠ d := fun h => hnot_b (by simp [h])
    have hva : inner ℝ v.1 (q a).1 = h := hv_eq_of_pos a (Finset.mem_filter.mp ha_s).2
    have hvb : inner ℝ v.1 (q b).1 = h := hv_eq_of_pos b (Finset.mem_filter.mp hb_s).2
    have hvc : inner ℝ v.1 (q c).1 = h := hv_eq_of_pos c (Finset.mem_filter.mp hc_s).2
    have hvd : inner ℝ v.1 (q d).1 = h := hv_eq_of_pos d (Finset.mem_filter.mp hd_s).2
    -- v is orthogonal to (q b - q a), (q c - q a), (q d - q a), so their triple product is 0!
    have hvb' : inner ℝ ((q b).1 - (q a).1) v.1 = 0 := by rw [real_inner_comm, inner_sub_right, hvb, hva, sub_self]
    have hvc' : inner ℝ ((q c).1 - (q a).1) v.1 = 0 := by rw [real_inner_comm, inner_sub_right, hvc, hva, sub_self]
    have hvd' : inner ℝ ((q d).1 - (q a).1) v.1 = 0 := by rw [real_inner_comm, inner_sub_right, hvd, hva, sub_self]
    have hzero_vec : inner ℝ ((q d).1 - (q a).1)
        (sphericalCross ((q b).1 - (q a).1) ((q c).1 - (q a).1)) • v.1 = 0 := by
      have h1 : sphericalCross (sphericalCross ((q b).1 - (q a).1) ((q c).1 - (q a).1)) v.1 = 0 := by
        rw [sphericalCross_cross, hvb', hvc']; simp
      have hpar : sphericalCross ((q b).1 - (q a).1) ((q c).1 - (q a).1) =
          inner ℝ (sphericalCross ((q b).1 - (q a).1) ((q c).1 - (q a).1)) v.1 • v.1 := by
        have h0 := congrArg (fun z => sphericalCross z v.1) h1
        have hvv : inner ℝ v.1 v.1 = 1 := by rw [real_inner_self_eq_norm_sq, v.2]; norm_num
        rw [sphericalCross_cross, hvv, one_smul, sphericalCross_zero_left] at h0
        exact (sub_eq_zero.mp h0).symm
      rw [hpar, real_inner_smul_right, hvd', mul_zero, zero_smul]
    have hdet0 : inner ℝ ((q d).1 - (q a).1)
        (sphericalCross ((q b).1 - (q a).1) ((q c).1 - (q a).1)) = 0 := by
      rcases smul_eq_zero.mp hzero_vec with h0 | hv0
      · exact h0
      · exfalso; have := v.2; rw [hv0, norm_zero] at this; norm_num at this
    exact hgp.noncoplanar hab hac had hbc hbd hcd hdet0
  -- Next, since x ∉ edgeGreatCircles q, supp.card cannot be 0, 1, or 2!
  have hcard_eq3 : supp.card = 3 := by
    have hne_0 : supp.card ≠ 0 := by
      intro h0
      have hemp : supp = ∅ := Finset.card_eq_zero.mp h0
      rw [hemp, Finset.sum_empty] at hsupp_eq
      have hnorm : ‖tMax • x.1‖ = 0 := by rw [← hsupp_eq, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htMax_pos, x.2, mul_one] at hnorm
      linarith
    have hne_1 : supp.card ≠ 1 := by
      intro h1
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
      rw [hi_eq, Finset.sum_singleton] at hsupp_eq
      -- Since n ≥ 2 (if n ≤ 1, no acute covering exists!), pick j ≠ i
      have h2 : 2 ≤ n := by
        by_contra hlt2
        push Not at hlt2
        have hn_pos : 0 < n := Fin.pos i
        have hn1 : n = 1 := by omega
        subst hn1
        have hcov_anti := hcov ⟨-(q ⟨0, by omega⟩).1, by rw [norm_neg, (q _).2]⟩
        obtain ⟨k, hk⟩ := hcov_anti
        have hk0 : k = ⟨0, by omega⟩ := Fin.eq_zero k
        rw [hk0] at hk
        change geoDist (q 0) ⟨-(q 0).1, _⟩ ≤ r at hk
        rw [geoDist_eq_arccos_inner, inner_neg_right, real_inner_self_eq_norm_sq, (q 0).2] at hk
        norm_num at hk; linarith
      obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
        by_cases h0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; intro heq; exact absurd (congrArg Fin.val heq) (by norm_num)⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      apply hx
      unfold edgeGreatCircles
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, ?_⟩⟩⟩
      simp only [Set.mem_ofPred_eq]
      have h0 : inner ℝ (tMax • x.1) (sphericalCross (q i).1 (q j).1) = 0 := by
        rw [← hsupp_eq, real_inner_smul_left]
        have : inner ℝ (q i).1 (sphericalCross (q i).1 (q j).1) = 0 := by
          simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct_comm, dot_self_cross]
        rw [this, mul_zero]
      rw [real_inner_smul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left htMax_pos.ne'
    have hne_2 : supp.card ≠ 2 := by
      intro h2
      obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
      rw [hij_eq, Finset.sum_pair hij] at hsupp_eq
      apply hx
      unfold edgeGreatCircles
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, ?_⟩⟩⟩
      simp only [Set.mem_ofPred_eq]
      have h0 : inner ℝ (tMax • x.1) (sphericalCross (q i).1 (q j).1) = 0 := by
        rw [← hsupp_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hi0 : inner ℝ (q i).1 (sphericalCross (q i).1 (q j).1) = 0 := by
          simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct_comm, dot_self_cross]
        have hj0 : inner ℝ (q j).1 (sphericalCross (q i).1 (q j).1) = 0 := by
          simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct_comm, dot_cross_self]
        rw [hi0, hj0]; ring
      rw [real_inner_smul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left htMax_pos.ne'
    omega
  -- Extract the 3 vertices of supp and orient them canonically with minimum index first!
  obtain ⟨a, b, c, hab, hac, hbc, hsupp3⟩ := Finset.card_eq_three.mp hcard_eq3
  -- Sort so that i = min a (min b c) is first
  let i := min a (min b c)
  have hi_mem : i ∈ supp := by
    rw [hsupp3]; dsimp [i]
    rcases min_cases a (min b c) with ⟨h, _⟩ | ⟨h, _⟩
    · simp [h]
    · rw [h]; rcases min_cases b c with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [h']
  have hrem_card : (supp.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hi_mem, hcard_eq3]
  obtain ⟨j₀, k₀, hjk0, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hsupp_ijk : supp = {i, j₀, k₀} := by
    have h1 := Finset.insert_erase hi_mem
    rw [hrem_eq] at h1
    exact h1.symm
  have hij0 : i < j₀ := by
    have hj_mem : j₀ ∈ supp := by rw [hsupp_ijk]; simp
    have hj_ne : j₀ ≠ i := fun h => by
      have : j₀ ∈ supp.erase i := by rw [hrem_eq]; simp
      exact (Finset.mem_erase.mp this).1 h
    rw [hsupp3] at hj_mem
    have hle : i ≤ j₀ := by
      dsimp [i]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
      rcases hj_mem with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    exact lt_of_le_of_ne hle hj_ne.symm
  have hik0 : i < k₀ := by
    have hk_mem : k₀ ∈ supp := by rw [hsupp_ijk]; simp
    have hk_ne : k₀ ≠ i := fun h => by
      have : k₀ ∈ supp.erase i := by rw [hrem_eq]; simp
      exact (Finset.mem_erase.mp this).1 h
    rw [hsupp3] at hk_mem
    have hle : i ≤ k₀ := by
      dsimp [i]; simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    exact lt_of_le_of_ne hle hk_ne.symm
  -- Helper: given (i, j, k) with supp = {i, j, k}, i < j, i < k, j ≠ k, and ⟨q i, q j × q k⟩ > 0,
  -- prove IsFacet q (i, j, k) and x ∈ openVertexSphericalTriangle!
  have hbuild : ∀ j k : Fin n, supp = {i, j, k} → i < j → i < k → j ≠ k →
      0 < inner ℝ (q i).1 (sphericalCross (q j).1 (q k).1) →
      ∃ (f : Fin n × Fin n × Fin n) (hf : IsFacet q f),
        x ∈ openVertexSphericalTriangle (q f.1) (q f.2.1) (q f.2.2) (facet_isPositive hgp hf) := by
    intro j k hsk hij hik hjk hdet_pos
    have hvi : inner ℝ v.1 (q i).1 = h := hv_eq_of_pos i (Finset.mem_filter.mp (show i ∈ supp by rw [hsk]; simp)).2
    have hvj : inner ℝ v.1 (q j).1 = h := hv_eq_of_pos j (Finset.mem_filter.mp (show j ∈ supp by rw [hsk]; simp)).2
    have hvk : inner ℝ v.1 (q k).1 = h := hv_eq_of_pos k (Finset.mem_filter.mp (show k ∈ supp by rw [hsk]; simp)).2
    -- Show facetRawNormal q (i, j, k) is a positive multiple of v.1!
    set N := facetRawNormal q (i, j, k)
    have hN_par : N = inner ℝ N v.1 • v.1 := by
      have hvb' : inner ℝ ((q j).1 - (q i).1) v.1 = 0 := by
        rw [real_inner_comm, inner_sub_right, hvj, hvi, sub_self]
      have hvc' : inner ℝ ((q k).1 - (q i).1) v.1 = 0 := by
        rw [real_inner_comm, inner_sub_right, hvk, hvi, sub_self]
      have h1 : sphericalCross N v.1 = 0 := by
        dsimp [N, facetRawNormal]; rw [sphericalCross_cross, hvb', hvc']; simp
      have h0 := congrArg (fun z => sphericalCross z v.1) h1
      have hvv : inner ℝ v.1 v.1 = 1 := by rw [real_inner_self_eq_norm_sq, v.2]; norm_num
      rw [sphericalCross_cross, hvv, one_smul, sphericalCross_zero_left] at h0
      exact (sub_eq_zero.mp h0).symm
    have hNv_pos : 0 < inner ℝ N v.1 := by
      have hNi : inner ℝ N (q i).1 = inner ℝ (q i).1 (sphericalCross (q j).1 (q k).1) := by
        simp [N, facetRawNormal, inner_E3, sphericalCross, cross_apply]; ring
      rw [hN_par, real_inner_smul_left, hvi] at hNi
      nlinarith only [hNi, hdet_pos, hh_pos]
    have hf : IsFacet q (i, j, k) := by
      refine ⟨hij, hik, hjk, hdet_pos, fun m hmi hmj hmk => ?_⟩
      have hle_m : inner ℝ v.1 ((q m).1 - (q i).1) ≤ 0 := by
        rw [inner_sub_right, hvi]; linarith [hv_le m]
      have hne_m : inner ℝ N ((q m).1 - (q i).1) ≠ 0 := by
        rw [real_inner_comm]
        exact hgp.noncoplanar hij.ne hik.ne hmi.symm hjk hmj.symm hmk.symm
      have hle_N : inner ℝ N ((q m).1 - (q i).1) ≤ 0 := by
        rw [hN_par, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos hNv_pos.le hle_m
      exact lt_of_le_of_ne hle_N hne_m
    have hwi : 0 < w i := (Finset.mem_filter.mp (show i ∈ supp by rw [hsk]; simp)).2
    have hwj : 0 < w j := (Finset.mem_filter.mp (show j ∈ supp by rw [hsk]; simp)).2
    have hwk : 0 < w k := (Finset.mem_filter.mp (show k ∈ supp by rw [hsk]; simp)).2
    have hcomb : tMax • x.1 = w i • (q i).1 + w j • (q j).1 + w k • (q k).1 := by
      rw [← hsupp_eq, hsk, Finset.sum_insert (by simp [hij.ne, hik.ne]), Finset.sum_pair hjk, add_assoc]
    have hpos_f : IsPositiveSphericalTriangle (q i) (q j) (q k) :=
      ⟨hdet_pos, hgp.cross_ne_zero hij.ne, hgp.cross_ne_zero hjk, hgp.cross_ne_zero hik.ne'⟩
    have hmem : x ∈ openVertexSphericalTriangle (q i) (q j) (q k) hpos_f :=
      mem_openVertexSphericalTriangle_of_pos_comb (q i) (q j) (q k) hpos_f
        htMax_pos hwi hwj hwk hcomb
    exact ⟨(i, j, k), hf, hmem⟩
  -- Choose orientation (j₀, k₀) or (k₀, j₀) according to the sign of ⟨q i, q j₀ × q k₀⟩
  have hdet_ne := hgp.triple_ne_zero hij0.ne hjk0 hik0.ne
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos_det
  · have hswap : 0 < inner ℝ (q i).1 (sphericalCross (q k₀).1 (q j₀).1) := by
      have hanti : sphericalCross (q k₀).1 (q j₀).1 = -sphericalCross (q j₀).1 (q k₀).1 := by
        ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
      rw [hanti, inner_neg_right]; linarith
    exact hbuild k₀ j₀ (by rw [hsupp_ijk]; ext m; simp; tauto) hik0 hij0 hjk0.symm hswap
  · exact hbuild j₀ k₀ hsupp_ijk hij0 hik0 hjk0 hpos_det

/-! ## Section 4: Total spherical area of all facets equals `4π` (P6.1) -/

/-- P6.1: For any general-position acute covering `q`, the sum of the actual spherical surface
measures of the canonical facet triangles equals `4π`. -/
theorem sum_surfaceAreaMeasure_facets_eq_four_pi {n : ℕ} {q : Fin n → UnitSphere}
    (hgp : InGeneralPosition q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    (hcov : IsCovering q r) :
    ∑ f : {f // f ∈ facets q},
      (surfaceAreaMeasure (vertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
        (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2)))).toReal = 4 * Real.pi := by
  let openTri : {f // f ∈ facets q} → Set UnitSphere := fun f =>
    openVertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
      (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2))
  have hmeas : ∀ f : {f // f ∈ facets q}, MeasurableSet (openTri f) := fun f =>
    measurableSet_openVertexSphericalTriangle _ _ _ _
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {f // f ∈ facets q}) openTri := by
    intro f₁ _ f₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    apply Subtype.ext
    exact facet_unique_of_common_open_point hgp hr0 hr hcov
      ((mem_facets_iff q f₁.1).mp f₁.2) ((mem_facets_iff q f₂.1).mp f₂.2) hx₁ hx₂
  have hsum_enn : ∑ f : {f // f ∈ facets q}, surfaceAreaMeasure (openTri f) =
      surfaceAreaMeasure (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), openTri f) :=
    (MeasureTheory.measure_biUnion_finset hdisj (fun f _ => hmeas f)).symm
  have hunion_eq : surfaceAreaMeasure (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), openTri f) =
      surfaceAreaMeasure (Set.univ : Set UnitSphere) := by
    apply le_antisymm (MeasureTheory.measure_mono (Set.subset_univ _))
    have hcov_sub : (Set.univ : Set UnitSphere) ⊆
        (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), openTri f) ∪ edgeGreatCircles q := by
      intro x _
      by_cases hx : x ∈ edgeGreatCircles q
      · exact Or.inr hx
      · left
        obtain ⟨f, hf, hxf⟩ := exists_facet_mem_openVertexSphericalTriangle hgp hr0 hr hcov hx
        have hmem_f : f ∈ facets q := (mem_facets_iff q f).mpr hf
        refine Set.mem_biUnion (Finset.mem_univ ⟨f, hmem_f⟩) ?_
        dsimp only [openTri]
        rwa [mem_openVertexSphericalTriangle_iff, ← mem_openVertexSphericalTriangle_iff]
    calc surfaceAreaMeasure Set.univ
        ≤ surfaceAreaMeasure ((⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), openTri f) ∪
            edgeGreatCircles q) := MeasureTheory.measure_mono hcov_sub
      _ ≤ surfaceAreaMeasure (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), openTri f) +
            surfaceAreaMeasure (edgeGreatCircles q) := MeasureTheory.measure_union_le _ _
      _ = surfaceAreaMeasure (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), openTri f) := by
            rw [surfaceAreaMeasure_edgeGreatCircles_zero hgp, add_zero]
  have htotal_enn : ∑ f : {f // f ∈ facets q},
      surfaceAreaMeasure (vertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
        (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2))) =
      ENNReal.ofReal (4 * Real.pi) := by
    have heq_open : ∀ f : {f // f ∈ facets q},
        surfaceAreaMeasure (vertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
          (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2))) =
          surfaceAreaMeasure (openTri f) := fun f =>
      surfaceAreaMeasure_vertexSphericalTriangle_eq_open _ _ _ _
    simp_rw [heq_open]
    rw [hsum_enn, hunion_eq, surfaceAreaMeasure_univ_ennreal]
  have hfin : ∀ f ∈ (Finset.univ : Finset {f // f ∈ facets q}),
      surfaceAreaMeasure (vertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
        (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2))) ≠ ⊤ := fun f _ =>
    (surfaceAreaMeasure_apply_lt_top _).ne
  have htoReal := congrArg ENNReal.toReal htotal_enn
  rw [ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal

end Geodesy.Spherical
