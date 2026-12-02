import LeanGeodesy.Spherical.CoveringLowerBound
import LeanGeodesy.Spherical.IntegerDegreeBound
import LeanGeodesy.Spherical.TriangleAngle
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card

/-!
# General-position perturbation reduction for spherical coverings (P3)

Given any 9-point covering configuration `p : Fin 9 → UnitSphere` with angular
radius `r ≤ 43.9°`, the strict gap `43.9° < arccos (67 / 93)` (`arccos_67_div_93_gt_43_9_deg`)
allows perturbing each point within a small geodesic radius `δ > 0` so that the
resulting configuration `q : Fin 9 → UnitSphere`:

1. Is in general position on `S²`: pairwise distinct, no antipodal pairs,
   no three points coplanar with the origin, and no four points coplanar.
2. Still covers `S²` with angular radius `r' < arccos (67 / 93) < π / 2`.
3. Strictly contains the origin in the interior of its convex hull.
-/

namespace Geodesy.Spherical

open Real Matrix
open scoped RealInnerProductSpace

/-- General position for a finite spherical configuration on `S²`. -/
structure InGeneralPosition {n : ℕ} (p : Fin n → UnitSphere) : Prop where
  injective : Function.Injective p
  cross_ne_zero : ∀ {i j : Fin n}, i ≠ j → sphericalCross (p i).1 (p j).1 ≠ 0
  triple_ne_zero : ∀ {i j k : Fin n}, i ≠ j → j ≠ k → i ≠ k →
    inner ℝ (p i).1 (sphericalCross (p j).1 (p k).1) ≠ 0
  noncoplanar : ∀ {i j k l : Fin n},
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    inner ℝ ((p l).1 - (p i).1)
      (sphericalCross ((p j).1 - (p i).1) ((p k).1 - (p i).1)) ≠ 0

/-! ## Section 1: Perturbation stability of `IsCovering` -/

/-- Moving every center by at most `δ` increases the covering radius by at most `δ`. -/
theorem isCovering_perturb {n : ℕ} {p q : Fin n → UnitSphere} {r δ : ℝ}
    (hcov : IsCovering p r) (hdist : ∀ i, geoDist (p i) (q i) ≤ δ) :
    IsCovering q (r + δ) := by
  intro y
  obtain ⟨i, hi⟩ := hcov y
  change geoDist (p i) y ≤ r at hi
  refine ⟨i, ?_⟩
  change geoDist (q i) y ≤ r + δ
  have htri : geoDist (q i) y ≤ geoDist (q i) (p i) + geoDist (p i) y :=
    geoDist_triangle (q i) (p i) y
  rw [geoDist_comm (q i) (p i)] at htri
  linarith [hdist i]

/-! ## Section 2: Elementary avoidance of finitely many affine planes on `S²` -/

/-- A non-trivial quadratic equation has at most two real roots. -/
private theorem quadratic_roots_finite (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Set.Finite {u : ℝ | a * u ^ 2 + b * u + c = 0} := by
  by_contra hinf
  have hinf' : {u : ℝ | a * u ^ 2 + b * u + c = 0}.Infinite := hinf
  obtain ⟨u₁, hu₁⟩ := hinf'.nonempty
  obtain ⟨u₂, hu₂, hne12⟩ := (hinf'.sdiff (Set.finite_singleton u₁)).nonempty
  have h12 : u₂ ≠ u₁ := by simpa using hne12
  obtain ⟨u₃, hu₃, hne123⟩ :=
    (hinf'.sdiff ((Set.finite_singleton u₂).insert u₁)).nonempty
  have h13 : u₃ ≠ u₁ := fun heq => hne123 (by simp [heq])
  have h23 : u₃ ≠ u₂ := fun heq => hne123 (by simp [heq])
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂ hu₃
  have hsub12 : (u₂ - u₁) * (a * (u₂ + u₁) + b) = 0 := by linear_combination hu₂ - hu₁
  have hsub13 : (u₃ - u₁) * (a * (u₃ + u₁) + b) = 0 := by linear_combination hu₃ - hu₁
  have hlin12 : a * (u₂ + u₁) + b = 0 := (mul_eq_zero.mp hsub12).resolve_left (sub_ne_zero.mpr h12)
  have hlin13 : a * (u₃ + u₁) + b = 0 := (mul_eq_zero.mp hsub13).resolve_left (sub_ne_zero.mpr h13)
  have ha0 : a = 0 := by
    have hmul : a * (u₃ - u₂) = 0 := by linear_combination hlin13 - hlin12
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h23)
  have hb0 : b = 0 := by rw [ha0] at hlin12; linarith
  have hc0 : c = 0 := by rw [ha0, hb0] at hu₁; linarith
  rcases h with h | h | h <;> contradiction

/-- Construct an orthonormal tangent frame `(e₁, e₂)` at any `p : UnitSphere` with `e₂ = p × e₁`. -/
private theorem exists_orthonormal_tangent (p : UnitSphere) :
    ∃ e₁ e₂ : E3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ p.1 e₁ = 0 ∧ inner ℝ p.1 e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      e₂ = sphericalCross p.1 e₁ := by
  have hp_ne : p.1 ≠ 0 := by intro h; have := p.2; rw [h, norm_zero] at this; norm_num at this
  have hcoord : p.1 0 ≠ 0 ∨ p.1 1 ≠ 0 ∨ p.1 2 ≠ 0 := by
    by_contra h; push Not at h; apply hp_ne
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  -- Pick a nonzero vector orthogonal to p.1
  have horth : ∃ v : E3, v ≠ 0 ∧ inner ℝ p.1 v = 0 := by
    rcases hcoord with h0 | h1 | h2
    · refine ⟨vec3 (-p.1 1) (p.1 0) 0, ?_, ?_⟩
      · intro hv; apply h0; have := congrArg (· 1) hv; simpa [vec3] using this
      · rw [inner_E3]; simp [vec3]; ring
    · refine ⟨vec3 (p.1 1) (-p.1 0) 0, ?_, ?_⟩
      · intro hv; apply h1; have := congrArg (· 0) hv; simpa [vec3] using this
      · rw [inner_E3]; simp [vec3]; ring
    · refine ⟨vec3 0 (-p.1 2) (p.1 1), ?_, ?_⟩
      · intro hv; apply h2; have := congrArg (· 1) hv; simpa [vec3] using this
      · rw [inner_E3]; simp [vec3]; ring
  obtain ⟨v, hv_ne, hv_orth⟩ := horth
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let e₁ : E3 := ‖v‖⁻¹ • v
  have he₁ : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hp1 : inner ℝ p.1 e₁ = 0 := by
    dsimp [e₁]; rw [real_inner_smul_right, hv_orth, mul_zero]
  let e₂ : E3 := sphericalCross p.1 e₁
  have hpp : inner ℝ p.1 p.1 = 1 := by rw [real_inner_self_eq_norm_sq, p.2]; norm_num
  have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have h22 : inner ℝ e₂ e₂ = 1 := by
    have hc : inner ℝ (sphericalCross p.1 e₁) (sphericalCross p.1 e₁) =
        inner ℝ p.1 p.1 * inner ℝ e₁ e₁ - inner ℝ p.1 e₁ * inner ℝ e₁ p.1 := by
      simp only [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        cross_dot_cross, dotProduct_comm]
    dsimp [e₂]; rw [hc, hpp, h11, hp1]; norm_num
  have he₂ : ‖e₂‖ = 1 := by
    have := real_inner_self_eq_norm_sq e₂; rw [h22] at this; nlinarith [norm_nonneg e₂]
  have hp2 : inner ℝ p.1 e₂ = 0 := by
    dsimp [e₂]
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, dot_self_cross]
  have h12 : inner ℝ e₁ e₂ = 0 := by
    dsimp [e₂]
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, dot_cross_self]
  exact ⟨e₁, e₂, he₁, he₂, hp1, hp2, h12, rfl⟩

/-- Core avoidance lemma: within geodesic distance `δ > 0` of any `p : UnitSphere`, there exists
a point `q : UnitSphere` avoiding any finite family of nontrivial affine planes `⟨v, x⟩ = c`. -/
theorem exists_unitSphere_avoiding_planes (p : UnitSphere) {δ : ℝ} (hδ : 0 < δ)
    (planes : Finset (E3 × ℝ)) (hplanes : ∀ pl ∈ planes, pl.1 ≠ 0) :
    ∃ q : UnitSphere, geoDist p q ≤ δ ∧ ∀ pl ∈ planes, inner ℝ pl.1 q.1 ≠ pl.2 := by
  obtain ⟨e₁, e₂, he₁, he₂, hp1, hp2, h12, he₂_eq⟩ := exists_orthonormal_tangent p
  have hpp : inner ℝ p.1 p.1 = 1 := by rw [real_inner_self_eq_norm_sq, p.2]; norm_num
  have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have h22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
  have h1p : inner ℝ e₁ p.1 = 0 := by rw [real_inner_comm]; exact hp1
  have h2p : inner ℝ e₂ p.1 = 0 := by rw [real_inner_comm]; exact hp2
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  -- First pick α ∈ (0, min δ (π/2)) avoiding cos α = c / ⟨v, p⟩ for any plane with ⟨v, e₁⟩ = ⟨v, e₂⟩ = 0
  set αMax := min δ (Real.pi / 2)
  have hαMax : 0 < αMax := lt_min hδ (by positivity)
  have hbad_α : Set.Finite
      {α ∈ Set.Ioo 0 αMax | ∃ pl ∈ planes,
        inner ℝ pl.1 e₁ = 0 ∧ inner ℝ pl.1 e₂ = 0 ∧
        Real.cos α * inner ℝ pl.1 p.1 = pl.2} := by
    have hsub : {α ∈ Set.Ioo 0 αMax | ∃ pl ∈ planes,
        inner ℝ pl.1 e₁ = 0 ∧ inner ℝ pl.1 e₂ = 0 ∧
        Real.cos α * inner ℝ pl.1 p.1 = pl.2} ⊆
        ⋃ pl ∈ planes, {α ∈ Set.Ioo 0 αMax |
          inner ℝ pl.1 e₁ = 0 ∧ inner ℝ pl.1 e₂ = 0 ∧
          Real.cos α * inner ℝ pl.1 p.1 = pl.2} := by
      intro α ⟨hα, pl, hpl, h1, h2, heq⟩
      exact Set.mem_biUnion hpl ⟨hα, h1, h2, heq⟩
    apply Set.Finite.subset _ hsub
    apply Set.Finite.biUnion (Finset.finite_toSet planes)
    intro pl hpl
    by_cases hvp : inner ℝ pl.1 p.1 = 0
    · by_cases hc0 : pl.2 = 0
      · -- If ⟨v, e₁⟩ = ⟨v, e₂⟩ = ⟨v, p⟩ = 0 then v = 0, contradicting hplanes
        have hv0 : pl.1 = 0 → False := hplanes pl hpl
        apply Set.Finite.subset Set.finite_empty
        intro α ⟨_, h1, h2, _⟩
        exfalso; apply hv0
        -- (v × p) × e₁ = ⟨v, e₁⟩ p - ⟨p, e₁⟩ v = 0, so ‖v‖² = ‖v × p‖² = ⟨v × p, e₁⟩² = ⟨v, p × e₁⟩² = ⟨v, e₂⟩² = 0
        have hcc0 : sphericalCross (sphericalCross pl.1 p.1) e₁ = 0 := by
          have hcross_left : sphericalCross (sphericalCross pl.1 p.1) e₁ =
              inner ℝ pl.1 e₁ • p.1 - inner ℝ p.1 e₁ • pl.1 := by
            ext i; fin_cases i <;>
              simp [sphericalCross, cross_apply, EuclideanSpace.inner_eq_star_dotProduct,
                dotProduct, Fin.sum_univ_three] <;> ring
          rw [hcross_left, h1, hp1]; simp
        have hnorm0 : inner ℝ (sphericalCross (sphericalCross pl.1 p.1) e₁)
            (sphericalCross (sphericalCross pl.1 p.1) e₁) = 0 := by
          rw [hcc0, inner_zero_left]
        have hinner_cross : ∀ x y z w : E3,
            inner ℝ (sphericalCross x y) (sphericalCross z w) =
              inner ℝ x z * inner ℝ y w - inner ℝ x w * inner ℝ y z := by
          intro x y z w
          simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            cross_dot_cross, dotProduct_comm]
        rw [hinner_cross, hinner_cross, hpp, h11, hvp] at hnorm0
        have htrip : inner ℝ (sphericalCross pl.1 p.1) e₁ = 0 := by
          have hcyc : inner ℝ (sphericalCross pl.1 p.1) e₁ = inner ℝ pl.1 (sphericalCross p.1 e₁) := by
            rw [real_inner_comm]
            simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
              dotProduct_comm]
            exact triple_product_permutation (WithLp.ofLp e₁) (WithLp.ofLp pl.1) (WithLp.ofLp p.1)
          rw [hcyc, ← he₂_eq, h2]
        have htrip' : inner ℝ e₁ (sphericalCross pl.1 p.1) = 0 := by
          rw [real_inner_comm]; exact htrip
        rw [htrip, htrip'] at hnorm0
        have hv_sq : ‖pl.1‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]; linarith
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg pl.1])
      · apply Set.Finite.subset Set.finite_empty
        intro α ⟨_, _, _, heq⟩; rw [hvp, mul_zero] at heq; exact hc0 heq.symm
    · -- cos is strictly antitone on (0, π/2), so at most one α satisfies cos α = pl.2 / ⟨v, p⟩
      apply Set.Subsingleton.finite
      intro α₁ ⟨hα₁, _, _, heq₁⟩ α₂ ⟨hα₂, _, _, heq₂⟩
      have hcos : Real.cos α₁ = Real.cos α₂ := mul_right_cancel₀ hvp (heq₁.trans heq₂.symm)
      exact Real.injOn_cos ⟨hα₁.1.le, by linarith [hα₁.2, min_le_right δ (Real.pi / 2), Real.pi_pos]⟩
        ⟨hα₂.1.le, by linarith [hα₂.2, min_le_right δ (Real.pi / 2), Real.pi_pos]⟩ hcos
  have hIoo_inf : (Set.Ioo (0 : ℝ) αMax).Infinite := Set.Ioo_infinite hαMax
  obtain ⟨α, hα_mem, hα_good⟩ := (hIoo_inf.sdiff hbad_α).nonempty
  have hα_pos : 0 < α := hα_mem.1
  have hα_le_δ : α ≤ δ := le_trans hα_mem.2.le (min_le_left _ _)
  have hα_lt_half : α < Real.pi / 2 := lt_of_lt_of_le hα_mem.2 (min_le_right _ _)
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  -- Now parametrize the small circle of radius α via u ∈ (0, 1):
  -- γ(u) = cos α • p + sin α • (((1 - u^2)/(1 + u^2)) • e₁ + (2u/(1 + u^2)) • e₂)
  let γ : ℝ → E3 := fun u =>
    Real.cos α • p.1 +
      Real.sin α • (((1 - u ^ 2) / (1 + u ^ 2)) • e₁ + ((2 * u) / (1 + u ^ 2)) • e₂)
  have hγ_norm : ∀ u : ℝ, ‖γ u‖ = 1 := by
    intro u
    have hden : 0 < 1 + u ^ 2 := by positivity
    have hsq : ‖γ u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [γ]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hpp, h11, h22, hp1, hp2, h1p, h2p, h12, h21, mul_zero, add_zero, zero_add]
      have hsc := Real.sin_sq_add_cos_sq α
      field_simp [hden.ne']
      linear_combination (1 + u ^ 2) ^ 2 * hsc
    nlinarith [norm_nonneg (γ u)]
  have hγ_dist : ∀ u : ℝ, geoDist p ⟨γ u, hγ_norm u⟩ ≤ δ := by
    intro u
    rw [geoDist_eq_arccos_inner]
    have hinner : inner ℝ p.1 (γ u) = Real.cos α := by
      dsimp [γ]
      simp only [inner_add_right, real_inner_smul_right, hpp, hp1, hp2, mul_zero, add_zero, mul_one]
    rw [hinner, Real.arccos_cos hα_pos.le (by linarith [Real.pi_pos])]
    exact hα_le_δ
  -- For each plane pl ∈ planes, {u | ⟨pl.1, γ u⟩ = pl.2} is finite (quadratic with nonzero coeffs)
  have hbad_u : Set.Finite {u : ℝ | ∃ pl ∈ planes, inner ℝ pl.1 (γ u) = pl.2} := by
    have hsub : {u : ℝ | ∃ pl ∈ planes, inner ℝ pl.1 (γ u) = pl.2} ⊆
        ⋃ pl ∈ planes, {u : ℝ | inner ℝ pl.1 (γ u) = pl.2} := by
      intro u ⟨pl, hpl, heq⟩; exact Set.mem_biUnion hpl heq
    apply Set.Finite.subset _ hsub
    apply Set.Finite.biUnion (Finset.finite_toSet planes)
    intro pl hpl
    set C := Real.cos α * inner ℝ pl.1 p.1 - pl.2
    set A := Real.sin α * inner ℝ pl.1 e₁
    set B := Real.sin α * inner ℝ pl.1 e₂
    have heq_set : {u : ℝ | inner ℝ pl.1 (γ u) = pl.2} =
        {u : ℝ | (C - A) * u ^ 2 + (2 * B) * u + (C + A) = 0} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      have hden : 0 < 1 + u ^ 2 := by positivity
      have hval : inner ℝ pl.1 (γ u) - pl.2 =
          ((C - A) * u ^ 2 + (2 * B) * u + (C + A)) / (1 + u ^ 2) := by
        dsimp [γ, C, A, B]
        simp only [inner_add_right, real_inner_smul_right]
        field_simp [hden.ne']
        ring
      constructor
      · intro h
        have h0 : ((C - A) * u ^ 2 + (2 * B) * u + (C + A)) / (1 + u ^ 2) = 0 := by
          rw [← hval, h, sub_self]
        exact (div_eq_zero_iff.mp h0).resolve_right hden.ne'
      · intro h
        have h0 : inner ℝ pl.1 (γ u) - pl.2 = 0 := by rw [hval, h, zero_div]
        linarith
    rw [heq_set]
    apply quadratic_roots_finite
    by_contra hzero
    push Not at hzero
    have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    have hC0 : C = 0 := by linarith
    have h1 : inner ℝ pl.1 e₁ = 0 := (mul_eq_zero.mp hA0).resolve_left hsinα.ne'
    have h2 : inner ℝ pl.1 e₂ = 0 := (mul_eq_zero.mp hB0).resolve_left hsinα.ne'
    have h3 : Real.cos α * inner ℝ pl.1 p.1 = pl.2 := by dsimp [C] at hC0; linarith
    exact hα_good ⟨hα_mem, pl, hpl, h1, h2, h3⟩
  obtain ⟨u, _, hu_good⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff hbad_u).nonempty
  refine ⟨⟨γ u, hγ_norm u⟩, hγ_dist u, ?_⟩
  intro pl hpl heq
  exact hu_good ⟨pl, hpl, heq⟩

/-! ## Section 3: Inductive general-position perturbation -/

/-- Auxiliary: if `a, b, c : UnitSphere` satisfy `⟨a, b × c⟩ ≠ 0`, then
`(b - a) × (c - a) ≠ 0`. -/
private theorem cross_sub_ne_zero_of_triple {a b c : UnitSphere}
    (h : inner ℝ a.1 (sphericalCross b.1 c.1) ≠ 0) :
    sphericalCross (b.1 - a.1) (c.1 - a.1) ≠ 0 := by
  intro h0
  apply h
  have hinner : inner ℝ a.1 (sphericalCross (b.1 - a.1) (c.1 - a.1)) =
      inner ℝ a.1 (sphericalCross b.1 c.1) := by
    have hlin : sphericalCross (b.1 - a.1) (c.1 - a.1) =
        sphericalCross b.1 c.1 - sphericalCross b.1 a.1 - sphericalCross a.1 c.1 := by
      ext i; fin_cases i <;> simp [sphericalCross, cross_apply] <;> ring
    rw [hlin, inner_sub_right, inner_sub_right]
    have h1 : inner ℝ a.1 (sphericalCross b.1 a.1) = 0 := by
      simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm, dot_cross_self]
    have h2 : inner ℝ a.1 (sphericalCross a.1 c.1) = 0 := by
      simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm, dot_self_cross]
    rw [h1, h2]; ring
  rw [← hinner, h0, inner_zero_right]

/-- Auxiliary: if `q` is a `k`-point configuration in general position, we can append a
`(k + 1)`-th point within geodesic distance `δ` of any target `t` while preserving
general position. -/
private theorem extend_generalPosition {k : ℕ} (q : Fin k → UnitSphere)
    (hgp : InGeneralPosition q) (t : UnitSphere) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : UnitSphere, geoDist t x ≤ δ ∧
      InGeneralPosition (Fin.snoc q x) := by
  classical
  -- Build the finite set of forbidden affine planes:
  -- (1) ⟨q i, x⟩ = 1 and ⟨q i, x⟩ = -1  (forbids x = ± q i)
  let P1 : Finset (E3 × ℝ) :=
    Finset.univ.image (fun i : Fin k => ((q i).1, (1 : ℝ))) ∪
    Finset.univ.image (fun i : Fin k => ((q i).1, (-1 : ℝ)))
  -- (2) ⟨q i × q j, x⟩ = 0 for i ≠ j
  let P2 : Finset (E3 × ℝ) :=
    (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).image
      (fun p => (sphericalCross (q p.1).1 (q p.2).1, (0 : ℝ)))
  -- (3) ⟨(q j - q i) × (q l - q i), x⟩ = ⟨(q j - q i) × (q l - q i), q i⟩ for distinct i, j, l
  let P3 : Finset (E3 × ℝ) :=
    (Finset.univ.filter (fun p : Fin k × Fin k × Fin k =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2)).image
      (fun p =>
        let v := sphericalCross ((q p.2.1).1 - (q p.1).1) ((q p.2.2).1 - (q p.1).1)
        (v, inner ℝ v (q p.1).1))
  let planes : Finset (E3 × ℝ) := P1 ∪ P2 ∪ P3
  have hplanes : ∀ pl ∈ planes, pl.1 ≠ 0 := by
    intro pl hpl
    simp only [planes, P1, P2, P3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hpl
    rcases hpl with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨⟨i, j⟩, hij, rfl⟩) | ⟨⟨i, j, l⟩, ⟨hij, hjl, hil⟩, rfl⟩
    · intro h0; dsimp at h0; have := (q i).2; rw [h0, norm_zero] at this; norm_num at this
    · intro h0; dsimp at h0; have := (q i).2; rw [h0, norm_zero] at this; norm_num at this
    · exact hgp.cross_ne_zero hij
    · exact cross_sub_ne_zero_of_triple (hgp.triple_ne_zero hij hjl hil)
  obtain ⟨x, hx_dist, hx_avoid⟩ := exists_unitSphere_avoiding_planes t hδ planes hplanes
  have hx_ne_pm : ∀ i : Fin k, inner ℝ (q i).1 x.1 ≠ 1 ∧ inner ℝ (q i).1 x.1 ≠ -1 := by
    intro i
    constructor
    · exact hx_avoid ((q i).1, 1) (by
        simp only [planes, P1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; left; left; exact ⟨i, rfl⟩)
    · exact hx_avoid ((q i).1, -1) (by
        simp only [planes, P1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        left; left; right; exact ⟨i, rfl⟩)
  have hx_cross : ∀ i : Fin k, sphericalCross (q i).1 x.1 ≠ 0 := by
    intro i h0
    have hsq : inner ℝ (sphericalCross (q i).1 x.1) (sphericalCross (q i).1 x.1) = 0 := by
      rw [h0, inner_zero_left]
    have hcc : inner ℝ (sphericalCross (q i).1 x.1) (sphericalCross (q i).1 x.1) =
        inner ℝ (q i).1 (q i).1 * inner ℝ x.1 x.1 -
          inner ℝ (q i).1 x.1 * inner ℝ x.1 (q i).1 := by
      simp only [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        cross_dot_cross, dotProduct_comm]
    rw [hcc, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (q i).2, x.2,
      real_inner_comm x.1 (q i).1] at hsq
    have h1 : (inner ℝ (q i).1 x.1 - 1) * (inner ℝ (q i).1 x.1 + 1) = 0 := by
      have hc' : inner ℝ x.1 (q i).1 = inner ℝ (q i).1 x.1 := real_inner_comm _ _
      rw [hc'] at hsq; linarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact (hx_ne_pm i).1 (by linarith)
    · exact (hx_ne_pm i).2 (by linarith)
  have hx_triple : ∀ {i j : Fin k}, i ≠ j →
      inner ℝ (sphericalCross (q i).1 (q j).1) x.1 ≠ 0 := by
    intro i j hij
    exact hx_avoid (sphericalCross (q i).1 (q j).1, 0) (by
      simp only [planes, P2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      left; right; exact ⟨(i, j), hij, rfl⟩)
  have hx_noncop : ∀ {i j l : Fin k}, i ≠ j → j ≠ l → i ≠ l →
      inner ℝ (x.1 - (q i).1)
        (sphericalCross ((q j).1 - (q i).1) ((q l).1 - (q i).1)) ≠ 0 := by
    intro i j l hij hjl hil heq
    have hmem : (sphericalCross ((q j).1 - (q i).1) ((q l).1 - (q i).1),
        inner ℝ (sphericalCross ((q j).1 - (q i).1) ((q l).1 - (q i).1)) (q i).1) ∈ planes := by
      simp only [planes, P3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      right; exact ⟨(i, j, l), ⟨hij, hjl, hil⟩, rfl⟩
    apply hx_avoid _ hmem
    rw [real_inner_comm, inner_sub_right] at heq
    dsimp only
    linarith
  -- Helper: cyclic / antisymmetry of triple product and 4-point determinant
  have hcross_anti : ∀ u v : E3, sphericalCross u v = -sphericalCross v u := by
    intro u v; ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
  have htrip_cyc : ∀ u v w : E3, inner ℝ u (sphericalCross v w) = inner ℝ v (sphericalCross w u) := by
    intro u v w
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact triple_product_permutation (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)
  have hdet4_swap : ∀ a b c d : E3,
      inner ℝ (d - a) (sphericalCross (b - a) (c - a)) =
        -inner ℝ (c - a) (sphericalCross (b - a) (d - a)) := by
    intro a b c d
    rw [htrip_cyc, htrip_cyc, hcross_anti (d - a) (b - a), inner_neg_right, htrip_cyc]
  have hdet4_shift : ∀ a b c d : E3,
      inner ℝ (d - a) (sphericalCross (b - a) (c - a)) =
        -inner ℝ (a - d) (sphericalCross (b - d) (c - d)) := by
    intro a b c d
    simp [inner_E3, sphericalCross, cross_apply]
    ring
  refine ⟨x, hx_dist, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- injective
    intro a b hab
    by_cases ha : a = Fin.last k
    · subst ha
      by_cases hb : b = Fin.last k
      · exact hb.symm
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        exfalso
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        have h1 : inner ℝ (q b').1 x.1 = 1 := by
          rw [← hab, real_inner_self_eq_norm_sq, x.2]; norm_num
        exact (hx_ne_pm b').1 h1
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      by_cases hb : b = Fin.last k
      · subst hb
        exfalso
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        have h1 : inner ℝ (q a').1 x.1 = 1 := by
          rw [hab, real_inner_self_eq_norm_sq, x.2]; norm_num
        exact (hx_ne_pm a').1 h1
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        simp only [Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hgp.injective hab)
  · -- cross_ne_zero
    intro a b hab
    by_cases ha : a = Fin.last k
    · subst ha
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hab.symm
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hcross_anti]
      exact neg_ne_zero.mpr (hx_cross b')
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      by_cases hb : b = Fin.last k
      · subst hb
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact hx_cross a'
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        simp only [Fin.snoc_castSucc]
        exact hgp.cross_ne_zero (fun heq => hab (congrArg Fin.castSucc heq))
  · -- triple_ne_zero
    intro a b c hab hbc hac
    by_cases ha : a = Fin.last k
    · subst ha
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hab.symm
      obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hac.symm
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [real_inner_comm]
      exact hx_triple (fun heq => hbc (congrArg Fin.castSucc heq))
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      by_cases hb : b = Fin.last k
      · subst hb
        obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hbc.symm
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [htrip_cyc, real_inner_comm]
        exact hx_triple (fun heq => hac (congrArg Fin.castSucc heq.symm))
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        by_cases hc : c = Fin.last k
        · subst hc
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [htrip_cyc, htrip_cyc, real_inner_comm]
          exact hx_triple (fun heq => hab (congrArg Fin.castSucc heq))
        · obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hc
          simp only [Fin.snoc_castSucc]
          exact hgp.triple_ne_zero (fun heq => hab (congrArg Fin.castSucc heq))
            (fun heq => hbc (congrArg Fin.castSucc heq))
            (fun heq => hac (congrArg Fin.castSucc heq))
  · -- noncoplanar
    intro a b c d hab hac had hbc hbd hcd
    by_cases ha : a = Fin.last k
    · subst ha
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hab.symm
      obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hac.symm
      obtain ⟨d', rfl⟩ := Fin.exists_castSucc_eq.mpr had.symm
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hdet4_shift]
      exact neg_ne_zero.mpr (hx_noncop
        (fun h => hbd (congrArg Fin.castSucc h.symm))
        (fun h => hbc (congrArg Fin.castSucc h))
        (fun h => hcd (congrArg Fin.castSucc h.symm)))
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      by_cases hb : b = Fin.last k
      · subst hb
        obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hbc.symm
        obtain ⟨d', rfl⟩ := Fin.exists_castSucc_eq.mpr hbd.symm
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hsw : inner ℝ ((q d').1 - (q a').1)
            (sphericalCross (x.1 - (q a').1) ((q c').1 - (q a').1)) =
            -inner ℝ (x.1 - (q a').1)
              (sphericalCross ((q d').1 - (q a').1) ((q c').1 - (q a').1)) := by
          rw [htrip_cyc, htrip_cyc, hcross_anti ((q d').1 - (q a').1) (x.1 - (q a').1),
            inner_neg_right, htrip_cyc]
        rw [hsw]
        exact neg_ne_zero.mpr (hx_noncop
          (fun h => had (congrArg Fin.castSucc h))
          (fun h => hcd (congrArg Fin.castSucc h.symm))
          (fun h => hac (congrArg Fin.castSucc h)))
      · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        by_cases hc : c = Fin.last k
        · subst hc
          obtain ⟨d', rfl⟩ := Fin.exists_castSucc_eq.mpr hcd.symm
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [hdet4_swap]
          exact neg_ne_zero.mpr (hx_noncop
            (fun h => hab (congrArg Fin.castSucc h))
            (fun h => hbd (congrArg Fin.castSucc h))
            (fun h => had (congrArg Fin.castSucc h)))
        · obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.mpr hc
          by_cases hd : d = Fin.last k
          · subst hd
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact hx_noncop
              (fun h => hab (congrArg Fin.castSucc h))
              (fun h => hbc (congrArg Fin.castSucc h))
              (fun h => hac (congrArg Fin.castSucc h))
          · obtain ⟨d', rfl⟩ := Fin.exists_castSucc_eq.mpr hd
            simp only [Fin.snoc_castSucc]
            exact hgp.noncoplanar
              (fun h => hab (congrArg Fin.castSucc h))
              (fun h => hac (congrArg Fin.castSucc h))
              (fun h => had (congrArg Fin.castSucc h))
              (fun h => hbc (congrArg Fin.castSucc h))
              (fun h => hbd (congrArg Fin.castSucc h))
              (fun h => hcd (congrArg Fin.castSucc h))

/-- Every finite spherical configuration `p : Fin n → UnitSphere` can be perturbed within
any geodesic tolerance `δ > 0` to a configuration `q` in general position. -/
theorem exists_generalPosition_perturb {n : ℕ} (p : Fin n → UnitSphere) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → UnitSphere, (∀ i, geoDist (p i) (q i) ≤ δ) ∧ InGeneralPosition q := by
  induction n with
  | zero =>
    refine ⟨p, fun i => i.elim0, ⟨fun i => i.elim0, fun {i} => i.elim0, fun {i} => i.elim0, fun {i} => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨q₀, hdist₀, hgp₀⟩ := ih (fun i : Fin k => p i.castSucc)
    obtain ⟨x, hx_dist, hgp⟩ := extend_generalPosition q₀ hgp₀ (p (Fin.last k)) hδ
    refine ⟨Fin.snoc q₀ x, ?_, hgp⟩
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simpa using hx_dist
    · simpa using hdist₀ i'

/-! ## Section 4: Origin in interior of convex hull for acute coverings -/

/-- Elementary separation of a point from a nonempty compact convex set in `E3` via
the nearest point (no Hahn-Banach import required). -/
theorem exists_separating_vector_of_not_mem_compact_convex {K : Set E3}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hne : K.Nonempty)
    {y : E3} (hy : y ∉ K) :
    ∃ v : E3, v ≠ 0 ∧ ∀ x ∈ K, inner ℝ v x < inner ℝ v y := by
  have hcont : ContinuousOn (fun z : E3 => ‖z - y‖ ^ 2) K :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  obtain ⟨x₀, hx₀K, hmin⟩ := hcomp.exists_isMinOn hne hcont
  let v : E3 := y - x₀
  have hv_ne : v ≠ 0 := by
    intro h0
    have hyx : y = x₀ := sub_eq_zero.mp h0
    exact hy (hyx ▸ hx₀K)
  have hnv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  refine ⟨v, hv_ne, fun x hxK => ?_⟩
  have hle : inner ℝ v (x - x₀) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set d := x - x₀
    have hd_pos : 0 < ‖d‖ ^ 2 := by
      have hd_ne : d ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hpos; linarith
      exact sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    set t := min (1 : ℝ) (inner ℝ v d / ‖d‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hd_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le : t ≤ inner ℝ v d / ‖d‖ ^ 2 := min_le_right _ _
    have hmem : (1 - t) • x₀ + t • x ∈ K := hconv hx₀K hxK (by linarith) ht_pos.le (by ring)
    have hmin_le : ‖x₀ - y‖ ^ 2 ≤ ‖((1 - t) • x₀ + t • x) - y‖ ^ 2 := hmin hmem
    have hdiff : ((1 - t) • x₀ + t • x) - y = t • d - v := by
      dsimp [d, v]; module
    have hx0y : x₀ - y = -v := by dsimp [v]; module
    rw [hdiff, hx0y, norm_neg] at hmin_le
    rw [norm_sub_sq_real (t • d) v, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, mul_pow, real_inner_smul_left, real_inner_comm v d] at hmin_le
    have htd : t * ‖d‖ ^ 2 ≤ inner ℝ v d := (le_div_iff₀ hd_pos).mp ht_le
    nlinarith
  have hvy : inner ℝ v y - inner ℝ v x₀ = ‖v‖ ^ 2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have hvx : inner ℝ v x - inner ℝ v x₀ ≤ 0 := by
    rwa [← inner_sub_right]
  linarith

/-- If `q` is an acute spherical covering (`0 ≤ r < π / 2`), then the closed ball of radius
`cos r > 0` around the origin is contained in `convexHull ℝ (Set.range (fun i => (q i).1))`. -/
theorem closedBall_subset_convexHull_of_acute_covering {n : ℕ}
    (q : Fin n → UnitSphere) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    (hcov : IsCovering q r) :
    Metric.closedBall (0 : E3) (Real.cos r) ⊆
      convexHull ℝ (Set.range (fun i => (q i).1)) := by
  intro y hy
  by_contra hnot
  have hcomp : IsCompact (convexHull ℝ (Set.range (fun i => (q i).1))) :=
    (Set.finite_range (fun i => (q i).1)).isCompact_convexHull (𝕜 := ℝ)
  have hne : (convexHull ℝ (Set.range (fun i => (q i).1))).Nonempty := by
    obtain ⟨i, _⟩ := hcov (Classical.arbitrary UnitSphere)
    exact ⟨(q i).1, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
  obtain ⟨v, hv_ne, hv_sep⟩ := exists_separating_vector_of_not_mem_compact_convex
    (convex_convexHull ℝ _) hcomp hne hnot
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u_dir : UnitSphere := ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']⟩
  obtain ⟨i, hi⟩ := hcov u_dir
  change geoDist (q i) u_dir ≤ r at hi
  have hcos_le : Real.cos r ≤ inner ℝ (q i).1 u_dir.1 := by
    rw [← cos_geoDist]
    exact Real.antitoneOn_cos ⟨geoDist_nonneg _ _, geoDist_le_pi _ _⟩
      ⟨hr0, by linarith [Real.pi_pos]⟩ hi
  have hv_qi : ‖v‖ * Real.cos r ≤ inner ℝ v (q i).1 := by
    have h1 : inner ℝ (q i).1 u_dir.1 = ‖v‖⁻¹ * inner ℝ v (q i).1 := by
      dsimp [u_dir]
      rw [real_inner_smul_right, real_inner_comm]
    rw [h1] at hcos_le
    have hmul := mul_le_mul_of_nonneg_left hcos_le hnv.le
    rwa [← mul_assoc, mul_inv_cancel₀ hnv.ne', one_mul] at hmul
  have hy_norm : ‖y‖ ≤ Real.cos r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hcs : inner ℝ v y ≤ ‖v‖ * Real.cos r :=
    le_trans (real_inner_le_norm v y) (mul_le_mul_of_nonneg_left hy_norm hnv.le)
  have hfi : inner ℝ v (q i).1 < inner ℝ v y := hv_sep (q i).1 (subset_convexHull ℝ _ ⟨i, rfl⟩)
  linarith

/-- For any acute spherical covering (`0 ≤ r < π / 2`), the origin lies in the interior of
the convex hull of the centers. -/
theorem zero_mem_interior_convexHull_of_acute_covering {n : ℕ}
    (q : Fin n → UnitSphere) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    (hcov : IsCovering q r) :
    (0 : E3) ∈ interior (convexHull ℝ (Set.range (fun i => (q i).1))) := by
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  rw [mem_interior]
  refine ⟨Metric.ball 0 (Real.cos r), ?_, Metric.isOpen_ball, Metric.mem_ball_self hcos_pos⟩
  exact Metric.ball_subset_closedBall.trans
    (closedBall_subset_convexHull_of_acute_covering q hr0 hr hcov)

/-! ## Section 5: Main P3 theorem for `N = 9` at `43.9°` -/

/-- P3 main reduction: if 9 spherical caps of angular radius `≤ 43.9°` cover `S²`, then there
exists a 9-point configuration `q` in general position that covers `S²` with angular radius
`r' < arccos (67 / 93) < π / 2` and strictly contains the origin in the interior of its
convex hull. -/
theorem exists_generalPosition_covering_nine_lt_arccos
    (p : Fin 9 → UnitSphere) {r : ℝ} (hr : r ≤ (439 / 10 : ℝ) * Real.pi / 180)
    (hcov : IsCovering p r) :
    ∃ (q : Fin 9 → UnitSphere) (r' : ℝ),
      InGeneralPosition q ∧
      0 ≤ r' ∧ r' < Real.arccos (67 / 93) ∧
      IsCovering q r' ∧
      (0 : E3) ∈ interior (convexHull ℝ (Set.range (fun i => (q i).1))) := by
  have hlt : (439 / 10 : ℝ) * Real.pi / 180 < Real.arccos (67 / 93) := by
    have hdeg := arccos_67_div_93_gt_43_9_deg
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul : (439 / 10 : ℝ) * Real.pi < 180 * Real.arccos (67 / 93) := by
      have h1 : (439 / 10 : ℝ) < (180 * Real.arccos (67 / 93)) / Real.pi := by
        simpa [div_mul_eq_mul_div] using hdeg
      rwa [lt_div_iff₀ hpi] at h1
    linarith
  set r₀ := (439 / 10 : ℝ) * Real.pi / 180
  set δ := (Real.arccos (67 / 93) - r₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcov0 : IsCovering p r₀ := fun y => by
    obtain ⟨i, hi⟩ := hcov y
    change geoDist (p i) y ≤ r at hi
    exact ⟨i, le_trans hi hr⟩
  obtain ⟨q, hdist, hgp⟩ := exists_generalPosition_perturb p hδ
  have hcov' : IsCovering q (r₀ + δ) := isCovering_perturb hcov0 hdist
  have hr'_nonneg : 0 ≤ r₀ + δ := by dsimp [r₀]; positivity
  have hr'_lt : r₀ + δ < Real.arccos (67 / 93) := by dsimp [δ]; linarith
  have harccos_lt : Real.arccos (67 / 93) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hzero : (0 : E3) ∈ interior (convexHull ℝ (Set.range (fun i => (q i).1))) :=
    zero_mem_interior_convexHull_of_acute_covering q hr'_nonneg (lt_trans hr'_lt harccos_lt) hcov'
  exact ⟨q, r₀ + δ, hgp, hr'_nonneg, hr'_lt, hcov', hzero⟩

end Geodesy.Spherical
