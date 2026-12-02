import LeanGeodesy.Spherical.ConvexHullTriangulation
import LeanGeodesy.Spherical.InscribedTriangleGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Vertex interior angle sum and final unconditional lower bound for 9 caps (P6.2, P6.3, P7)

This module closes the remaining geometric bridge and the final unconditional lower bound:

- **P6.2**: For any general-position acute covering `q : Fin n → UnitSphere` and any vertex
  `v : Fin n`, the sum of the geometric interior angles at `v` of all canonical facets
  incident to `v` equals `2π` (`sum_vertexInteriorAngle_eq_two_pi`).
- **P6.3 & P7**: Assembling `SphericalInscribedTriangulation 9 (13 / 80)` via
  `SphericalInscribedTriangulation.mkOfAreaAndAngleSum` (P1),
  `exists_inscribed_central_angles` (P2), `exists_generalPosition_covering_nine_lt_arccos` (P3),
  `facet_support_and_height` (P5), `sum_surfaceAreaMeasure_facets_eq_four_pi` (P6.1), and
  `sum_vertexInteriorAngle_eq_two_pi` (P6.2), we apply `no_triangulation_nine_of_q_le` to obtain
  the unconditional lower bound `covering_nine_lower_43_9` (`r(9) ≥ 43.9°`).
-/

namespace Geodesy.Spherical

open Real Matrix WithLp InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace

/-! ## Section 1: Orthonormal tangent frame and tangent circle sectors -/

/-- Tangent direction at angle `θ` in an orthonormal tangent basis `(e₁, e₂)`. -/
noncomputable def tangentDir (e₁ e₂ : E3) (θ : ℝ) : E3 :=
  Real.cos θ • e₁ + Real.sin θ • e₂

/-- Open angular sector in `[0, 2π)` corresponding to the positively oriented spherical
triangle `(a, b, c)` at vertex `a` in the orthonormal tangent frame `(e₁, e₂)`. -/
def openTangentSector (a b c : UnitSphere) (e₁ e₂ : E3) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    0 < inner ℝ (tangentDir e₁ e₂ θ) (sphericalCross a.1 b.1) ∧
    0 < inner ℝ (tangentDir e₁ e₂ θ) (sphericalCross c.1 a.1)}

/-- Existence of a right-handed orthonormal tangent frame `(e₁, e₂)` at any `a : UnitSphere`. -/
private theorem exists_tangent_frame (a : UnitSphere) :
    ∃ e₁ e₂ : E3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ e₁ a.1 = 0 ∧ inner ℝ e₂ a.1 = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      sphericalCross a.1 e₁ = e₂ ∧ sphericalCross a.1 e₂ = -e₁ ∧
      sphericalCross e₁ e₂ = a.1 := by
  -- Pick a standard basis vector not parallel to a.1
  let b0 : E3 := vec3 1 0 0
  let b1 : E3 := vec3 0 1 0
  have hpick : ∃ b : E3, b - inner ℝ a.1 b • a.1 ≠ 0 := by
    by_cases h0 : b0 - inner ℝ a.1 b0 • a.1 ≠ 0
    · exact ⟨b0, h0⟩
    · push Not at h0
      refine ⟨b1, fun h1 => ?_⟩
      have ha0 : b0 = inner ℝ a.1 b0 • a.1 := sub_eq_zero.mp h0
      have ha1 : b1 = inner ℝ a.1 b1 • a.1 := sub_eq_zero.mp h1
      have hdot : inner ℝ b0 b1 = 0 := by
        simp [b0, b1, inner_E3, vec3]
      have hprod : inner ℝ a.1 b0 * inner ℝ a.1 b1 = 0 := by
        have h := congrArg (fun z => inner ℝ z b1) ha0
        rw [hdot, real_inner_smul_left] at h
        exact h.symm
      rcases mul_eq_zero.mp hprod with hz | hz
      · rw [hz, zero_smul] at ha0
        have : (b0 : Fin 3 → ℝ) 0 = 0 := congrArg (fun z : E3 => z 0) ha0
        simp [b0, vec3] at this
      · rw [hz, zero_smul] at ha1
        have : (b1 : Fin 3 → ℝ) 1 = 0 := congrArg (fun z : E3 => z 1) ha1
        simp [b1, vec3] at this
  obtain ⟨b, hb⟩ := hpick
  let v := b - inner ℝ a.1 b • a.1
  have hv_ne : v ≠ 0 := hb
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let e₁ : E3 := ‖v‖⁻¹ • v
  let e₂ : E3 := sphericalCross a.1 e₁
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm.ne']
  have he₁_a : inner ℝ e₁ a.1 = 0 := by
    dsimp [e₁, v]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, a.2, real_inner_comm]
    ring
  have ha_e₁ : inner ℝ a.1 e₁ = 0 := by rw [real_inner_comm]; exact he₁_a
  have hcl : ∀ u₁ u₂ u₃ : E3, sphericalCross (sphericalCross u₁ u₂) u₃ =
      inner ℝ u₁ u₃ • u₂ - inner ℝ u₂ u₃ • u₁ := by
    intro u₁ u₂ u₃; ext m; fin_cases m <;> simp [sphericalCross, cross_apply, inner_E3] <;> ring
  have hanti : ∀ u₁ u₂ : E3, sphericalCross u₁ u₂ = -sphericalCross u₂ u₁ := by
    intro u₁ u₂; ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : inner ℝ e₂ e₂ = 1 := by
      dsimp [e₂]
      have hcd : inner ℝ (sphericalCross a.1 e₁) (sphericalCross a.1 e₁) =
          inner ℝ a.1 a.1 * inner ℝ e₁ e₁ - inner ℝ a.1 e₁ * inner ℝ e₁ a.1 := by
        simp only [inner_E3, sphericalCross]
        simp [cross_apply]; ring
      rw [hcd, real_inner_self_eq_norm_sq a.1, real_inner_self_eq_norm_sq e₁,
        a.2, he₁_norm, ha_e₁, he₁_a]; norm_num
    rw [real_inner_self_eq_norm_sq] at hsq
    nlinarith [norm_nonneg e₂]
  have he₂_a : inner ℝ e₂ a.1 = 0 := by
    dsimp [e₂]; simp [sphericalCross, inner_E3, cross_apply]; ring
  have he₁_e₂ : inner ℝ e₁ e₂ = 0 := by
    dsimp [e₂]; simp [sphericalCross, inner_E3, cross_apply]; ring
  have hcross2 : sphericalCross a.1 e₂ = -e₁ := by
    dsimp [e₂]
    rw [hanti a.1 (sphericalCross a.1 e₁), hcl, real_inner_self_eq_norm_sq a.1, a.2, he₁_a]
    simp
  have hcross3 : sphericalCross e₁ e₂ = a.1 := by
    dsimp [e₂]
    rw [hanti e₁ (sphericalCross a.1 e₁), hcl, ha_e₁, real_inner_self_eq_norm_sq e₁, he₁_norm]
    simp
  exact ⟨e₁, e₂, he₁_norm, he₂_norm, he₁_a, he₂_a, he₁_e₂, rfl, hcross2, hcross3⟩

/-- Any vector `w : E3` orthogonal to `a.1` expands in the orthonormal tangent frame `(e₁, e₂)`. -/
private theorem tangent_decomp {a : UnitSphere} {e₁ e₂ : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (_he₁a : inner ℝ e₁ a.1 = 0) (_he₂a : inner ℝ e₂ a.1 = 0) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hcross3 : sphericalCross e₁ e₂ = a.1)
    {w : E3} (hw : inner ℝ w a.1 = 0) :
    w = inner ℝ w e₁ • e₁ + inner ℝ w e₂ • e₂ := by
  have hcr := cramer_triple_E3 e₁ e₂ a.1 w
  have hdet : inner ℝ e₁ (sphericalCross e₂ a.1) = 1 := by
    have h1 : inner ℝ e₁ (sphericalCross e₂ a.1) = inner ℝ a.1 (sphericalCross e₁ e₂) := by
      simp [sphericalCross, inner_E3, cross_apply]; ring
    rw [h1, hcross3, real_inner_self_eq_norm_sq, a.2]; norm_num
  have hc1 : sphericalCross e₂ a.1 = e₁ := by
    have hcl : ∀ u₁ u₂ u₃ : E3, sphericalCross (sphericalCross u₁ u₂) u₃ =
        inner ℝ u₁ u₃ • u₂ - inner ℝ u₂ u₃ • u₁ := by
      intro u₁ u₂ u₃; ext m; fin_cases m <;> simp [sphericalCross, cross_apply, inner_E3] <;> ring
    have hanti : sphericalCross e₂ a.1 = -sphericalCross a.1 e₂ := by
      ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
    rw [← hcross3]
    have h2 : sphericalCross e₂ (sphericalCross e₁ e₂) = -sphericalCross (sphericalCross e₁ e₂) e₂ := by
      ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
    rw [h2, hcl, he₁₂, real_inner_self_eq_norm_sq, he₂]; simp
  have hc2 : sphericalCross a.1 e₁ = e₂ := by
    have hcl : ∀ u₁ u₂ u₃ : E3, sphericalCross (sphericalCross u₁ u₂) u₃ =
        inner ℝ u₁ u₃ • u₂ - inner ℝ u₂ u₃ • u₁ := by
      intro u₁ u₂ u₃; ext m; fin_cases m <;> simp [sphericalCross, cross_apply, inner_E3] <;> ring
    rw [← hcross3, hcl, real_inner_self_eq_norm_sq, he₁, real_inner_comm e₁ e₂, he₁₂]; simp
  rw [hdet, one_smul, hc1, hc2, hcross3, hw, zero_smul, add_zero] at hcr
  exact hcr

/-- Unit-circle angle representation: if `x^2 + y^2 = 1`, there exists `α ∈ [0, 2π)` with
`cos α = x` and `sin α = y`. -/
private theorem exists_angle_Ico_two_pi {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Real.cos α = x ∧ Real.sin α = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsin_arccos : Real.sin (Real.arccos x) = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hsq : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, ⟨Real.arccos_nonneg x, lt_of_le_of_lt (Real.arccos_le_pi x) (by linarith [Real.pi_pos])⟩,
      Real.cos_arccos hx1 hx2, ?_⟩
    rw [hsin_arccos, hsq, abs_of_nonneg hy]
  · push Not at hy
    have harc_pos : 0 < Real.arccos x := by
      have hne : x ≠ 1 := by intro h; rw [h] at hxy; nlinarith
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos hx1 (lt_of_le_of_ne hx2 hne) le_rfl
    refine ⟨2 * Real.pi - Real.arccos x,
      ⟨by linarith [Real.arccos_le_pi x, Real.pi_pos], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_two_pi_sub, hsin_arccos, hsq, abs_of_neg hy, neg_neg]

/-- Characterization and 1D Lebesgue measure of `{θ ∈ [0, 2π) | sin(θ - α) > 0 ∧ sin(α + γ - θ) > 0}`
for `α ∈ [0, 2π)` and `γ ∈ (0, π)`. -/
private theorem volume_sin_sector {α γ : ℝ} (hα0 : 0 ≤ α) (hα2 : α < 2 * Real.pi)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    let S : Set ℝ := {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      0 < Real.sin (θ - α) ∧ 0 < Real.sin (α + γ - θ)}
    MeasurableSet S ∧ volume S = ENNReal.ofReal γ := by
  intro S
  by_cases hwrap : α + γ ≤ 2 * Real.pi
  · have hEq : S = Set.Ioo α (α + γ) := by
      ext θ
      simp only [S, Set.mem_Ico, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hθ0, hθ2⟩, hs1, hs2⟩
        constructor
        · by_contra hle
          push Not at hle
          by_cases hpi : θ - α < -Real.pi
          · -- Then α + γ - θ ∈ (π, 2π], so sin(α + γ - θ) ≤ 0
            have h1 : Real.pi < α + γ - θ := by linarith
            have h2 : α + γ - θ ≤ 2 * Real.pi := by linarith
            have hsin_np : Real.sin (α + γ - θ) ≤ 0 := by
              have h1 := Real.sin_sub_pi (α + γ - θ)
              have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α + γ - θ - Real.pi) (by linarith)
              linarith
            linarith
          · push Not at hpi
            have hsin_np : Real.sin (θ - α) ≤ 0 := by
              have h1 : Real.sin (-(θ - α)) = -Real.sin (θ - α) := Real.sin_neg _
              have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(θ - α)) (by linarith)
              linarith
            linarith
        · by_contra hge
          push Not at hge
          by_cases hpi : α + γ - θ < -Real.pi
          · have h1 : Real.pi < θ - α := by linarith
            have h2 : θ - α ≤ 2 * Real.pi := by linarith
            have hsin_np : Real.sin (θ - α) ≤ 0 := by
              have h1 := Real.sin_sub_pi (θ - α)
              have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ θ - α - Real.pi) (by linarith)
              linarith
            linarith
          · push Not at hpi
            have hsin_np : Real.sin (α + γ - θ) ≤ 0 := by
              have h1 : Real.sin (-(α + γ - θ)) = -Real.sin (α + γ - θ) := Real.sin_neg _
              have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(α + γ - θ)) (by linarith)
              linarith
            linarith
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by linarith, by linarith⟩,
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
    rw [hEq]
    refine ⟨measurableSet_Ioo, ?_⟩
    rw [Real.volume_Ioo]; congr 1; ring
  · push Not at hwrap
    have hEq : S = Set.Ioo α (2 * Real.pi) ∪ Set.Ico 0 (α + γ - 2 * Real.pi) := by
      ext θ
      simp only [S, Set.mem_Ico, Set.mem_Ioo, Set.mem_union]
      constructor
      · rintro ⟨⟨hθ0, hθ2⟩, hs1, hs2⟩
        by_contra hnot
        push Not at hnot
        have hlo : α + γ - 2 * Real.pi ≤ θ := hnot.2 hθ0
        have hhi : θ ≤ α := by
          by_contra hgt; push Not at hgt
          exact absurd hθ2 (not_lt.mpr (hnot.1 hgt))
        by_cases hpi : θ - α < -Real.pi
        · have h1 : Real.pi < α + γ - θ := by linarith
          have h2 : α + γ - θ ≤ 2 * Real.pi := by linarith
          have hsin_np : Real.sin (α + γ - θ) ≤ 0 := by
            have h1 := Real.sin_sub_pi (α + γ - θ)
            have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ α + γ - θ - Real.pi) (by linarith)
            linarith
          linarith
        · push Not at hpi
          have hsin_np : Real.sin (θ - α) ≤ 0 := by
            have h1 : Real.sin (-(θ - α)) = -Real.sin (θ - α) := Real.sin_neg _
            have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(θ - α)) (by linarith)
            linarith
          linarith
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨⟨by linarith, h2⟩,
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
        · refine ⟨⟨h1, by linarith⟩, ?_, ?_⟩
          · rw [show θ - α = (θ - α + 2 * Real.pi) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          · rw [show α + γ - θ = (α + γ - θ - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [hEq]
    have hdisj : Disjoint (Set.Ioo α (2 * Real.pi)) (Set.Ico 0 (α + γ - 2 * Real.pi)) := by
      rw [Set.disjoint_left]
      intro θ h1 h2
      have hlt : α + γ - 2 * Real.pi < α := by linarith
      linarith [h1.1, h2.2]
    refine ⟨measurableSet_Ioo.union measurableSet_Ico, ?_⟩
    rw [MeasureTheory.measure_union hdisj measurableSet_Ico, Real.volume_Ioo, Real.volume_Ico,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

set_option maxHeartbeats 400000 in
/-- Key Lemma 1: For any positively oriented spherical triangle `(a, b, c)` and right-handed
orthonormal tangent frame `(e₁, e₂)` at `a`, `openTangentSector a b c e₁ e₂` is measurable and
has 1D Lebesgue measure equal to `sphericalInteriorAngle a b c`. -/
private theorem volume_openTangentSector (a b c : UnitSphere)
    (hpos : IsPositiveSphericalTriangle a b c) {e₁ e₂ : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁a : inner ℝ e₁ a.1 = 0) (he₂a : inner ℝ e₂ a.1 = 0) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hcross1 : sphericalCross a.1 e₁ = e₂) (hcross2 : sphericalCross a.1 e₂ = -e₁)
    (hcross3 : sphericalCross e₁ e₂ = a.1) :
    MeasurableSet (openTangentSector a b c e₁ e₂) ∧
      volume (openTangentSector a b c e₁ e₂) = ENNReal.ofReal (sphericalInteriorAngle a b c) := by
  let tb := sphericalTangent a b
  let tc := sphericalTangent a c
  have htb_orth : inner ℝ tb a.1 = 0 := by
    dsimp [tb, sphericalTangent]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, a.2, real_inner_comm]; ring
  have htc_orth : inner ℝ tc a.1 = 0 := by
    dsimp [tc, sphericalTangent]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, a.2, real_inner_comm]; ring
  have hcross_tb : sphericalCross a.1 tb = sphericalCross a.1 b.1 := by
    dsimp [tb, sphericalTangent]; ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
  have hcross_tc : sphericalCross a.1 tc = sphericalCross a.1 c.1 := by
    dsimp [tc, sphericalTangent]; ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
  have htb_ne : tb ≠ 0 := by
    intro h0; apply hpos.2.1; rw [← hcross_tb, h0]
    ext m; fin_cases m <;> simp [sphericalCross, cross_apply]
  have htc_ne : tc ≠ 0 := by
    intro h0; apply hpos.2.2.2
    have h1 : sphericalCross c.1 a.1 = -sphericalCross a.1 c.1 := by
      ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
    rw [h1, ← hcross_tc, h0]
    ext m; fin_cases m <;> simp [sphericalCross, cross_apply]
  have hntb : 0 < ‖tb‖ := norm_pos_iff.mpr htb_ne
  have hntc : 0 < ‖tc‖ := norm_pos_iff.mpr htc_ne
  let ub : E3 := ‖tb‖⁻¹ • tb
  let uc : E3 := ‖tc‖⁻¹ • tc
  have hub_norm : ‖ub‖ = 1 := by
    dsimp [ub]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hntb.ne']
  have huc_norm : ‖uc‖ = 1 := by
    dsimp [uc]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hntc.ne']
  have hub_orth : inner ℝ ub a.1 = 0 := by
    dsimp [ub]; rw [real_inner_smul_left, htb_orth, mul_zero]
  have huc_orth : inner ℝ uc a.1 = 0 := by
    dsimp [uc]; rw [real_inner_smul_left, htc_orth, mul_zero]
  have hub_dec := tangent_decomp he₁ he₂ he₁a he₂a he₁₂ hcross3 hub_orth
  have huc_dec := tangent_decomp he₁ he₂ he₁a he₂a he₁₂ hcross3 huc_orth
  set xb := inner ℝ ub e₁
  set yb := inner ℝ ub e₂
  set xc := inner ℝ uc e₁
  set yc := inner ℝ uc e₂
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁₂
  have hsq_b : xb ^ 2 + yb ^ 2 = 1 := by
    have h1 : inner ℝ ub ub = 1 := by rw [real_inner_self_eq_norm_sq, hub_norm]; norm_num
    conv_lhs at h1 => rw [hub_dec]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h1
    rw [real_inner_self_eq_norm_sq e₁, real_inner_self_eq_norm_sq e₂, he₁, he₂, he₁₂, he₂₁] at h1
    nlinarith
  have hsq_c : xc ^ 2 + yc ^ 2 = 1 := by
    have h1 : inner ℝ uc uc = 1 := by rw [real_inner_self_eq_norm_sq, huc_norm]; norm_num
    conv_lhs at h1 => rw [huc_dec]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h1
    rw [real_inner_self_eq_norm_sq e₁, real_inner_self_eq_norm_sq e₂, he₁, he₂, he₁₂, he₂₁] at h1
    nlinarith
  -- Angle α ∈ [0, 2π) for ub
  obtain ⟨α, ⟨hα0, hα2⟩, hcosα, hsinα⟩ := exists_angle_Ico_two_pi hsq_b
  -- Interior angle γ = sphericalInteriorAngle a b c
  set γ := sphericalInteriorAngle a b c
  have hcosγ : Real.cos γ = xb * xc + yb * yc := by
    have h1 : Real.cos γ = inner ℝ ub uc := by
      dsimp [γ, sphericalInteriorAngle, InnerProductGeometry.angle, ub, uc]
      rw [real_inner_smul_left, real_inner_smul_right]
      have hle : |inner ℝ tb tc / (‖tb‖ * ‖tc‖)| ≤ 1 := by
        rw [abs_div, abs_of_pos (mul_pos hntb hntc), div_le_one (mul_pos hntb hntc)]
        exact abs_real_inner_le_norm tb tc
      rw [Real.cos_arccos (neg_le_of_abs_le hle) (le_of_abs_le hle)]
      ring
    rw [h1]
    conv_lhs => rw [hub_dec, huc_dec]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁, he₂, real_inner_comm e₁ e₂, he₁₂]
    ring
  have hdet_pos : 0 < xb * yc - yb * xc := by
    have h1 : inner ℝ a.1 (sphericalCross ub uc) = xb * yc - yb * xc := by
      rw [hub_dec, huc_dec]
      have hcross_lin : sphericalCross (xb • e₁ + yb • e₂) (xc • e₁ + yc • e₂) =
          (xb * yc - yb * xc) • a.1 := by
        rw [← hcross3]
        ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
      rw [hcross_lin, real_inner_smul_right, real_inner_self_eq_norm_sq, a.2]; ring
    rw [← h1]
    have h2 : inner ℝ a.1 (sphericalCross ub uc) =
        inner ℝ a.1 (sphericalCross a.1 (sphericalCross a.1 b.1)) * 0 +
          inner ℝ a.1 (sphericalCross b.1 c.1) / (‖tb‖ * ‖tc‖) := by
      rw [mul_zero, zero_add]
      have h3 : inner ℝ a.1 (sphericalCross tb tc) = inner ℝ a.1 (sphericalCross b.1 c.1) := by
        dsimp [tb, tc, sphericalTangent]
        simp [sphericalCross, inner_E3, cross_apply]; ring
      have h4 : sphericalCross ub uc = (‖tb‖ * ‖tc‖)⁻¹ • sphericalCross tb tc := by
        dsimp [ub, uc]; ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
      rw [h4, real_inner_smul_right, h3, div_eq_inv_mul]
    rw [h2, mul_zero, zero_add]
    exact div_pos hpos.1 (mul_pos hntb hntc)
  have hsinγ : Real.sin γ = xb * yc - yb * xc := by
    have hsq : Real.sin γ ^ 2 = (xb * yc - yb * xc) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq γ
      rw [hcosγ] at hsc
      nlinarith [hsq_b, hsq_c]
    have hsin_nn : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
    nlinarith
  have hγ0 : 0 < γ := by
    by_contra hle; push Not at hle
    have h0 : γ = 0 := le_antisymm hle (InnerProductGeometry.angle_nonneg _ _)
    rw [h0, Real.sin_zero] at hsinγ; linarith
  have hγπ : γ < Real.pi := by
    by_contra hge; push Not at hge
    have hπ : γ = Real.pi := le_antisymm (InnerProductGeometry.angle_le_pi _ _) hge
    rw [hπ, Real.sin_pi] at hsinγ; linarith
  have hcos_ag : Real.cos (α + γ) = xc := by
    rw [Real.cos_add, hcosα, hsinα, hcosγ, hsinγ]
    linear_combination xc * hsq_b
  have hsin_ag : Real.sin (α + γ) = yc := by
    rw [Real.sin_add, hcosα, hsinα, hcosγ, hsinγ]
    linear_combination yc * hsq_b
  -- Now show openTangentSector = {θ ∈ [0, 2π) | sin(θ - α) > 0 ∧ sin(α + γ - θ) > 0}!
  have hsector_eq : openTangentSector a b c e₁ e₂ =
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        0 < Real.sin (θ - α) ∧ 0 < Real.sin (α + γ - θ)} := by
    ext θ
    simp only [openTangentSector, Set.mem_sep_iff]
    have h1 : inner ℝ (tangentDir e₁ e₂ θ) (sphericalCross a.1 b.1) =
        ‖tb‖ * Real.sin (θ - α) := by
      have htb_eq : tb = ‖tb‖ • ub := by
        symm; dsimp [ub]; rw [smul_smul, mul_inv_cancel₀ hntb.ne', one_smul]
      conv_lhs => rw [← hcross_tb, htb_eq]
      have hsc : sphericalCross a.1 (‖tb‖ • ub) = ‖tb‖ • (-yb • e₁ + xb • e₂) := by
        rw [hub_dec]
        have hlin : sphericalCross a.1 (‖tb‖ • (xb • e₁ + yb • e₂)) =
            (‖tb‖ * xb) • sphericalCross a.1 e₁ + (‖tb‖ * yb) • sphericalCross a.1 e₂ := by
          ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
        rw [hlin, hcross1, hcross2]
        ext m; fin_cases m <;> simp <;> ring
      rw [hsc, real_inner_smul_right]
      dsimp [tangentDir]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq e₁, real_inner_self_eq_norm_sq e₂, he₁, he₂, he₁₂, he₂₁]
      rw [Real.sin_sub, hcosα, hsinα]; ring
    have h2 : inner ℝ (tangentDir e₁ e₂ θ) (sphericalCross c.1 a.1) =
        ‖tc‖ * Real.sin (α + γ - θ) := by
      have hanti : sphericalCross c.1 a.1 = -sphericalCross a.1 c.1 := by
        ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
      have htc_eq : tc = ‖tc‖ • uc := by
        symm; dsimp [uc]; rw [smul_smul, mul_inv_cancel₀ hntc.ne', one_smul]
      conv_lhs => rw [hanti, ← hcross_tc, htc_eq]
      have hsc : -(sphericalCross a.1 (‖tc‖ • uc)) = ‖tc‖ • (yc • e₁ - xc • e₂) := by
        rw [huc_dec]
        have hlin : sphericalCross a.1 (‖tc‖ • (xc • e₁ + yc • e₂)) =
            (‖tc‖ * xc) • sphericalCross a.1 e₁ + (‖tc‖ * yc) • sphericalCross a.1 e₂ := by
          ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
        rw [hlin, hcross1, hcross2]
        ext m; fin_cases m <;> simp <;> ring
      rw [hsc, real_inner_smul_right]
      dsimp [tangentDir]
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq e₁, real_inner_self_eq_norm_sq e₂, he₁, he₂, he₁₂, he₂₁]
      rw [Real.sin_sub, hcos_ag, hsin_ag]; ring
    rw [h1, h2, mul_pos_iff_of_pos_left hntb, mul_pos_iff_of_pos_left hntc]
  rw [hsector_eq]
  exact volume_sin_sector hα0 hα2 hγ0 hγπ

/-! ## Section 2: Cyclic facet vertex rotation and sector partition (P6.2) -/

/-- For a facet `f` containing vertex `v`, the cyclic open tangent sector at `v`;
empty if `v` is not a vertex of `f`. -/
def facetSectorAt {n : ℕ} (q : Fin n → UnitSphere) (v : Fin n) (e₁ e₂ : E3)
    (f : Fin n × Fin n × Fin n) : Set ℝ :=
  if f.1 = v then openTangentSector (q f.1) (q f.2.1) (q f.2.2) e₁ e₂
  else if f.2.1 = v then openTangentSector (q f.2.1) (q f.2.2) (q f.1) e₁ e₂
  else if f.2.2 = v then openTangentSector (q f.2.2) (q f.1) (q f.2.1) e₁ e₂
  else ∅

/-- Geometric interior angle of facet `f` at vertex `v` (`0` if `v ∉ f`). -/
noncomputable def facetAngleAt {n : ℕ} (q : Fin n → UnitSphere) (v : Fin n)
    (f : Fin n × Fin n × Fin n) : ℝ :=
  if f.1 = v then vertexInteriorAngleA (q f.1) (q f.2.1) (q f.2.2)
  else if f.2.1 = v then vertexInteriorAngleB (q f.1) (q f.2.1) (q f.2.2)
  else if f.2.2 = v then vertexInteriorAngleC (q f.1) (q f.2.1) (q f.2.2)
  else 0

/-- Perturbed spherical point `normalize(a + ε • w)` for `w ⊥ a`, `‖w‖ = 1`, `ε > 0`. -/
private noncomputable def perturbSphere (a : UnitSphere) (w : E3) (hw : ‖w‖ = 1)
    (hwa : inner ℝ w a.1 = 0) (ε : ℝ) : UnitSphere :=
  normalizeUnitSphere (a.1 + ε • w) (by
    intro h0
    have hsq : inner ℝ (a.1 + ε • w) (a.1 + ε • w) = 0 := by rw [h0, inner_zero_left]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, a.2, hw,
      real_inner_comm w a.1, hwa] at hsq
    nlinarith [sq_nonneg ε])

/-- A positively oriented triple remains positively oriented under cyclic permutation. -/
private theorem isPositive_cyclic {a b c : UnitSphere} (hpos : IsPositiveSphericalTriangle a b c) :
    IsPositiveSphericalTriangle b c a := by
  have hcyc : inner ℝ b.1 (sphericalCross c.1 a.1) = inner ℝ a.1 (sphericalCross b.1 c.1) := by
    simp [sphericalCross, inner_E3, cross_apply]; ring
  exact ⟨by rw [hcyc]; exact hpos.1, hpos.2.2.1, hpos.2.2.2, hpos.2.1⟩

/-- Membership in `openVertexSphericalTriangle` is preserved under cyclic vertex permutation. -/
private theorem mem_openTri_cyclic {a b c x : UnitSphere}
    (hpos : IsPositiveSphericalTriangle a b c) :
    x ∈ openVertexSphericalTriangle a b c hpos ↔
      x ∈ openVertexSphericalTriangle b c a (isPositive_cyclic hpos) := by
  rw [mem_openVertexSphericalTriangle_iff, mem_openVertexSphericalTriangle_iff]
  tauto

/-- Bad angles in `[0, 2π)` where `tangentDir e₁ e₂ θ` is orthogonal to `q v × q j` for some `j ≠ v`. -/
private def badTangentAngles {n : ℕ} (q : Fin n → UnitSphere) (v : Fin n) (e₁ e₂ : E3) : Set ℝ :=
  ⋃ (j : Fin n), ⋃ (_ : j ≠ v),
    {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      inner ℝ (tangentDir e₁ e₂ θ) (sphericalCross (q v).1 (q j).1) = 0}

/-- `badTangentAngles` is finite (hence has 1D Lebesgue measure zero). -/
private theorem volume_badTangentAngles_zero {n : ℕ} {q : Fin n → UnitSphere}
    (hgp : InGeneralPosition q) (v : Fin n) {e₁ e₂ : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁a : inner ℝ e₁ (q v).1 = 0) (he₂a : inner ℝ e₂ (q v).1 = 0) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hcross3 : sphericalCross e₁ e₂ = (q v).1) :
    volume (badTangentAngles q v e₁ e₂) = 0 := by
  unfold badTangentAngles
  rw [MeasureTheory.measure_iUnion_null_iff]; intro j
  rw [MeasureTheory.measure_iUnion_null_iff]; intro hjv
  let c := sphericalCross (q v).1 (q j).1
  have hc_ne : c ≠ 0 := hgp.cross_ne_zero hjv.symm
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hc_orth : inner ℝ c (q v).1 = 0 := by
    dsimp [c]; simp [sphericalCross, inner_E3, cross_apply]; ring
  let uc := ‖c‖⁻¹ • c
  have huc_norm : ‖uc‖ = 1 := by
    dsimp [uc]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnc.ne']
  have huc_orth : inner ℝ uc (q v).1 = 0 := by
    dsimp [uc]; rw [real_inner_smul_left, hc_orth, mul_zero]
  have huc_dec := tangent_decomp he₁ he₂ he₁a he₂a he₁₂ hcross3 huc_orth
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁₂
  have hsq : inner ℝ uc e₁ ^ 2 + inner ℝ uc e₂ ^ 2 = 1 := by
    have h1 : inner ℝ uc uc = 1 := by rw [real_inner_self_eq_norm_sq, huc_norm]; norm_num
    conv_lhs at h1 => rw [huc_dec]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h1
    rw [real_inner_self_eq_norm_sq e₁, real_inner_self_eq_norm_sq e₂, he₁, he₂, he₁₂, he₂₁] at h1
    nlinarith
  obtain ⟨β, ⟨hβ0, hβ2⟩, hcosβ, hsinβ⟩ := exists_angle_Ico_two_pi hsq
  have hsub : {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | inner ℝ (tangentDir e₁ e₂ θ) c = 0} ⊆
      ⋃ (k ∈ (Finset.Icc (-3 : ℤ) 3 : Finset ℤ)), {β + (2 * (k : ℝ) + 1) * (Real.pi / 2)} := by
    intro θ ⟨⟨hθ0, hθ2⟩, hzero⟩
    have hcos_zero : Real.cos (θ - β) = 0 := by
      have hc_eq : c = ‖c‖ • uc := by dsimp [uc]; rw [smul_smul, mul_inv_cancel₀ hnc.ne', one_smul]
      rw [hc_eq, real_inner_smul_right, huc_dec] at hzero
      have hmul0 : inner ℝ (tangentDir e₁ e₂ θ) (inner ℝ uc e₁ • e₁ + inner ℝ uc e₂ • e₂) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hnc.ne'
      dsimp [tangentDir] at hmul0
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, he₂₁] at hmul0
      rw [Real.cos_sub, hcosβ, hsinβ]
      linarith
    rw [Real.cos_eq_zero_iff] at hcos_zero
    obtain ⟨k, hk⟩ := hcos_zero
    have hk_lo : (-3 : ℤ) ≤ k := by
      by_contra hlt; push Not at hlt
      have hk_r : (k : ℝ) ≤ -4 := by exact_mod_cast (show k ≤ -4 by omega)
      nlinarith [Real.pi_pos]
    have hk_hi : k ≤ 3 := by
      by_contra hgt; push Not at hgt
      have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      nlinarith [Real.pi_pos]
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_⟩⟩
    simp only [Set.mem_singleton_iff]
    linarith
  have hfin : (⋃ (k ∈ (Finset.Icc (-3 : ℤ) 3 : Finset ℤ)),
      ({β + (2 * (k : ℝ) + 1) * (Real.pi / 2)} : Set ℝ)).Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ => Set.finite_singleton _
  exact MeasureTheory.measure_mono_null hsub (hfin.measure_zero volume)

set_option maxHeartbeats 400000 in
/-- P6.2: For any general-position acute covering `q` and any vertex `v : Fin n`,
the sum of the geometric interior angles of all canonical facets incident to `v` equals `2π`. -/
theorem sum_vertexInteriorAngle_eq_two_pi {n : ℕ} {q : Fin n → UnitSphere}
    (hgp : InGeneralPosition q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2)
    (hcov : IsCovering q r) (v : Fin n) :
    ∑ f : {f // f ∈ facets q}, facetAngleAt q v f.1 = 2 * Real.pi := by
  obtain ⟨e₁, e₂, he₁, he₂, he₁a, he₂a, he₁₂, hcross1, hcross2, hcross3⟩ :=
    exists_tangent_frame (q v)
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁₂
  have hdir_norm : ∀ θ : ℝ, ‖tangentDir e₁ e₂ θ‖ = 1 := by
    intro θ
    have hsq : inner ℝ (tangentDir e₁ e₂ θ) (tangentDir e₁ e₂ θ) = 1 := by
      dsimp [tangentDir]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq e₁, real_inner_self_eq_norm_sq e₂, he₁, he₂, he₁₂, he₂₁]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [real_inner_self_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (tangentDir e₁ e₂ θ)]
  have hdir_orth : ∀ θ : ℝ, inner ℝ (tangentDir e₁ e₂ θ) (q v).1 = 0 := by
    intro θ
    dsimp [tangentDir]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he₁a, he₂a]; ring
  let sec : {f // f ∈ facets q} → Set ℝ := fun f => facetSectorAt q v e₁ e₂ f.1
  -- 1. Measurability and measure of each sector = ENNReal.ofReal (facetAngleAt q v f.1)
  have hsec_vol : ∀ f : {f // f ∈ facets q},
      MeasurableSet (sec f) ∧ volume (sec f) = ENNReal.ofReal (facetAngleAt q v f.1) := by
    intro ⟨f, hf_mem⟩
    have hf : IsFacet q f := (mem_facets_iff q f).mp hf_mem
    have hpos := facet_isPositive hgp hf
    dsimp only [sec, facetSectorAt, facetAngleAt]
    split_ifs with h1 h2 h3
    · subst h1
      exact volume_openTangentSector (q f.1) (q f.2.1) (q f.2.2) hpos
        he₁ he₂ he₁a he₂a he₁₂ hcross1 hcross2 hcross3
    · subst h2
      exact volume_openTangentSector (q f.2.1) (q f.2.2) (q f.1) (isPositive_cyclic hpos)
        he₁ he₂ he₁a he₂a he₁₂ hcross1 hcross2 hcross3
    · subst h3
      exact volume_openTangentSector (q f.2.2) (q f.1) (q f.2.1)
        (isPositive_cyclic (isPositive_cyclic hpos))
        he₁ he₂ he₁a he₂a he₁₂ hcross1 hcross2 hcross3
    · exact ⟨MeasurableSet.empty, by simp⟩
  -- Helper: if θ ∈ sec f, then for all sufficiently small ε > 0, perturbSphere ∈ openTri f
  have hsec_to_tri : ∀ (f : {f // f ∈ facets q}) (θ : ℝ), θ ∈ sec f →
      ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        perturbSphere (q v) (tangentDir e₁ e₂ θ) (hdir_norm θ) (hdir_orth θ) ε ∈
          openVertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
            (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2)) := by
    intro ⟨f, hf_mem⟩ θ hθ
    have hf : IsFacet q f := (mem_facets_iff q f).mp hf_mem
    have hpos := facet_isPositive hgp hf
    -- General helper for any cyclic permutation (a, b, c) with a = q v
    have hstep : ∀ (b c : UnitSphere) (hp : IsPositiveSphericalTriangle (q v) b c),
        θ ∈ openTangentSector (q v) b c e₁ e₂ →
        ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
          perturbSphere (q v) (tangentDir e₁ e₂ θ) (hdir_norm θ) (hdir_orth θ) ε ∈
            openVertexSphericalTriangle (q v) b c hp := by
      intro b c hp hθ'
      set w := tangentDir e₁ e₂ θ
      have hΔ : 0 < inner ℝ (q v).1 (sphericalCross b.1 c.1) := hp.1
      set M := |inner ℝ w (sphericalCross b.1 c.1)| + 1
      have hM : 0 < M := by positivity
      refine ⟨inner ℝ (q v).1 (sphericalCross b.1 c.1) / M, div_pos hΔ hM, fun ε hε0 hεδ => ?_⟩
      rw [mem_openVertexSphericalTriangle_iff]
      have hnorm_pos : 0 < ‖(q v).1 + ε • w‖ := by
        have hsq : inner ℝ ((q v).1 + ε • w) ((q v).1 + ε • w) = 1 + ε ^ 2 := by
          rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (q v).2, hdir_norm θ,
            real_inner_comm w (q v).1, hdir_orth θ]
          ring
        rw [real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg ((q v).1 + ε • w), sq_nonneg ε]
      have hin : ∀ z : E3, inner ℝ (perturbSphere (q v) w (hdir_norm θ) (hdir_orth θ) ε).1 z =
          ‖(q v).1 + ε • w‖⁻¹ * (inner ℝ (q v).1 z + ε * inner ℝ w z) := by
        intro z
        simp only [perturbSphere, normalizeUnitSphere, real_inner_smul_left, inner_add_left]
      have hz1 : inner ℝ (q v).1 (sphericalCross (q v).1 b.1) = 0 := by
        simp [sphericalCross, inner_E3, cross_apply]; ring
      have hz2 : inner ℝ (q v).1 (sphericalCross c.1 (q v).1) = 0 := by
        simp [sphericalCross, inner_E3, cross_apply]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hin, hz1, zero_add]; exact mul_pos (inv_pos.mpr hnorm_pos) (mul_pos hε0 hθ'.2.1)
      · rw [hin]
        apply mul_pos (inv_pos.mpr hnorm_pos)
        have hεM : ε * |inner ℝ w (sphericalCross b.1 c.1)| <
            inner ℝ (q v).1 (sphericalCross b.1 c.1) := by
          have h1 : ε * M < inner ℝ (q v).1 (sphericalCross b.1 c.1) :=
            (lt_div_iff₀ hM).mp hεδ
          dsimp [M] at h1; nlinarith
        linarith [neg_abs_le (inner ℝ w (sphericalCross b.1 c.1)),
          mul_le_mul_of_nonneg_left (neg_abs_le (inner ℝ w (sphericalCross b.1 c.1))) hε0.le]
      · rw [hin, hz2, zero_add]; exact mul_pos (inv_pos.mpr hnorm_pos) (mul_pos hε0 hθ'.2.2)
    dsimp only [sec, facetSectorAt] at hθ
    split_ifs at hθ with h1 h2 h3
    · subst h1; exact hstep (q f.2.1) (q f.2.2) hpos hθ
    · subst h2
      obtain ⟨δ, hδ, h⟩ := hstep (q f.2.2) (q f.1) (isPositive_cyclic hpos) hθ
      exact ⟨δ, hδ, fun ε hε0 hεδ => (mem_openTri_cyclic hpos).mpr (h ε hε0 hεδ)⟩
    · subst h3
      obtain ⟨δ, hδ, h⟩ := hstep (q f.1) (q f.2.1) (isPositive_cyclic (isPositive_cyclic hpos)) hθ
      exact ⟨δ, hδ, fun ε hε0 hεδ =>
        (mem_openTri_cyclic hpos).mpr ((mem_openTri_cyclic (isPositive_cyclic hpos)).mpr (h ε hε0 hεδ))⟩
    · exact absurd hθ (Set.notMem_empty θ)
  -- 2. Pairwise disjointness of sectors
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {f // f ∈ facets q}) sec := by
    intro f₁ _ f₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro θ hθ₁ hθ₂
    obtain ⟨δ₁, hδ₁, h1⟩ := hsec_to_tri f₁ θ hθ₁
    obtain ⟨δ₂, hδ₂, h2⟩ := hsec_to_tri f₂ θ hθ₂
    let ε := min δ₁ δ₂ / 2
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < δ₁ := by dsimp [ε]; linarith [min_le_left δ₁ δ₂]
    have hε2 : ε < δ₂ := by dsimp [ε]; linarith [min_le_right δ₁ δ₂]
    apply hne
    apply Subtype.ext
    exact facet_unique_of_common_open_point hgp hr0 hr hcov
      ((mem_facets_iff q f₁.1).mp f₁.2) ((mem_facets_iff q f₂.1).mp f₂.2)
      (h1 ε hε0 hε1) (h2 ε hε0 hε2)
  -- 3. Almost-everywhere covering of [0, 2π) outside badTangentAngles
  have hcov_Ico : Set.Ico (0 : ℝ) (2 * Real.pi) ⊆
      (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f) ∪ badTangentAngles q v e₁ e₂ := by
    intro θ hθ_Ico
    by_cases hbad : θ ∈ badTangentAngles q v e₁ e₂
    · exact Or.inr hbad
    · left
      set w := tangentDir e₁ e₂ θ
      -- For sufficiently small ε > 0, perturbSphere (q v) w ε ∉ edgeGreatCircles q!
      have hnot_gc : ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
          perturbSphere (q v) w (hdir_norm θ) (hdir_orth θ) ε ∉ edgeGreatCircles q := by
        -- For each pair (j, k) with j ≠ k and j ≠ v, k ≠ v, ⟨q v, q j × q k⟩ ≠ 0
        -- Pick δ = min over all such pairs of |⟨q v, q j × q k⟩| / (|⟨w, q j × q k⟩| + 1)
        let pairs : Finset (Fin n × Fin n) :=
          Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)
        let bound : Fin n × Fin n → ℝ := fun p =>
          |inner ℝ (q v).1 (sphericalCross (q p.1).1 (q p.2).1)| /
            (|inner ℝ w (sphericalCross (q p.1).1 (q p.2).1)| + 1)
        have hbound_pos : ∀ p ∈ pairs, 0 < bound p := by
          intro p hp
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          dsimp [bound]
          apply div_pos
          · exact abs_pos.mpr (hgp.triple_ne_zero hp.2.1.symm hp.1 hp.2.2.symm)
          · positivity
        obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ > 0, ∀ p ∈ pairs, δ ≤ bound p := by
          by_cases hne_p : pairs.Nonempty
          · refine ⟨pairs.inf' hne_p bound, ?_, fun p hp => Finset.inf'_le bound hp⟩
            exact (Finset.lt_inf'_iff hne_p).mpr hbound_pos
          · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne_p⟩
        refine ⟨δ, hδ_pos, fun ε hε0 hεδ hmem => ?_⟩
        unfold edgeGreatCircles at hmem
        rw [Set.mem_iUnion] at hmem; obtain ⟨j, hmem⟩ := hmem
        rw [Set.mem_iUnion] at hmem; obtain ⟨k, hmem⟩ := hmem
        rw [Set.mem_iUnion] at hmem; obtain ⟨hjk, hzero⟩ := hmem
        simp only [Set.mem_ofPred_eq] at hzero
        have hnorm_pos : 0 < ‖(q v).1 + ε • w‖ := by
          have hsq : inner ℝ ((q v).1 + ε • w) ((q v).1 + ε • w) = 1 + ε ^ 2 := by
            rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (q v).2, hdir_norm θ,
              real_inner_comm w (q v).1, hdir_orth θ]
            ring
          rw [real_inner_self_eq_norm_sq] at hsq
          nlinarith [norm_nonneg ((q v).1 + ε • w), sq_nonneg ε]
        simp only [perturbSphere, normalizeUnitSphere, real_inner_smul_left, inner_add_left] at hzero
        have hlin0 : inner ℝ (q v).1 (sphericalCross (q j).1 (q k).1) +
            ε * inner ℝ w (sphericalCross (q j).1 (q k).1) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (inv_pos.mpr hnorm_pos).ne'
        by_cases hjv : j = v
        · subst hjv
          have hz1 : inner ℝ (q j).1 (sphericalCross (q j).1 (q k).1) = 0 := by
            simp [sphericalCross, inner_E3, cross_apply]; ring
          rw [hz1, zero_add] at hlin0
          have hw0 : inner ℝ w (sphericalCross (q j).1 (q k).1) = 0 :=
            (mul_eq_zero.mp hlin0).resolve_left hε0.ne'
          apply hbad
          unfold badTangentAngles
          exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hjk.symm, ⟨hθ_Ico, hw0⟩⟩⟩
        · by_cases hkv : k = v
          · subst hkv
            have hz1 : inner ℝ (q k).1 (sphericalCross (q j).1 (q k).1) = 0 := by
              simp [sphericalCross, inner_E3, cross_apply]; ring
            rw [hz1, zero_add] at hlin0
            have hw0 : inner ℝ w (sphericalCross (q j).1 (q k).1) = 0 :=
              (mul_eq_zero.mp hlin0).resolve_left hε0.ne'
            have hw0' : inner ℝ w (sphericalCross (q k).1 (q j).1) = 0 := by
              have hanti : sphericalCross (q k).1 (q j).1 = -sphericalCross (q j).1 (q k).1 := by
                ext m; fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring
              rw [hanti, inner_neg_right, hw0, neg_zero]
            apply hbad
            unfold badTangentAngles
            exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjv, ⟨hθ_Ico, hw0'⟩⟩⟩
          · have hp_mem : (j, k) ∈ pairs := by simp [pairs, hjk, hjv, hkv]
            have hle := hδ_le (j, k) hp_mem
            have hlt : ε < bound (j, k) := lt_of_lt_of_le hεδ hle
            dsimp [bound] at hlt
            have hM : 0 < |inner ℝ w (sphericalCross (q j).1 (q k).1)| + 1 := by positivity
            have hmul : ε * (|inner ℝ w (sphericalCross (q j).1 (q k).1)| + 1) <
                |inner ℝ (q v).1 (sphericalCross (q j).1 (q k).1)| := (lt_div_iff₀ hM).mp hlt
            have heq_abs : |inner ℝ (q v).1 (sphericalCross (q j).1 (q k).1)| =
                ε * |inner ℝ w (sphericalCross (q j).1 (q k).1)| := by
              have : inner ℝ (q v).1 (sphericalCross (q j).1 (q k).1) =
                  -(ε * inner ℝ w (sphericalCross (q j).1 (q k).1)) := by linarith
              rw [this, abs_neg, abs_mul, abs_of_pos hε0]
            nlinarith
      obtain ⟨δ, hδ_pos, hnot_gc⟩ := hnot_gc
      -- Sequence ε_m = δ / (m + 2) → 0; each x_m belongs to some facet f_m ∈ facets q
      let εseq : ℕ → ℝ := fun m => δ / ((m : ℝ) + 2)
      have hε_pos : ∀ m, 0 < εseq m := fun m => by dsimp [εseq]; positivity
      have hε_lt : ∀ m, εseq m < δ := fun m => by
        dsimp [εseq]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      let xseq : ℕ → UnitSphere := fun m =>
        perturbSphere (q v) w (hdir_norm θ) (hdir_orth θ) (εseq m)
      have hf_ex : ∀ m : ℕ, ∃ f : {f // f ∈ facets q},
          xseq m ∈ openVertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
            (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2)) := by
        intro m
        obtain ⟨f, hf, hxf⟩ := exists_facet_mem_openVertexSphericalTriangle hgp hr0 hr hcov
          (hnot_gc (εseq m) (hε_pos m) (hε_lt m))
        refine ⟨⟨f, (mem_facets_iff q f).mpr hf⟩, ?_⟩
        rwa [mem_openVertexSphericalTriangle_iff, ← mem_openVertexSphericalTriangle_iff]
      choose fseq hfseq using hf_ex
      -- By pigeonhole (Finite {f // f ∈ facets q}), some facet f₀ occurs infinitely often!
      obtain ⟨f₀, hinf⟩ := Finite.exists_infinite_fiber fseq
      -- Prove ⟨u_{f₀}, q v⟩ ≥ h_{f₀} by taking the limit along fseq⁻¹ {f₀}, forcing v ∈ f₀!
      have hf₀ : IsFacet q f₀.1 := (mem_facets_iff q f₀.1).mp f₀.2
      have hsupp := facet_support_and_height hgp hr0 hr hcov hf₀
      have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
      have hh_pos : 0 < facetHeight hf₀ := lt_of_lt_of_le hcos_pos hsupp.2.2.2.2.2.1
      have hge_h : facetHeight hf₀ ≤ inner ℝ (facetUnitNormal hf₀).1 (q v).1 := by
        by_contra hlt
        push Not at hlt
        set gap := facetHeight hf₀ - inner ℝ (facetUnitNormal hf₀).1 (q v).1
        have hgap : 0 < gap := by dsimp [gap]; linarith
        -- Pick m with fseq m = f₀ and εseq m < gap / 2
        have hfin_small : {m : ℕ | gap / 2 ≤ εseq m}.Finite := by
          obtain ⟨M, hM⟩ := exists_nat_gt (2 * δ / gap)
          refine (Set.finite_lt_nat M).subset fun m hm => ?_
          simp only [Set.mem_ofPred_eq, εseq] at hm
          by_contra hgeM
          have hgeM' : M ≤ m := not_lt.mp hgeM
          have h1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgeM'
          have h2 : δ / ((m : ℝ) + 2) < gap / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            have h3 : 2 * δ < (M : ℝ) * gap := (div_lt_iff₀ hgap).mp hM
            nlinarith
          linarith
        obtain ⟨m, hm_f, hm_small⟩ := ((Set.infinite_coe_iff.mp hinf).sdiff hfin_small).nonempty
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm_f
        simp only [Set.mem_ofPred_eq, not_le] at hm_small
        have hxm : xseq m ∈ openVertexSphericalTriangle (q f₀.1.1) (q f₀.1.2.1) (q f₀.1.2.2)
            (facet_isPositive hgp hf₀) := by
          have h := hfseq m
          rw [hm_f] at h
          rwa [mem_openVertexSphericalTriangle_iff, ← mem_openVertexSphericalTriangle_iff]
        obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcomb⟩ :=
          exists_pos_comb_of_mem_openVertexSphericalTriangle _ _ _ (facet_isPositive hgp hf₀) hxm
        have hcsum : 1 ≤ c₁ + c₂ + c₃ := by
          calc (1 : ℝ) = ‖(xseq m).1‖ := (xseq m).2.symm
            _ = ‖c₁ • (q f₀.1.1).1 + c₂ • (q f₀.1.2.1).1 + c₃ • (q f₀.1.2.2).1‖ := by rw [hcomb]
            _ ≤ ‖c₁ • (q f₀.1.1).1 + c₂ • (q f₀.1.2.1).1‖ + ‖c₃ • (q f₀.1.2.2).1‖ := norm_add_le _ _
            _ ≤ ‖c₁ • (q f₀.1.1).1‖ + ‖c₂ • (q f₀.1.2.1).1‖ + ‖c₃ • (q f₀.1.2.2).1‖ := by
                linarith [norm_add_le (c₁ • (q f₀.1.1).1) (c₂ • (q f₀.1.2.1).1)]
            _ = c₁ + c₂ + c₃ := by
                simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos hc₂,
                  abs_of_pos hc₃, (q _).2, mul_one]
        have hu_ge : facetHeight hf₀ ≤ inner ℝ (facetUnitNormal hf₀).1 (xseq m).1 := by
          rw [hcomb]
          simp only [inner_add_right, real_inner_smul_right, hsupp.1, hsupp.2.1, hsupp.2.2.1]
          nlinarith
        -- On the other hand, ‖(xseq m).1 - (q v).1‖ ≤ 2 * εseq m < gap!
        have hdist_le : ‖(xseq m).1 - (q v).1‖ ≤ 2 * εseq m := by
          let z := (q v).1 + εseq m • w
          have hz_norm_ge : 1 ≤ ‖z‖ := by
            have hsq : inner ℝ z z = 1 + εseq m ^ 2 := by
              dsimp [z]
              rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
                real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
                real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (q v).2, hdir_norm θ,
                real_inner_comm w (q v).1, hdir_orth θ]
              ring
            rw [real_inner_self_eq_norm_sq] at hsq
            nlinarith [norm_nonneg z, sq_nonneg (εseq m)]
          have hz_norm_le : ‖z‖ ≤ 1 + εseq m := by
            calc ‖z‖ ≤ ‖(q v).1‖ + ‖εseq m • w‖ := norm_add_le _ _
              _ = 1 + εseq m := by rw [(q v).2, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (hε_pos m), hdir_norm θ, mul_one]
          have hsub : (xseq m).1 - (q v).1 = (‖z‖⁻¹ - 1) • z + (z - (q v).1) := by
            change ‖z‖⁻¹ • z - (q v).1 = _; module
          have hnz_pos : 0 < ‖z‖ := by linarith
          calc ‖(xseq m).1 - (q v).1‖
              ≤ ‖(‖z‖⁻¹ - 1) • z‖ + ‖z - (q v).1‖ := by rw [hsub]; exact norm_add_le _ _
            _ = |‖z‖⁻¹ - 1| * ‖z‖ + ‖εseq m • w‖ := by
                rw [norm_smul, Real.norm_eq_abs]; congr 2; dsimp [z]; abel
            _ = (‖z‖ - 1) + εseq m := by
                have hle1 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz_norm_ge
                rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, one_mul,
                  inv_mul_cancel₀ hnz_pos.ne', norm_smul, Real.norm_eq_abs,
                  abs_of_pos (hε_pos m), hdir_norm θ, mul_one]
            _ ≤ 2 * εseq m := by linarith
        have hu_diff : inner ℝ (facetUnitNormal hf₀).1 ((xseq m).1 - (q v).1) ≤ 2 * εseq m := by
          calc inner ℝ (facetUnitNormal hf₀).1 ((xseq m).1 - (q v).1)
              ≤ ‖(facetUnitNormal hf₀).1‖ * ‖(xseq m).1 - (q v).1‖ := real_inner_le_norm _ _
            _ = ‖(xseq m).1 - (q v).1‖ := by rw [(facetUnitNormal hf₀).2, one_mul]
            _ ≤ 2 * εseq m := hdist_le
        rw [inner_sub_right] at hu_diff
        linarith
      -- Therefore v ∈ {f₀.1, f₀.2.1, f₀.2.2}!
      have hv_in : v = f₀.1.1 ∨ v = f₀.1.2.1 ∨ v = f₀.1.2.2 := by
        by_contra hnot; push Not at hnot
        linarith [hsupp.2.2.2.2.1 v hnot.1 hnot.2.1 hnot.2.2]
      -- Pick any m with fseq m = f₀ to deduce θ ∈ sec f₀!
      obtain ⟨m, hm_f⟩ := hinf.nonempty
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm_f
      have hxm : xseq m ∈ openVertexSphericalTriangle (q f₀.1.1) (q f₀.1.2.1) (q f₀.1.2.2)
          (facet_isPositive hgp hf₀) := by
        have h := hfseq m; rw [hm_f] at h
        rwa [mem_openVertexSphericalTriangle_iff, ← mem_openVertexSphericalTriangle_iff]
      have hnorm_pos : 0 < ‖(q v).1 + εseq m • w‖ := by
        have hsq : inner ℝ ((q v).1 + εseq m • w) ((q v).1 + εseq m • w) = 1 + εseq m ^ 2 := by
          rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (q v).2, hdir_norm θ,
            real_inner_comm w (q v).1, hdir_orth θ]
          ring
        rw [real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg ((q v).1 + εseq m • w), sq_nonneg (εseq m)]
      have hextract : ∀ (b c : UnitSphere) (hp : IsPositiveSphericalTriangle (q v) b c),
          xseq m ∈ openVertexSphericalTriangle (q v) b c hp →
          θ ∈ openTangentSector (q v) b c e₁ e₂ := by
        intro b c hp hmem
        have ⟨h1, _, h3⟩ := (mem_openVertexSphericalTriangle_iff (q v) b c hp (xseq m)).mp hmem
        simp only [xseq, perturbSphere, normalizeUnitSphere, real_inner_smul_left,
          inner_add_left] at h1 h3
        have hz1 : inner ℝ (q v).1 (sphericalCross (q v).1 b.1) = 0 := by
          simp [sphericalCross, inner_E3, cross_apply]; ring
        have hz3 : inner ℝ (q v).1 (sphericalCross c.1 (q v).1) = 0 := by
          simp [sphericalCross, inner_E3, cross_apply]; ring
        rw [hz1, zero_add] at h1
        rw [hz3, zero_add] at h3
        have h1' : 0 < εseq m * inner ℝ w (sphericalCross (q v).1 b.1) :=
          (mul_pos_iff_of_pos_left (inv_pos.mpr hnorm_pos)).mp h1
        have h3' : 0 < εseq m * inner ℝ w (sphericalCross c.1 (q v).1) :=
          (mul_pos_iff_of_pos_left (inv_pos.mpr hnorm_pos)).mp h3
        exact ⟨hθ_Ico, (mul_pos_iff_of_pos_left (hε_pos m)).mp h1',
          (mul_pos_iff_of_pos_left (hε_pos m)).mp h3'⟩
      refine Set.mem_biUnion (Finset.mem_univ f₀) ?_
      dsimp only [sec, facetSectorAt]
      rcases hv_in with h1 | h2 | h3
      · simp only [h1.symm, ↓reduceIte]
        subst h1
        exact hextract (q f₀.1.2.1) (q f₀.1.2.2) (facet_isPositive hgp hf₀) hxm
      · have hne1 : f₀.1.1 ≠ v := by rw [h2]; exact hf₀.1.ne
        simp only [hne1, h2.symm, ↓reduceIte]
        subst h2
        exact hextract (q f₀.1.2.2) (q f₀.1.1) (isPositive_cyclic (facet_isPositive hgp hf₀))
          ((mem_openTri_cyclic (facet_isPositive hgp hf₀)).mp hxm)
      · have hne1 : f₀.1.1 ≠ v := by rw [h3]; exact hf₀.2.1.ne
        have hne2 : f₀.1.2.1 ≠ v := by rw [h3]; exact hf₀.2.2.1
        simp only [hne1, hne2, h3.symm, ↓reduceIte]
        subst h3
        exact hextract (q f₀.1.1) (q f₀.1.2.1)
          (isPositive_cyclic (isPositive_cyclic (facet_isPositive hgp hf₀)))
          ((mem_openTri_cyclic (isPositive_cyclic (facet_isPositive hgp hf₀))).mp
            ((mem_openTri_cyclic (facet_isPositive hgp hf₀)).mp hxm))
  -- 4. Combine finite additivity of 1D volume to get ∑ facetAngleAt = 2π!
  have hsub_Ico : (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f) ⊆
      Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro θ hθ
    rw [Set.mem_iUnion₂] at hθ
    obtain ⟨f, -, hfθ⟩ := hθ
    dsimp only [sec, facetSectorAt] at hfθ
    split_ifs at hfθ <;> [exact hfθ.1; exact hfθ.1; exact hfθ.1; exact absurd hfθ (Set.notMem_empty _)]
  have hvol_union : volume (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f) =
      ENNReal.ofReal (2 * Real.pi) := by
    apply le_antisymm
    · calc volume (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f)
          ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := MeasureTheory.measure_mono hsub_Ico
        _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Ico, sub_zero]
    · calc ENNReal.ofReal (2 * Real.pi)
          = volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := by rw [Real.volume_Ico, sub_zero]
        _ ≤ volume ((⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f) ∪
              badTangentAngles q v e₁ e₂) := MeasureTheory.measure_mono hcov_Ico
        _ ≤ volume (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f) +
              volume (badTangentAngles q v e₁ e₂) := MeasureTheory.measure_union_le _ _
        _ = volume (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f) := by
              rw [volume_badTangentAngles_zero hgp v he₁ he₂ he₁a he₂a he₁₂ hcross3, add_zero]
  have hsum_enn : ∑ f : {f // f ∈ facets q}, ENNReal.ofReal (facetAngleAt q v f.1) =
      ENNReal.ofReal (2 * Real.pi) := by
    calc ∑ f : {f // f ∈ facets q}, ENNReal.ofReal (facetAngleAt q v f.1)
        = ∑ f : {f // f ∈ facets q}, volume (sec f) := by
            refine Finset.sum_congr rfl fun f _ => (hsec_vol f).2.symm
      _ = volume (⋃ f ∈ (Finset.univ : Finset {f // f ∈ facets q}), sec f) :=
            (MeasureTheory.measure_biUnion_finset hdisj (fun f _ => (hsec_vol f).1)).symm
      _ = ENNReal.ofReal (2 * Real.pi) := hvol_union
  have hnn : ∀ f : {f // f ∈ facets q}, 0 ≤ facetAngleAt q v f.1 := by
    intro f
    dsimp [facetAngleAt]
    split_ifs <;> [exact InnerProductGeometry.angle_nonneg _ _;
      exact InnerProductGeometry.angle_nonneg _ _;
      exact InnerProductGeometry.angle_nonneg _ _;
      exact le_rfl]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => hnn f)] at hsum_enn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun f _ => hnn f) (by positivity)).mp hsum_enn

/-! ## Section 3: Final unconditional lower bound for 9 caps (P6.3, P7) -/

/-- P7: Constructing `SphericalInscribedTriangulation 9 (13 / 80)` from any general-position
9-point covering of radius `< arccos (67 / 93)` yields a contradiction. -/
theorem no_generalPosition_covering_nine_lt_arccos {q : Fin 9 → UnitSphere}
    (hgp : InGeneralPosition q) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.arccos (67 / 93))
    (hcov : IsCovering q r) : False := by
  have hr_pi2 : r < Real.pi / 2 := by
    have harc_lt : Real.arccos (67 / 93) < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hcos_gt : (67 / 93 : ℝ) < Real.cos r := by
    have h1 := Real.strictAntiOn_cos ⟨hr0, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hr
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at h1
  let Fset := facets q
  let eF : Fin Fset.card ≃ {f // f ∈ Fset} := (Fintype.equivFinOfCardEq (Fintype.card_coe Fset)).symm
  -- For each face i : Fin Fset.card, extract its central angles (t₁, t₂, t₃) via P2 + P5
  have hface_data : ∀ i : Fin Fset.card,
      let f := (eF i).1
      let hf : IsFacet q f := (mem_facets_iff q f).mp (eF i).2
      let h := facetHeight hf
      let qf := (1 - h) / (1 + h)
      0 < qf ∧ qf ≤ 13 / 80 ∧
      ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ t₁ + t₂ + t₃ = 2 * Real.pi ∧
        vertexInteriorAngleA (q f.1) (q f.2.1) (q f.2.2) =
          signedBaseAngle qf t₁ + signedBaseAngle qf t₃ ∧
        vertexInteriorAngleB (q f.1) (q f.2.1) (q f.2.2) =
          signedBaseAngle qf t₁ + signedBaseAngle qf t₂ ∧
        vertexInteriorAngleC (q f.1) (q f.2.1) (q f.2.2) =
          signedBaseAngle qf t₂ + signedBaseAngle qf t₃ ∧
        (surfaceAreaMeasure (vertexSphericalTriangle (q f.1) (q f.2.1) (q f.2.2)
          (facet_isPositive hgp hf))).toReal =
          isoscelesAreaFunction qf t₁ + isoscelesAreaFunction qf t₂ + isoscelesAreaFunction qf t₃ := by
    intro i
    let f := (eF i).1
    have hf : IsFacet q f := (mem_facets_iff q f).mp (eF i).2
    have hsupp := facet_support_and_height hgp hr0 hr_pi2 hcov hf
    have hh_gt : (67 / 93 : ℝ) < facetHeight hf := lt_of_lt_of_le hcos_gt hsupp.2.2.2.2.2.1
    have hh0 : 0 < facetHeight hf := by linarith
    have hh1 : facetHeight hf < 1 := hsupp.2.2.2.2.2.2
    have hqf0 : 0 < (1 - facetHeight hf) / (1 + facetHeight hf) :=
      div_pos (by linarith) (by linarith)
    have hqf_le : (1 - facetHeight hf) / (1 + facetHeight hf) ≤ 13 / 80 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    refine ⟨hqf0, hqf_le, ?_⟩
    exact exists_inscribed_central_angles (q f.1) (q f.2.1) (q f.2.2)
      (facetUnitNormal hf) (facetHeight hf) hh0 hh1
      hsupp.1 hsupp.2.1 hsupp.2.2.1 (facet_isPositive hgp hf)
  choose hqf0 hqf_le t₁ t₂ t₃ ht₁ ht₂ ht₃ htsum hA hB hC hArea using hface_data
  let qFace : Fin Fset.card → ℝ := fun i =>
    let hf : IsFacet q (eF i).1 := (mem_facets_iff q (eF i).1).mp (eF i).2
    (1 - facetHeight hf) / (1 + facetHeight hf)
  let verts : Fin Fset.card → Fin 3 → Fin 9 := fun i k =>
    match k with
    | ⟨0, _⟩ => (eF i).1.1
    | ⟨1, _⟩ => (eF i).1.2.1
    | ⟨2, _⟩ => (eF i).1.2.2
  let t : Fin Fset.card → Fin 3 → ℝ := fun i k =>
    match k with
    | ⟨0, _⟩ => t₂ i
    | ⟨1, _⟩ => t₃ i
    | ⟨2, _⟩ => t₁ i
  have harea_sum : ∑ i : Fin Fset.card,
      (isoscelesAreaFunction (qFace i) (t i 0) +
       isoscelesAreaFunction (qFace i) (t i 1) +
       isoscelesAreaFunction (qFace i) (t i 2)) = 4 * Real.pi := by
    have hcongr : ∀ i : Fin Fset.card,
        isoscelesAreaFunction (qFace i) (t i 0) +
        isoscelesAreaFunction (qFace i) (t i 1) +
        isoscelesAreaFunction (qFace i) (t i 2) =
        (surfaceAreaMeasure (vertexSphericalTriangle (q (eF i).1.1) (q (eF i).1.2.1) (q (eF i).1.2.2)
          (facet_isPositive hgp ((mem_facets_iff q (eF i).1).mp (eF i).2)))).toReal := fun i => by
      have h := hArea i
      dsimp [t, qFace] at h ⊢
      linarith
    simp_rw [hcongr]
    rw [Equiv.sum_comp eF (fun f : {f // f ∈ Fset} =>
      (surfaceAreaMeasure (vertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
        (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2)))).toReal)]
    exact sum_surfaceAreaMeasure_facets_eq_four_pi hgp hr0 hr_pi2 hcov
  have hangle_sum : ∀ v : Fin 9,
      ∑ i : Fin Fset.card, ∑ k : Fin 3,
        (if verts i k = v then
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        else 0) = 2 * Real.pi := by
    intro v
    have hface_term : ∀ i : Fin Fset.card,
        (∑ k : Fin 3, if verts i k = v then
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        else 0) = facetAngleAt q v (eF i).1 := by
      intro i
      have hf : IsFacet q (eF i).1 := (mem_facets_iff q (eF i).1).mp (eF i).2
      rw [Fin.sum_univ_three]
      dsimp [verts, t, facetAngleAt]
      by_cases h1 : (eF i).1.1 = v
      · have h2 : (eF i).1.2.1 ≠ v := by rw [← h1]; exact hf.1.ne'
        have h3 : (eF i).1.2.2 ≠ v := by rw [← h1]; exact hf.2.1.ne'
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
        have hA' := hA i; rw [h1] at hA'; dsimp only [qFace]; linarith
      · by_cases h2 : (eF i).1.2.1 = v
        · have h3 : (eF i).1.2.2 ≠ v := by rw [← h2]; exact hf.2.2.1.symm
          simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]
          have hB' := hB i; rw [h2] at hB'; dsimp only [qFace]; linarith
        · by_cases h3 : (eF i).1.2.2 = v
          · simp only [h1, h2, h3, ↓reduceIte, zero_add]
            have hC' := hC i; rw [h3] at hC'; dsimp only [qFace]; linarith
          · simp [h1, h2, h3]
    simp_rw [hface_term]
    rw [Equiv.sum_comp eF (fun f : {f // f ∈ Fset} => facetAngleAt q v f.1)]
    exact sum_vertexInteriorAngle_eq_two_pi hgp hr0 hr_pi2 hcov v
  let T : SphericalInscribedTriangulation 9 (13 / 80) :=
    SphericalInscribedTriangulation.mkOfAreaAndAngleSum Fset.card verts qFace t
      hqf0 hqf_le
      (fun i k => by fin_cases k <;> dsimp [t] <;> [exact (ht₂ i).le; exact (ht₃ i).le; exact (ht₁ i).le])
      (fun i => by dsimp [t]; linarith [htsum i])
      harea_sum hangle_sum
  exact no_triangulation_nine_of_q_le T

/-- Unconditional radian lower bound for 9 equal spherical caps:
no 9-point covering of `S²` can have covering radius `r ≤ 43.9°`. -/
theorem covering_nine_lower_43_9 {p : Fin 9 → UnitSphere} {r : ℝ}
    (hcov : IsCovering p r) : (439 / 10 : ℝ) * Real.pi / 180 < r := by
  by_contra hle
  push Not at hle
  obtain ⟨q, r', hgp, hr'0, hr'_lt, hcov', -⟩ :=
    exists_generalPosition_covering_nine_lt_arccos p hle hcov
  exact no_generalPosition_covering_nine_lt_arccos hgp hr'0 hr'_lt hcov'

end Geodesy.Spherical
