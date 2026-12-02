import LeanGeodesy.Spherical.IntegerDegreeBound
import LeanGeodesy.Spherical.TriangleAngle

/-!
# Connecting analytic inscribed-triangle formulas to spherical geometry (P2)

For any positively oriented spherical triangle `a, b, c ∈ S²` inscribed in a
small circle of center `u ∈ S²` and height `h = cos R ∈ (0, 1)`, this module
constructs the cyclic central angles `t₁, t₂, t₃ > 0` with `t₁ + t₂ + t₃ = 2π`
and proves:

1. Each geometric interior angle (`vertexInteriorAngleA/B/C`) equals the sum of
   the two corresponding `signedBaseAngle q tᵢ` values, uniformly covering the
   circumcenter-inside, circumcenter-on-edge (`tᵢ = π`), and
   circumcenter-outside (`tᵢ > π`) cases.
2. The actual spherical surface measure (`surfaceAreaMeasure`) of
   `vertexSphericalTriangle a b c hpos` equals
   `f_q(t₁) + f_q(t₂) + f_q(t₃)`.
3. For `h ≥ 67 / 93` (i.e., `q ≤ 13 / 80`), the two affine area-angle upper
   bounds transfer directly to the geometric area and interior angles.
-/

namespace Geodesy.Spherical

open Real Matrix WithLp InnerProductGeometry
open scoped RealInnerProductSpace

/-! ## Section 1: Exact `cos` and `sin` of `signedBaseAngle` -/

/-- Exact cosine and sine of `signedBaseAngle q t` for `0 < q < 1`.
This single pair of formulas covers `t < π`, `t = π`, and `t > π` without case splits. -/
theorem cos_sin_signedBaseAngle {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    let D := Real.sqrt (1 + 2 * q * Real.cos t + q ^ 2)
    Real.cos (signedBaseAngle q t) = (1 - q) * Real.sin (t / 2) / D ∧
    Real.sin (signedBaseAngle q t) = (1 + q) * Real.cos (t / 2) / D := by
  intro D
  have hden : 0 < 1 + q * Real.cos t := by
    nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  have hDsq : 1 + 2 * q * Real.cos t + q ^ 2 =
      (1 + q * Real.cos t) ^ 2 + (q * Real.sin t) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hDpos : 0 < 1 + 2 * q * Real.cos t + q ^ 2 := by
    rw [hDsq]; positivity
  set x := q * Real.sin t / (1 + q * Real.cos t)
  have h1x : 1 + x ^ 2 = (1 + 2 * q * Real.cos t + q ^ 2) / (1 + q * Real.cos t) ^ 2 := by
    dsimp [x]
    field_simp [hden.ne']
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hsqrt1x : Real.sqrt (1 + x ^ 2) = D / (1 + q * Real.cos t) := by
    rw [h1x, Real.sqrt_div hDpos.le, Real.sqrt_sq hden.le]
  have hcos_at : Real.cos (Real.arctan x) = (1 + q * Real.cos t) / D := by
    rw [Real.cos_arctan, hsqrt1x, one_div_div]
  have hsin_at : Real.sin (Real.arctan x) = q * Real.sin t / D := by
    rw [Real.sin_arctan, hsqrt1x]
    dsimp [x]
    have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
    field_simp [hden.ne', hD_ne]
  have hphi : signedBaseAngle q t = Real.pi / 2 - t / 2 + Real.arctan x := by
    unfold signedBaseAngle isoscelesAreaFunction
    dsimp [x]; ring
  have hcos_t : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (t / 2); simpa [mul_div_cancel₀] using this
  have hsin_t : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2); simpa [mul_div_cancel₀] using this
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  constructor
  · rw [hphi, Real.cos_add, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hcos_at, hsin_at]
    rw [hcos_t, hsin_t]
    field_simp [hD_ne]
    ring
  · rw [hphi, Real.sin_add, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hcos_at, hsin_at]
    rw [hcos_t, hsin_t]
    field_simp [hD_ne]
    linear_combination (2 * q * Real.cos (t / 2)) * Real.sin_sq_add_cos_sq (t / 2)

/-- `signedBaseAngle q t` lies strictly in `(-π/2, π/2)` for `0 < q < 1` and `0 < t < 2π`. -/
theorem signedBaseAngle_mem_Ioo {q t : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (ht0 : 0 < t) (ht2 : t < 2 * Real.pi) :
    -Real.pi / 2 < signedBaseAngle q t ∧ signedBaseAngle q t < Real.pi / 2 := by
  have hcs := cos_sin_signedBaseAngle (t := t) hq hq1
  have hsin_half : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hDpos : 0 < Real.sqrt (1 + 2 * q * Real.cos t + q ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  have hcos_pos : 0 < Real.cos (signedBaseAngle q t) := by
    rw [hcs.1]
    exact div_pos (mul_pos (by linarith) hsin_half) hDpos
  have hphi_eq : signedBaseAngle q t = Real.pi / 2 - t / 2 +
      Real.arctan (q * Real.sin t / (1 + q * Real.cos t)) := by
    unfold signedBaseAngle isoscelesAreaFunction; ring
  have hat_lo : -Real.pi / 2 < Real.arctan (q * Real.sin t / (1 + q * Real.cos t)) := by
    linarith [Real.neg_pi_div_two_lt_arctan (q * Real.sin t / (1 + q * Real.cos t))]
  have hat_hi : Real.arctan (q * Real.sin t / (1 + q * Real.cos t)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hlo_pi : -Real.pi < signedBaseAngle q t := by linarith
  have hhi_pi : signedBaseAngle q t < Real.pi := by linarith
  constructor
  · by_contra hle
    push Not at hle
    have hcos_nonpos : Real.cos (signedBaseAngle q t) ≤ 0 := by
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -signedBaseAngle q t)
        (by linarith) (by linarith)
      rwa [Real.cos_neg] at this
    linarith
  · by_contra hle
    push Not at hle
    have hcos_nonpos : Real.cos (signedBaseAngle q t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith

/-- Sum of two signed base angles for `t₁, t₃ > 0` with `t₁ + t₃ < 2π` lies in `(0, π)`. -/
theorem signedBaseAngle_add_mem_Ioo {q t₁ t₃ : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (ht₁ : 0 < t₁) (ht₃ : 0 < t₃) (hsum : t₁ + t₃ < 2 * Real.pi) :
    0 < signedBaseAngle q t₁ + signedBaseAngle q t₃ ∧
      signedBaseAngle q t₁ + signedBaseAngle q t₃ < Real.pi := by
  have hb1 := signedBaseAngle_mem_Ioo hq hq1 ht₁ (by linarith)
  have hb3 := signedBaseAngle_mem_Ioo hq hq1 ht₃ (by linarith)
  refine ⟨?_, by linarith⟩
  have hcs1 := cos_sin_signedBaseAngle (t := t₁) hq hq1
  have hcs3 := cos_sin_signedBaseAngle (t := t₃) hq hq1
  have hD1 : 0 < Real.sqrt (1 + 2 * q * Real.cos t₁ + q ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one t₁, Real.neg_one_le_cos t₁])
  have hD3 : 0 < Real.sqrt (1 + 2 * q * Real.cos t₃ + q ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one t₃, Real.neg_one_le_cos t₃])
  have hsin_sum : 0 < Real.sin (signedBaseAngle q t₁ + signedBaseAngle q t₃) := by
    rw [Real.sin_add, hcs1.1, hcs1.2, hcs3.1, hcs3.2]
    have hnum : (1 + q) * Real.cos (t₁ / 2) / Real.sqrt (1 + 2 * q * Real.cos t₁ + q ^ 2) *
        ((1 - q) * Real.sin (t₃ / 2) / Real.sqrt (1 + 2 * q * Real.cos t₃ + q ^ 2)) +
        (1 - q) * Real.sin (t₁ / 2) / Real.sqrt (1 + 2 * q * Real.cos t₁ + q ^ 2) *
        ((1 + q) * Real.cos (t₃ / 2) / Real.sqrt (1 + 2 * q * Real.cos t₃ + q ^ 2)) =
        (1 - q ^ 2) * Real.sin ((t₁ + t₃) / 2) /
          (Real.sqrt (1 + 2 * q * Real.cos t₁ + q ^ 2) *
            Real.sqrt (1 + 2 * q * Real.cos t₃ + q ^ 2)) := by
      have hadd : Real.sin ((t₁ + t₃) / 2) =
          Real.sin (t₁ / 2) * Real.cos (t₃ / 2) + Real.cos (t₁ / 2) * Real.sin (t₃ / 2) := by
        have := Real.sin_add (t₁ / 2) (t₃ / 2)
        simpa [add_div] using this
      rw [hadd]
      field_simp [hD1.ne', hD3.ne']
      ring
    rw [hnum]
    have hsin_pos : 0 < Real.sin ((t₁ + t₃) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1q2 : 0 < 1 - q ^ 2 := by nlinarith
    exact div_pos (mul_pos h1q2 hsin_pos) (mul_pos hD1 hD3)
  by_contra hle
  push Not at hle
  have hsin_nonpos : Real.sin (signedBaseAngle q t₁ + signedBaseAngle q t₃) ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(signedBaseAngle q t₁ + signedBaseAngle q t₃))
      (by linarith) (by linarith)
    rw [Real.sin_neg] at this
    linarith
  linarith

/-! ## Section 2: Orthonormal frame on a small circle and interior angle identity -/

private theorem inner_cross_eq (a b c d : E3) :
    inner ℝ (sphericalCross a b) (sphericalCross c d) =
      inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    cross_dot_cross, dotProduct_comm]

private theorem inner_left_cross_zero (a b : E3) :
    inner ℝ a (sphericalCross a b) = 0 := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, dot_self_cross]

private theorem inner_right_cross_zero (a b : E3) :
    inner ℝ b (sphericalCross a b) = 0 := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, dot_cross_self]

private theorem sphericalCross_anticomm (a b : E3) :
    sphericalCross a b = -sphericalCross b a := by
  ext i; fin_cases i <;> simp [sphericalCross, cross_apply] <;> ring

private theorem sphericalCross_self (a : E3) : sphericalCross a a = 0 := by
  ext i; fin_cases i <;> simp [sphericalCross]

private theorem sphericalCross_add_left (a b c : E3) :
    sphericalCross (a + b) c = sphericalCross a c + sphericalCross b c := by
  ext i; fin_cases i <;> simp [sphericalCross, cross_apply]

private theorem sphericalCross_add_right (a b c : E3) :
    sphericalCross a (b + c) = sphericalCross a b + sphericalCross a c := by
  ext i; fin_cases i <;> simp [sphericalCross, cross_apply] <;> ring

private theorem sphericalCross_smul_left (r : ℝ) (a b : E3) :
    sphericalCross (r • a) b = r • sphericalCross a b := by
  ext i; fin_cases i <;> simp [sphericalCross, cross_apply]

private theorem sphericalCross_smul_right (r : ℝ) (a b : E3) :
    sphericalCross a (r • b) = r • sphericalCross a b := by
  ext i; fin_cases i <;> simp [sphericalCross, cross_apply]

private theorem sphericalCross_cross_left (a b c : E3) :
    sphericalCross (sphericalCross a b) c =
      inner ℝ a c • b - inner ℝ b c • a := by
  ext i; fin_cases i <;>
    simp [sphericalCross, cross_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three] <;> ring

private theorem triple_eq_det (e₁ e₂ u : E3)
    (he₁ : ‖e₁‖ = 1) (hu : ‖u‖ = 1) (hu1 : inner ℝ u e₁ = 0)
    (he₂ : e₂ = sphericalCross u e₁) :
    ‖e₂‖ = 1 ∧ inner ℝ u e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      sphericalCross e₁ e₂ = u ∧ sphericalCross e₂ u = e₁ := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have h1u : inner ℝ e₁ u = 0 := by rw [real_inner_comm]; exact hu1
  have h22 : inner ℝ e₂ e₂ = 1 := by
    rw [he₂, inner_cross_eq, huu, h11, hu1, h1u]; norm_num
  have hn2 : ‖e₂‖ = 1 := by
    have := real_inner_self_eq_norm_sq e₂
    rw [h22] at this
    nlinarith [norm_nonneg e₂]
  have hu2 : inner ℝ u e₂ = 0 := by rw [he₂]; exact inner_left_cross_zero u e₁
  have h12 : inner ℝ e₁ e₂ = 0 := by rw [he₂]; exact inner_right_cross_zero u e₁
  have hc12 : sphericalCross e₁ e₂ = u := by
    rw [he₂, sphericalCross_anticomm, sphericalCross_cross_left, hu1, h11]
    simp
  have hc2u : sphericalCross e₂ u = e₁ := by
    rw [he₂, sphericalCross_cross_left, huu, h1u]
    simp
  exact ⟨hn2, hu2, h12, hc12, hc2u⟩

/-- Any unit vector `w` orthogonal to `u` lies in `span {e₁, e₂}` with coordinates `(cos θ, sin θ)`
for some `θ ∈ [0, 2π)`. -/
private theorem exists_angle_in_plane {e₁ e₂ u w : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hu : ‖u‖ = 1)
    (hu1 : inner ℝ u e₁ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (he₂_eq : e₂ = sphericalCross u e₁)
    (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ w = Real.cos θ • e₁ + Real.sin θ • e₂ := by
  set x := inner ℝ w e₁
  set y := inner ℝ w e₂
  have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have h22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have h1u : inner ℝ e₁ u = 0 := by rw [real_inner_comm]; exact hu1
  -- (w × e₁) × u = ⟨w, u⟩ e₁ - ⟨e₁, u⟩ w = 0, so ‖w × e₁‖² * ‖u‖² = ⟨w × e₁, u⟩² = y²
  have hcross0 : sphericalCross (sphericalCross w e₁) u = 0 := by
    rw [sphericalCross_cross_left, hwu, h1u]; simp
  have hnorm_cross : inner ℝ (sphericalCross (sphericalCross w e₁) u)
      (sphericalCross (sphericalCross w e₁) u) = 0 := by
    rw [hcross0, inner_zero_left]
  rw [inner_cross_eq, inner_cross_eq, hww, h11, huu] at hnorm_cross
  have htrip : inner ℝ (sphericalCross w e₁) u = -y := by
    have hcyc : inner ℝ (sphericalCross w e₁) u = -inner ℝ w (sphericalCross u e₁) := by
      rw [real_inner_comm]
      have h1 : inner ℝ u (sphericalCross w e₁) = inner ℝ w (sphericalCross e₁ u) := by
        simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct_comm]
        exact triple_product_permutation (ofLp u) (ofLp w) (ofLp e₁)
      rw [h1, sphericalCross_anticomm e₁ u, inner_neg_right]
    rw [hcyc, ← he₂_eq]
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have htrip' : inner ℝ u (sphericalCross w e₁) = -y := by
      rw [real_inner_comm]; exact htrip
    have hcomm : inner ℝ e₁ w = x := real_inner_comm _ _
    rw [htrip, htrip', hcomm] at hnorm_cross
    dsimp [x] at hnorm_cross ⊢
    nlinarith
  have hw_eq : w = x • e₁ + y • e₂ := by
    have hnsq : ‖w - (x • e₁ + y • e₂)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, hw]
      simp only [Real.norm_eq_abs, mul_one, sq_abs, inner_add_right, real_inner_smul_right,
        real_inner_smul_left, h12, mul_zero, add_zero]
      dsimp [x, y] at hxy ⊢
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - (x • e₁ + y • e₂))]))
  have hx_lo : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx_hi : x ≤ 1 := by nlinarith [sq_nonneg y]
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.arccos_nonneg x,
      lt_of_le_of_lt (Real.arccos_le_pi x) (by linarith [Real.pi_pos]), ?_⟩
    rw [Real.cos_arccos hx_lo hx_hi, Real.sin_arccos]
    have hsqrt : Real.sqrt (1 - x ^ 2) = y := by
      rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]
    rw [hsqrt, hw_eq]
  · push Not at hy
    refine ⟨2 * Real.pi - Real.arccos x, by linarith [Real.arccos_le_pi x, Real.pi_pos], ?_, ?_⟩
    · have hpos : 0 < Real.arccos x := by
        by_contra hle
        push Not at hle
        have h0 : Real.arccos x = 0 := le_antisymm hle (Real.arccos_nonneg x)
        have hx1 : x = 1 := by rw [← Real.cos_arccos hx_lo hx_hi, h0, Real.cos_zero]
        nlinarith
      linarith
    · rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_arccos hx_lo hx_hi, Real.sin_arccos]
      have hsqrt : Real.sqrt (1 - x ^ 2) = -y := by
        rw [show 1 - x ^ 2 = (-y) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      rw [hsqrt, neg_neg, hw_eq]

set_option maxHeartbeats 600000 in
/-- Geometric interior angle at vertex `a` when `a, b, c` lie on a small circle of height `h`
at central angles `0`, `t₁`, and `2π - t₃`. -/
theorem sphericalInteriorAngle_on_circle {e₁ e₂ u : E3} {h t₁ t₃ : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hu : ‖u‖ = 1)
    (hu1 : inner ℝ u e₁ = 0) (hu2 : inner ℝ u e₂ = 0) (h12 : inner ℝ e₁ e₂ = 0)
    (hh0 : 0 < h) (hh1 : h < 1)
    (ht₁ : 0 < t₁) (ht₃ : 0 < t₃) (hsum : t₁ + t₃ < 2 * Real.pi)
    (a b c : UnitSphere)
    (ha_eq : a.1 = Real.sqrt (1 - h ^ 2) • e₁ + h • u)
    (hb_eq : b.1 = Real.sqrt (1 - h ^ 2) • (Real.cos t₁ • e₁ + Real.sin t₁ • e₂) + h • u)
    (hc_eq : c.1 = Real.sqrt (1 - h ^ 2) • (Real.cos t₃ • e₁ - Real.sin t₃ • e₂) + h • u) :
    sphericalInteriorAngle a b c =
      signedBaseAngle ((1 - h) / (1 + h)) t₁ + signedBaseAngle ((1 - h) / (1 + h)) t₃ := by
  set s := Real.sqrt (1 - h ^ 2)
  set q := (1 - h) / (1 + h)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith)
  have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have h22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h1u : inner ℝ e₁ u = 0 := by rw [real_inner_comm]; exact hu1
  have h2u : inner ℝ e₂ u = 0 := by rw [real_inner_comm]; exact hu2
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hab : inner ℝ a.1 b.1 = s ^ 2 * Real.cos t₁ + h ^ 2 := by
    rw [ha_eq, hb_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h11, huu, h1u, hu1, hu2, h12, mul_zero, add_zero, zero_add]
    ring
  have hac : inner ℝ a.1 c.1 = s ^ 2 * Real.cos t₃ + h ^ 2 := by
    rw [ha_eq, hc_eq]
    simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h11, huu, h1u, hu1, hu2, h12, mul_zero,
      add_zero, zero_add, sub_zero]
    ring
  have hbc : inner ℝ b.1 c.1 = s ^ 2 * (Real.cos t₁ * Real.cos t₃ - Real.sin t₁ * Real.sin t₃) + h ^ 2 := by
    rw [hb_eq, hc_eq]
    simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h11, h22, huu, h1u, h2u, hu1, hu2, h12, h21, mul_zero,
      add_zero, zero_add, sub_zero]
    ring
  have hinner_T : inner ℝ (sphericalTangent a b) (sphericalTangent a c) =
      inner ℝ b.1 c.1 - inner ℝ a.1 b.1 * inner ℝ a.1 c.1 := by
    simp [sphericalTangent, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, a.2]
    rw [real_inner_comm b.1 a.1]; ring
  have hnorm_Tab_sq : ‖sphericalTangent a b‖ ^ 2 = 1 - (inner ℝ a.1 b.1) ^ 2 := by
    dsimp [sphericalTangent]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, a.2, b.2, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm b.1 a.1]
    ring
  have hnorm_Tac_sq : ‖sphericalTangent a c‖ ^ 2 = 1 - (inner ℝ a.1 c.1) ^ 2 := by
    dsimp [sphericalTangent]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, a.2, c.2, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm c.1 a.1]
    ring
  have hD_id : ∀ t : ℝ, (1 + h) ^ 2 * (1 + 2 * q * Real.cos t + q ^ 2) =
      4 * (Real.cos (t / 2) ^ 2 + h ^ 2 * Real.sin (t / 2) ^ 2) := by
    intro t
    have hct : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (t / 2); simpa [mul_div_cancel₀] using this
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    dsimp [q]
    have h1h : (1 + h) ≠ 0 := by linarith
    field_simp [h1h]
    nlinarith [hct, hsc]
  set D₁ := Real.sqrt (1 + 2 * q * Real.cos t₁ + q ^ 2)
  set D₃ := Real.sqrt (1 + 2 * q * Real.cos t₃ + q ^ 2)
  have hsin1 : 0 < Real.sin (t₁ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin3 : 0 < Real.sin (t₃ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hD1_pos : 0 < D₁ := Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one t₁, Real.neg_one_le_cos t₁])
  have hD3_pos : 0 < D₃ := Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one t₃, Real.neg_one_le_cos t₃])
  have hct1 : Real.cos t₁ = 1 - 2 * Real.sin (t₁ / 2) ^ 2 := by
    have := Real.cos_two_mul (t₁ / 2)
    have hsc := Real.sin_sq_add_cos_sq (t₁ / 2)
    have h2 : 2 * (t₁ / 2) = t₁ := by ring
    rw [h2] at this; linarith
  have hct3 : Real.cos t₃ = 1 - 2 * Real.sin (t₃ / 2) ^ 2 := by
    have := Real.cos_two_mul (t₃ / 2)
    have hsc := Real.sin_sq_add_cos_sq (t₃ / 2)
    have h2 : 2 * (t₃ / 2) = t₃ := by ring
    rw [h2] at this; linarith
  have hTab : ‖sphericalTangent a b‖ = s * (1 + h) * Real.sin (t₁ / 2) * D₁ := by
    have hsq1 : ‖sphericalTangent a b‖ ^ 2 = (s * (1 + h) * Real.sin (t₁ / 2) * D₁) ^ 2 := by
      have hD1_sq : D₁ ^ 2 = 1 + 2 * q * Real.cos t₁ + q ^ 2 :=
        Real.sq_sqrt (by nlinarith [Real.cos_le_one t₁, Real.neg_one_le_cos t₁])
      have hd := hD_id t₁
      have hsc := Real.sin_sq_add_cos_sq (t₁ / 2)
      rw [hnorm_Tab_sq, hab, mul_pow, mul_pow, mul_pow, hD1_sq, hs_sq]
      have hrhs : (1 - h ^ 2) * (1 + h) ^ 2 * Real.sin (t₁ / 2) ^ 2 * (1 + 2 * q * Real.cos t₁ + q ^ 2) =
          4 * (1 - h ^ 2) * Real.sin (t₁ / 2) ^ 2 * (Real.cos (t₁ / 2) ^ 2 + h ^ 2 * Real.sin (t₁ / 2) ^ 2) := by
        linear_combination ((1 - h ^ 2) * Real.sin (t₁ / 2) ^ 2) * hd
      rw [hrhs, hct1]
      linear_combination (-4 * (1 - h ^ 2) * Real.sin (t₁ / 2) ^ 2) * hsc
    have hrhs_nn : 0 ≤ s * (1 + h) * Real.sin (t₁ / 2) * D₁ := by positivity
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq1
  have hTac : ‖sphericalTangent a c‖ = s * (1 + h) * Real.sin (t₃ / 2) * D₃ := by
    have hsq3 : ‖sphericalTangent a c‖ ^ 2 = (s * (1 + h) * Real.sin (t₃ / 2) * D₃) ^ 2 := by
      have hD3_sq : D₃ ^ 2 = 1 + 2 * q * Real.cos t₃ + q ^ 2 :=
        Real.sq_sqrt (by nlinarith [Real.cos_le_one t₃, Real.neg_one_le_cos t₃])
      have hd := hD_id t₃
      have hsc := Real.sin_sq_add_cos_sq (t₃ / 2)
      rw [hnorm_Tac_sq, hac, mul_pow, mul_pow, mul_pow, hD3_sq, hs_sq]
      have hrhs : (1 - h ^ 2) * (1 + h) ^ 2 * Real.sin (t₃ / 2) ^ 2 * (1 + 2 * q * Real.cos t₃ + q ^ 2) =
          4 * (1 - h ^ 2) * Real.sin (t₃ / 2) ^ 2 * (Real.cos (t₃ / 2) ^ 2 + h ^ 2 * Real.sin (t₃ / 2) ^ 2) := by
        linear_combination ((1 - h ^ 2) * Real.sin (t₃ / 2) ^ 2) * hd
      rw [hrhs, hct3]
      linear_combination (-4 * (1 - h ^ 2) * Real.sin (t₃ / 2) ^ 2) * hsc
    have hrhs_nn : 0 ≤ s * (1 + h) * Real.sin (t₃ / 2) * D₃ := by positivity
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq3
  have hcos_eq : inner ℝ (sphericalTangent a b) (sphericalTangent a c) /
      (‖sphericalTangent a b‖ * ‖sphericalTangent a c‖) =
      Real.cos (signedBaseAngle q t₁ + signedBaseAngle q t₃) := by
    have hcs1 := cos_sin_signedBaseAngle (t := t₁) hq0 hq1
    have hcs3 := cos_sin_signedBaseAngle (t := t₃) hq0 hq1
    rw [Real.cos_add, hcs1.1, hcs1.2, hcs3.1, hcs3.2, hinner_T, hab, hac, hbc, hTab, hTac]
    have h1q : 1 - q = 2 * h / (1 + h) := by dsimp [q]; field_simp [show (1 + h) ≠ 0 by linarith]; ring
    have h1pq : 1 + q = 2 / (1 + h) := by dsimp [q]; field_simp [show (1 + h) ≠ 0 by linarith]; ring
    rw [h1q, h1pq]
    have hst1 : Real.sin t₁ = 2 * Real.sin (t₁ / 2) * Real.cos (t₁ / 2) := by
      have := Real.sin_two_mul (t₁ / 2); simpa [mul_div_cancel₀] using this
    have hst3 : Real.sin t₃ = 2 * Real.sin (t₃ / 2) * Real.cos (t₃ / 2) := by
      have := Real.sin_two_mul (t₃ / 2); simpa [mul_div_cancel₀] using this
    have hnum_eq : s ^ 2 * (Real.cos t₁ * Real.cos t₃ - Real.sin t₁ * Real.sin t₃) + h ^ 2 -
        (s ^ 2 * Real.cos t₁ + h ^ 2) * (s ^ 2 * Real.cos t₃ + h ^ 2) =
        4 * s ^ 2 * Real.sin (t₁ / 2) * Real.sin (t₃ / 2) *
          (h ^ 2 * Real.sin (t₁ / 2) * Real.sin (t₃ / 2) - Real.cos (t₁ / 2) * Real.cos (t₃ / 2)) := by
      rw [hct1, hct3, hst1, hst3, hs_sq]
      ring
    rw [hnum_eq]
    have h1h_ne : (1 + h) ≠ 0 := by linarith
    dsimp only [D₁, D₃] at hD1_pos hD3_pos ⊢
    field_simp [hs_pos.ne', h1h_ne, hsin1.ne', hsin3.ne', hD1_pos.ne', hD3_pos.ne']
    ring
  have hmem := signedBaseAngle_add_mem_Ioo hq0 hq1 ht₁ ht₃ hsum
  unfold sphericalInteriorAngle InnerProductGeometry.angle
  rw [hcos_eq, Real.arccos_cos hmem.1.le hmem.2.le]

/-! ## Section 3: Main P2 theorem for an arbitrary inscribed positive spherical triangle -/

/-- For any positively oriented spherical triangle `(a, b, c)` inscribed in a small circle
of center `u` and height `h ∈ (0, 1)`, there exist cyclic central angles `t₁, t₂, t₃ > 0`
summing to `2π` that match all three geometric interior angles and the actual surface measure. -/
theorem exists_inscribed_central_angles (a b c u : UnitSphere) (h : ℝ)
    (hh0 : 0 < h) (hh1 : h < 1)
    (ha : inner ℝ u.1 a.1 = h) (hb : inner ℝ u.1 b.1 = h) (hc : inner ℝ u.1 c.1 = h)
    (hpos : IsPositiveSphericalTriangle a b c) :
    ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ t₁ + t₂ + t₃ = 2 * Real.pi ∧
      vertexInteriorAngleA a b c =
        signedBaseAngle ((1 - h) / (1 + h)) t₁ + signedBaseAngle ((1 - h) / (1 + h)) t₃ ∧
      vertexInteriorAngleB a b c =
        signedBaseAngle ((1 - h) / (1 + h)) t₁ + signedBaseAngle ((1 - h) / (1 + h)) t₂ ∧
      vertexInteriorAngleC a b c =
        signedBaseAngle ((1 - h) / (1 + h)) t₂ + signedBaseAngle ((1 - h) / (1 + h)) t₃ ∧
      (surfaceAreaMeasure (vertexSphericalTriangle a b c hpos)).toReal =
        isoscelesAreaFunction ((1 - h) / (1 + h)) t₁ +
        isoscelesAreaFunction ((1 - h) / (1 + h)) t₂ +
        isoscelesAreaFunction ((1 - h) / (1 + h)) t₃ := by
  set s := Real.sqrt (1 - h ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith)
  let proj : UnitSphere → E3 := fun p => s⁻¹ • (p.1 - h • u.1)
  have hproj_props : ∀ p : UnitSphere, inner ℝ u.1 p.1 = h →
      ‖proj p‖ = 1 ∧ inner ℝ u.1 (proj p) = 0 ∧ p.1 = s • proj p + h • u.1 := by
    intro p hp
    have huu : inner ℝ u.1 u.1 = 1 := by rw [real_inner_self_eq_norm_sq, u.2]; norm_num
    have hpu : inner ℝ p.1 u.1 = h := by rw [real_inner_comm]; exact hp
    have horth : inner ℝ u.1 (proj p) = 0 := by
      dsimp [proj]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hp, huu]
      ring
    have hnorm : ‖proj p‖ = 1 := by
      have hsq : ‖proj p‖ ^ 2 = 1 := by
        dsimp [proj]
        rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_pos hs_pos, inv_pow,
          norm_sub_sq_real, p.2, norm_smul, Real.norm_eq_abs, abs_of_pos hh0, u.2,
          real_inner_smul_right, hpu]
        field_simp [hs_pos.ne']
        nlinarith [hs_sq]
      nlinarith [norm_nonneg (proj p)]
    have hrec : p.1 = s • proj p + h • u.1 := by
      dsimp [proj]
      rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, sub_add_cancel]
    exact ⟨hnorm, horth, hrec⟩
  have hpa := hproj_props a ha
  have hpb := hproj_props b hb
  have hpc := hproj_props c hc
  set e₁ := proj a
  set e₂ := sphericalCross u.1 e₁
  have hframe := triple_eq_det e₁ e₂ u.1 hpa.1 u.2 hpa.2.1 rfl
  obtain ⟨θb, hθb0, hθb2, hvb⟩ := exists_angle_in_plane hpa.1 hframe.1 u.2 hpa.2.1
    hframe.2.2.1 rfl hpb.1 hpb.2.1
  obtain ⟨θc, hθc0, hθc2, hvc⟩ := exists_angle_in_plane hpa.1 hframe.1 u.2 hpa.2.1
    hframe.2.2.1 rfl hpc.1 hpc.2.1
  -- Compute orientation determinant ⟨a, b × c⟩
  have hdet : inner ℝ a.1 (sphericalCross b.1 c.1) =
      4 * s ^ 2 * h * Real.sin (θb / 2) * Real.sin ((θc - θb) / 2) * Real.sin (θc / 2) := by
    have ha_eq : a.1 = s • e₁ + h • u.1 := hpa.2.2
    have hb_eq : b.1 = (s * Real.cos θb) • e₁ + (s * Real.sin θb) • e₂ + h • u.1 := by
      rw [hpb.2.2, hvb, smul_add]; simp only [smul_smul]
    have hc_eq : c.1 = (s * Real.cos θc) • e₁ + (s * Real.sin θc) • e₂ + h • u.1 := by
      rw [hpc.2.2, hvc, smul_add]; simp only [smul_smul]
    have hcross_lin : ∀ (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ),
        sphericalCross (x₁ • e₁ + y₁ • e₂ + z₁ • u.1) (x₂ • e₁ + y₂ • e₂ + z₂ • u.1) =
          (y₁ * z₂ - z₁ * y₂) • e₁ + (z₁ * x₂ - x₁ * z₂) • e₂ + (x₁ * y₂ - y₁ * x₂) • u.1 := by
      intro x₁ y₁ z₁ x₂ y₂ z₂
      have hc21 : sphericalCross e₂ e₁ = -u.1 := by
        rw [sphericalCross_anticomm, hframe.2.2.2.1]
      have hcu2 : sphericalCross u.1 e₂ = -e₁ := by
        rw [sphericalCross_anticomm, hframe.2.2.2.2]
      have hc1u : sphericalCross e₁ u.1 = -e₂ :=
        sphericalCross_anticomm e₁ u.1
      simp only [sphericalCross_add_left, sphericalCross_add_right,
        sphericalCross_smul_left, sphericalCross_smul_right,
        sphericalCross_self, hframe.2.2.2.1, hframe.2.2.2.2, hc21, hcu2, hc1u,
        smul_zero, smul_neg]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
        smul_eq_mul, e₂]
      ring
    have hdet_raw : inner ℝ a.1 (sphericalCross b.1 c.1) =
        s ^ 2 * h * (Real.sin θb + Real.sin (θc - θb) - Real.sin θc) := by
      rw [ha_eq, hb_eq, hc_eq, hcross_lin]
      have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, hpa.1]; norm_num
      have huu : inner ℝ u.1 u.1 = 1 := by rw [real_inner_self_eq_norm_sq, u.2]; norm_num
      have h1u : inner ℝ e₁ u.1 = 0 := by rw [real_inner_comm]; exact hpa.2.1
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h11, huu, h1u, hpa.2.1, hframe.2.1, hframe.2.2.1,
        mul_zero, add_zero, zero_add]
      rw [Real.sin_sub]
      ring
    rw [hdet_raw]
    have htrig : Real.sin θb + Real.sin (θc - θb) - Real.sin θc =
        4 * Real.sin (θb / 2) * Real.sin ((θc - θb) / 2) * Real.sin (θc / 2) := by
      have hb2 : Real.sin θb = 2 * Real.sin (θb / 2) * Real.cos (θb / 2) := by
        have := Real.sin_two_mul (θb / 2); simpa [mul_div_cancel₀] using this
      have hc2 : Real.sin θc = 2 * Real.sin (θc / 2) * Real.cos (θc / 2) := by
        have := Real.sin_two_mul (θc / 2); simpa [mul_div_cancel₀] using this
      have hcb2 : Real.sin (θc - θb) =
          2 * Real.sin ((θc - θb) / 2) * Real.cos ((θc - θb) / 2) := by
        have := Real.sin_two_mul ((θc - θb) / 2); simpa [mul_div_cancel₀] using this
      have hs_sub : Real.sin ((θc - θb) / 2) =
          Real.sin (θc / 2) * Real.cos (θb / 2) - Real.cos (θc / 2) * Real.sin (θb / 2) := by
        have := Real.sin_sub (θc / 2) (θb / 2); simpa [sub_div] using this
      have hc_sub : Real.cos ((θc - θb) / 2) =
          Real.cos (θc / 2) * Real.cos (θb / 2) + Real.sin (θc / 2) * Real.sin (θb / 2) := by
        have := Real.cos_sub (θc / 2) (θb / 2); simpa [sub_div] using this
      rw [hb2, hc2, hcb2, hs_sub, hc_sub]
      linear_combination (-2 * Real.sin (θb / 2) * Real.cos (θb / 2)) * Real.sin_sq_add_cos_sq (θc / 2) +
        (2 * Real.sin (θc / 2) * Real.cos (θc / 2)) * Real.sin_sq_add_cos_sq (θb / 2)
    rw [htrig]; ring
  have hdet_pos : 0 < inner ℝ a.1 (sphericalCross b.1 c.1) := hpos.1
  rw [hdet] at hdet_pos
  have hθb_pos : 0 < θb := by
    by_contra hle; push Not at hle
    have h0 : θb = 0 := le_antisymm hle hθb0
    rw [h0] at hdet_pos; simp at hdet_pos
  have hθc_pos : 0 < θc := by
    by_contra hle; push Not at hle
    have h0 : θc = 0 := le_antisymm hle hθc0
    rw [h0] at hdet_pos; simp at hdet_pos
  have hsin_b : 0 < Real.sin (θb / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_c : 0 < Real.sin (θc / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_cb : 0 < Real.sin ((θc - θb) / 2) := by
    have hfac : 0 < 4 * s ^ 2 * h * Real.sin (θb / 2) * Real.sin (θc / 2) := by positivity
    nlinarith
  have hθb_lt_θc : θb < θc := by
    by_contra hle; push Not at hle
    have hnonpos : Real.sin ((θc - θb) / 2) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := (θb - θc) / 2)
        (by linarith) (by linarith)
      have hneg : (θc - θb) / 2 = -((θb - θc) / 2) := by ring
      rw [hneg, Real.sin_neg]; linarith
    linarith
  -- Compute all three interior angles once
  have hA' : vertexInteriorAngleA a b c =
      signedBaseAngle ((1 - h) / (1 + h)) θb +
      signedBaseAngle ((1 - h) / (1 + h)) (2 * Real.pi - θc) := by
    change sphericalInteriorAngle a b c = _
    exact sphericalInteriorAngle_on_circle hpa.1 hframe.1 u.2 hpa.2.1 hframe.2.1 hframe.2.2.1
      hh0 hh1 hθb_pos (by linarith) (by linarith) a b c
      hpa.2.2
      (by rw [hpb.2.2, hvb])
      (by rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_smul, sub_neg_eq_add, hpc.2.2, hvc])
  have hB' : vertexInteriorAngleB a b c =
      signedBaseAngle ((1 - h) / (1 + h)) θb +
      signedBaseAngle ((1 - h) / (1 + h)) (θc - θb) := by
    set f₁ := proj b
    set f₂ := sphericalCross u.1 f₁
    have hfb := triple_eq_det f₁ f₂ u.1 hpb.1 u.2 hpb.2.1 rfl
    have hcu2 : sphericalCross u.1 e₂ = -e₁ := by
      rw [sphericalCross_anticomm, hframe.2.2.2.2]
    have hf2_eq : f₂ = -Real.sin θb • e₁ + Real.cos θb • e₂ := by
      change sphericalCross u.1 f₁ = _
      rw [show f₁ = Real.cos θb • e₁ + Real.sin θb • e₂ from hvb,
        sphericalCross_add_right, sphericalCross_smul_right (r := Real.cos θb),
        sphericalCross_smul_right (r := Real.sin θb), hcu2]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have hvc_f : proj c = Real.cos (θc - θb) • f₁ + Real.sin (θc - θb) • f₂ := by
      rw [hvc, show f₁ = Real.cos θb • e₁ + Real.sin θb • e₂ from hvb, hf2_eq,
        Real.cos_sub, Real.sin_sub]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(Real.cos θc * e₁ i + Real.sin θc * e₂ i) * Real.sin_sq_add_cos_sq θb
    have hva_f : e₁ = Real.cos θb • f₁ - Real.sin θb • f₂ := by
      rw [show f₁ = Real.cos θb • e₁ + Real.sin θb • e₂ from hvb, hf2_eq]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -e₁ i * Real.sin_sq_add_cos_sq θb
    change sphericalInteriorAngle b c a = _
    rw [add_comm]
    exact sphericalInteriorAngle_on_circle hpb.1 hfb.1 u.2 hpb.2.1 hfb.2.1 hfb.2.2.1
      hh0 hh1 (by linarith) hθb_pos (by linarith) b c a
      hpb.2.2
      (by rw [hpc.2.2, hvc_f])
      (by rw [hpa.2.2, hva_f])
  have hC' : vertexInteriorAngleC a b c =
      signedBaseAngle ((1 - h) / (1 + h)) (θc - θb) +
      signedBaseAngle ((1 - h) / (1 + h)) (2 * Real.pi - θc) := by
    set g₁ := proj c
    set g₂ := sphericalCross u.1 g₁
    have hfc := triple_eq_det g₁ g₂ u.1 hpc.1 u.2 hpc.2.1 rfl
    have hcu2 : sphericalCross u.1 e₂ = -e₁ := by
      rw [sphericalCross_anticomm, hframe.2.2.2.2]
    have hg2_eq : g₂ = -Real.sin θc • e₁ + Real.cos θc • e₂ := by
      change sphericalCross u.1 g₁ = _
      rw [show g₁ = Real.cos θc • e₁ + Real.sin θc • e₂ from hvc,
        sphericalCross_add_right, sphericalCross_smul_right (r := Real.cos θc),
        sphericalCross_smul_right (r := Real.sin θc), hcu2]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have hva_g : e₁ = Real.cos (2 * Real.pi - θc) • g₁ + Real.sin (2 * Real.pi - θc) • g₂ := by
      rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub,
        show g₁ = Real.cos θc • e₁ + Real.sin θc • e₂ from hvc, hg2_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -e₁ i * Real.sin_sq_add_cos_sq θc
    have hvb_g : proj b = Real.cos (θc - θb) • g₁ - Real.sin (θc - θb) • g₂ := by
      rw [hvb, show g₁ = Real.cos θc • e₁ + Real.sin θc • e₂ from hvc, hg2_eq,
        Real.cos_sub, Real.sin_sub]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(Real.cos θb * e₁ i + Real.sin θb * e₂ i) * Real.sin_sq_add_cos_sq θc
    change sphericalInteriorAngle c a b = _
    rw [add_comm]
    exact sphericalInteriorAngle_on_circle hpc.1 hfc.1 u.2 hpc.2.1 hfc.2.1 hfc.2.2.1
      hh0 hh1 (by linarith) (by linarith) (by linarith) c a b
      hpc.2.2
      (by rw [hpa.2.2, hva_g])
      (by rw [hpb.2.2, hvb_g])
  refine ⟨θb, θc - θb, 2 * Real.pi - θc, hθb_pos, by linarith, by linarith, by ring,
    hA', hB', hC', ?_⟩
  rw [surfaceAreaMeasure_vertexSphericalTriangle_girard a b c hpos, hA', hB', hC']
  exact (isoscelesAreaFunction_sum_eq_girard ((1 - h) / (1 + h)) θb (θc - θb) (2 * Real.pi - θc)
    (by ring)).symm

/-- P2.3: Transfer of the two affine area-angle bounds to actual `surfaceAreaMeasure` and
geometric interior angles whenever `67 / 93 ≤ h < 1`. -/
theorem geometric_triangle_two_tangent_bounds (a b c u : UnitSphere) (h : ℝ)
    (hh_lo : 67 / 93 ≤ h) (hh1 : h < 1)
    (ha : inner ℝ u.1 a.1 = h) (hb : inner ℝ u.1 b.1 = h) (hc : inner ℝ u.1 c.1 = h)
    (hpos : IsPositiveSphericalTriangle a b c) :
    let A := (surfaceAreaMeasure (vertexSphericalTriangle a b c hpos)).toReal
    (A ≤ 353 / 500 + (4 / 25) * vertexInteriorAngleA a b c ∧
     A ≤ 303 / 200 + (-41 / 100) * vertexInteriorAngleA a b c) ∧
    (A ≤ 353 / 500 + (4 / 25) * vertexInteriorAngleB a b c ∧
     A ≤ 303 / 200 + (-41 / 100) * vertexInteriorAngleB a b c) ∧
    (A ≤ 353 / 500 + (4 / 25) * vertexInteriorAngleC a b c ∧
     A ≤ 303 / 200 + (-41 / 100) * vertexInteriorAngleC a b c) := by
  have hh0 : 0 < h := by linarith
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hsum, hA, hB, hC, hArea⟩ :=
    exists_inscribed_central_angles a b c u h hh0 hh1 ha hb hc hpos
  have hq0 : 0 < (1 - h) / (1 + h) := div_pos (by linarith) (by linarith)
  have hq_le : (1 - h) / (1 + h) ≤ 13 / 80 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  dsimp only
  rw [hArea, hA, hB, hC]
  refine ⟨⟨inscribedTriangle_L1_bound hq0 hq_le ht₁.le ht₂.le ht₃.le hsum,
           inscribedTriangle_L2_bound hq0 hq_le ht₁.le ht₂.le ht₃.le hsum⟩,
          ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := inscribedTriangle_L1_bound hq0 hq_le ht₁.le ht₃.le ht₂.le (by linarith)
    linarith
  · have h2 := inscribedTriangle_L2_bound hq0 hq_le ht₁.le ht₃.le ht₂.le (by linarith)
    linarith
  · have h1 := inscribedTriangle_L1_bound hq0 hq_le ht₂.le ht₁.le ht₃.le (by linarith)
    linarith
  · have h2 := inscribedTriangle_L2_bound hq0 hq_le ht₂.le ht₁.le ht₃.le (by linarith)
    linarith

end Geodesy.Spherical
