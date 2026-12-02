import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LeanGeodesy.Spherical.IsoscelesArea

/-!
# Integer-degree spherical covering lower bound beyond Fejes Tóth (1943)

This module formalizes an analytic-combinatorial lower bound for spherical
coverings that strictly improves L. Fejes Tóth's (1943) density bound
`arccos (cot (ω_N) / √3)` for every `N` whose average triangulation degree
`6 - 12 / N` is not an integer, instantiated concretely for `N = 9`.

The key mechanism is a pair of affine upper bounds
`Area(T) ≤ a₁ + b₁ * α` and `Area(T) ≤ a₂ + b₂ * α`
valid for every spherical triangle `T` inscribed in a circle of angular radius
`r ≤ R₀` (including triangles whose circumcenter lies outside `T`) and every
interior angle `α` of `T`. Summing over the incident triangles at each vertex
and using integrality of the vertex degree `d_v ∈ ℕ` forces a strict gap beyond
Fejes Tóth's bound.

For `N = 9` and `q₀ = 13 / 80` (`cos R₀ = 67 / 93`, `R₀ ≈ 43.910° > 43.9°`,
exceeding Fejes Tóth's `≈ 43.616°` by more than `0.29°`), we prove that no
9-vertex inscribed spherical triangulation of circumradius `≤ arccos (67 / 93)`
exists.
-/

namespace Geodesy.Spherical

open Real

/-! ## Section 1: Global properties of `isoscelesAreaFunction` -/

/-- Odd symmetry about `π`: `f_q (2π - t) = - f_q t`. -/
theorem isoscelesAreaFunction_two_pi_sub (q t : ℝ) :
    isoscelesAreaFunction q (2 * Real.pi - t) = -isoscelesAreaFunction q t := by
  unfold isoscelesAreaFunction
  rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  have h : q * -Real.sin t / (1 + q * Real.cos t) =
      -(q * Real.sin t / (1 + q * Real.cos t)) := by ring
  rw [h, Real.arctan_neg]
  ring

/-- The derivative `f_q'` is antitone on `[0, π]`. -/
theorem antitoneOn_deriv_isoscelesAreaFunction {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    AntitoneOn (deriv (isoscelesAreaFunction q)) (Set.Icc 0 Real.pi) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
  · intro x _
    exact (hasDerivAt_deriv_isoscelesAreaFunction hq hq1).continuousAt.continuousWithinAt
  · intro x _
    exact (hasDerivAt_deriv_isoscelesAreaFunction hq hq1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [deriv_deriv_isoscelesAreaFunction hq hq1]
    have hx' : x ∈ Set.Icc 0 Real.pi := interior_subset hx
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2
    have hq2 : q ^ 2 < 1 := by nlinarith [sq_nonneg (1 - q)]
    have hcoef : 0 ≤ 2 * q * (1 - q ^ 2) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)

/-- For a concave function `f_q` on `[0, π]`, shifting a fixed-length interval `[x, x + L]`
to the right increases `f_q x - f_q (x + L)`. -/
private theorem isoscelesAreaFunction_sub_le_end {q x L : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (hx : 0 ≤ x) (hL : 0 ≤ L) (hxL : x + L ≤ Real.pi) :
    isoscelesAreaFunction q x - isoscelesAreaFunction q (x + L) ≤
      isoscelesAreaFunction q (Real.pi - L) := by
  let h : ℝ → ℝ := fun u => isoscelesAreaFunction q u - isoscelesAreaFunction q (u + L)
  have hmono : MonotoneOn h (Set.Icc 0 (Real.pi - L)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi - L))
    · intro u _
      exact ((hasDerivAt_isoscelesAreaFunction hq hq1).continuousAt.sub
        ((hasDerivAt_isoscelesAreaFunction hq hq1).comp u
          ((hasDerivAt_id u).add_const L)).continuousAt).continuousWithinAt
    · intro u _
      exact ((hasDerivAt_isoscelesAreaFunction hq hq1).differentiableAt.sub
        ((hasDerivAt_isoscelesAreaFunction hq hq1).comp u
          ((hasDerivAt_id u).add_const L)).differentiableAt).differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc 0 (Real.pi - L) := interior_subset hu
      have hd1 : HasDerivAt (isoscelesAreaFunction q)
          (deriv (isoscelesAreaFunction q) u) u :=
        (hasDerivAt_isoscelesAreaFunction hq hq1).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun v => isoscelesAreaFunction q (v + L))
          (deriv (isoscelesAreaFunction q) (u + L)) u := by
        have hcomp := ((hasDerivAt_isoscelesAreaFunction (t := u + L) hq hq1).differentiableAt.hasDerivAt).comp u
          ((hasDerivAt_id u).add_const L)
        simpa [Function.comp_def] using hcomp
      have hdh : deriv h u =
          deriv (isoscelesAreaFunction q) u - deriv (isoscelesAreaFunction q) (u + L) :=
        (hd1.sub hd2).deriv
      rw [hdh]
      have hant := antitoneOn_deriv_isoscelesAreaFunction hq hq1
        (a := u) (b := u + L)
        ⟨hu'.1, by linarith [hu'.2, hL]⟩ ⟨by linarith [hu'.1, hL], by linarith [hu'.2]⟩
        (by linarith [hL])
      linarith
  have hle := hmono ⟨hx, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hend : h (Real.pi - L) = isoscelesAreaFunction q (Real.pi - L) := by
    simp [h, isoscelesAreaFunction_pi]
  linarith

/-- Global two-angle Jensen inequality for `isoscelesAreaFunction`, covering both
acute and obtuse central angles (`t₁, t₃ ∈ [0, 2π]`, `t₁ + t₃ ≤ 2π`). -/
theorem isoscelesAreaFunction_pair_jensen {q t₁ t₃ : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (ht₁0 : 0 ≤ t₁) (ht₃0 : 0 ≤ t₃) (hsum : t₁ + t₃ ≤ 2 * Real.pi) :
    isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₃ ≤
      2 * isoscelesAreaFunction q ((t₁ + t₃) / 2) := by
  by_cases h1 : t₁ ≤ Real.pi
  · by_cases h3 : t₃ ≤ Real.pi
    · have hc := concaveOn_isoscelesAreaFunction hq hq1
      have hj := hc.2 ⟨ht₁0, h1⟩ ⟨ht₃0, h3⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (1 / 2 : ℝ) • t₁ + (1 / 2 : ℝ) • t₃ = (t₁ + t₃) / 2 := by
        simp [smul_eq_mul]; ring
      rw [hmid] at hj
      simp only [smul_eq_mul] at hj
      linarith
    · push Not at h3
      set u₃ := 2 * Real.pi - t₃
      have hu₃_ge : t₁ ≤ u₃ := by linarith
      have hu₃_le : u₃ ≤ Real.pi := by linarith
      have hf3 : isoscelesAreaFunction q t₃ = -isoscelesAreaFunction q u₃ := by
        have ht3_eq : t₃ = 2 * Real.pi - u₃ := by ring
        rw [ht3_eq, isoscelesAreaFunction_two_pi_sub]
      rw [hf3]
      have hsub := isoscelesAreaFunction_sub_le_end (x := t₁) (L := u₃ - t₁) hq hq1
        ht₁0 (by linarith) (by linarith)
      have harg : t₁ + (u₃ - t₁) = u₃ := by ring
      rw [harg] at hsub
      have hc := concaveOn_isoscelesAreaFunction hq hq1
      have hmem : Real.pi - (u₃ - t₁) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      have hmid := hc.2 hmem ⟨Real.pi_pos.le, le_rfl⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpt : (1 / 2 : ℝ) • (Real.pi - (u₃ - t₁)) + (1 / 2 : ℝ) • Real.pi =
          (t₁ + t₃) / 2 := by
        simp only [smul_eq_mul, u₃]; ring
      rw [hpt, isoscelesAreaFunction_pi] at hmid
      simp only [smul_eq_mul] at hmid
      linarith
  · push Not at h1
    set u₁ := 2 * Real.pi - t₁
    have hu₁_ge : t₃ ≤ u₁ := by linarith
    have hu₁_le : u₁ ≤ Real.pi := by linarith
    have hf1 : isoscelesAreaFunction q t₁ = -isoscelesAreaFunction q u₁ := by
      have ht1_eq : t₁ = 2 * Real.pi - u₁ := by ring
      rw [ht1_eq, isoscelesAreaFunction_two_pi_sub]
    rw [hf1]
    have hsub := isoscelesAreaFunction_sub_le_end (x := t₃) (L := u₁ - t₃) hq hq1
      ht₃0 (by linarith) (by linarith)
    have harg : t₃ + (u₁ - t₃) = u₁ := by ring
    rw [harg] at hsub
    have hc := concaveOn_isoscelesAreaFunction hq hq1
    have hmem : Real.pi - (u₁ - t₃) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have hmid := hc.2 hmem ⟨Real.pi_pos.le, le_rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (Real.pi - (u₁ - t₃)) + (1 / 2 : ℝ) • Real.pi =
        (t₁ + t₃) / 2 := by
      simp only [smul_eq_mul, u₁]; ring
    rw [hpt, isoscelesAreaFunction_pi] at hmid
    simp only [smul_eq_mul] at hmid
    linarith

/-- Monotonicity of `isoscelesAreaFunction q t` in `q ∈ (0, 1)` for `t ∈ [0, π]`. -/
theorem isoscelesAreaFunction_mono_q {q₁ q₂ t : ℝ}
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ < 1)
    (ht : t ∈ Set.Icc 0 Real.pi) :
    isoscelesAreaFunction q₁ t ≤ isoscelesAreaFunction q₂ t := by
  unfold isoscelesAreaFunction
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.arctan_mono
  have hd1 : 0 < 1 + q₁ * Real.cos t := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  have hd2 : 0 < 1 + q₂ * Real.cos t := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  rw [div_le_div_iff₀ hd1 hd2]
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  nlinarith

/-- Derivative of `q ↦ isoscelesAreaFunction q t` for fixed `t`. -/
theorem hasDerivAt_isoscelesAreaFunction_q {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun x => isoscelesAreaFunction x t)
      (2 * Real.sin t / (1 + 2 * q * Real.cos t + q ^ 2)) q := by
  have hden : 0 < 1 + q * Real.cos t := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  have hnum : HasDerivAt (fun x : ℝ => x * Real.sin t) (Real.sin t) q := by
    simpa using (hasDerivAt_id q).mul_const (Real.sin t)
  have hden' : HasDerivAt (fun x : ℝ => 1 + x * Real.cos t) (Real.cos t) q := by
    simpa using ((hasDerivAt_id q).mul_const (Real.cos t)).const_add 1
  have hg := hnum.div hden' hden.ne'
  have hf := ((Real.hasDerivAt_arctan _).comp q hg).const_mul 2
  have hD : 1 + 2 * q * Real.cos t + q ^ 2 =
      (1 + q * Real.cos t) ^ 2 + q ^ 2 * Real.sin t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hDpos : 0 < 1 + 2 * q * Real.cos t + q ^ 2 := by rw [hD]; positivity
  convert hf using 1
  · funext x; rfl
  · dsimp
    field_simp [hden.ne', hDpos.ne']
    rw [hD]
    ring

/-- Monotonicity in `q ∈ (0, 1/5]` of `(2 - b) * f_q (u / 2) - f_q u` when `b ≤ -1/4`
and `u ∈ [0, π]`. Used to reduce the obtuse case (`t₂ > π`) to `q = q₀`. -/
theorem obtuse_combo_mono_q {b q₁ q₂ u : ℝ}
    (hb : b ≤ -1 / 4) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1 / 5)
    (hu : u ∈ Set.Icc 0 Real.pi) :
    (2 - b) * isoscelesAreaFunction q₁ (u / 2) - isoscelesAreaFunction q₁ u ≤
      (2 - b) * isoscelesAreaFunction q₂ (u / 2) - isoscelesAreaFunction q₂ u := by
  let F : ℝ → ℝ := fun x =>
    (2 - b) * isoscelesAreaFunction x (u / 2) - isoscelesAreaFunction x u
  have hmono : MonotoneOn F (Set.Icc q₁ q₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc q₁ q₂)
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hq₁ hx.1
      have hx1 : x < 1 := by linarith [hx.2, hq₂]
      exact (((hasDerivAt_isoscelesAreaFunction_q hx0 hx1).const_mul (2 - b)).sub
        (hasDerivAt_isoscelesAreaFunction_q hx0 hx1)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc q₁ q₂ := interior_subset hx
      have hx0 : 0 < x := lt_of_lt_of_le hq₁ hx'.1
      have hx1 : x < 1 := by linarith [hx'.2, hq₂]
      exact (((hasDerivAt_isoscelesAreaFunction_q hx0 hx1).const_mul (2 - b)).sub
        (hasDerivAt_isoscelesAreaFunction_q hx0 hx1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc q₁ q₂ := interior_subset hx
      have hx0 : 0 < x := lt_of_lt_of_le hq₁ hx'.1
      have hx1 : x < 1 := by linarith [hx'.2, hq₂]
      have hF : HasDerivAt F
          ((2 - b) * (2 * Real.sin (u / 2) / (1 + 2 * x * Real.cos (u / 2) + x ^ 2)) -
            2 * Real.sin u / (1 + 2 * x * Real.cos u + x ^ 2)) x :=
        ((hasDerivAt_isoscelesAreaFunction_q (t := u / 2) hx0 hx1).const_mul (2 - b)).sub
          (hasDerivAt_isoscelesAreaFunction_q (t := u) hx0 hx1)
      rw [hF.deriv]
      have hD1 : 0 < 1 + 2 * x * Real.cos (u / 2) + x ^ 2 := by
        nlinarith [Real.cos_le_one (u / 2), Real.neg_one_le_cos (u / 2)]
      have hD2 : 0 < 1 + 2 * x * Real.cos u + x ^ 2 := by
        nlinarith [Real.cos_le_one u, Real.neg_one_le_cos u]
      have hsin_half : 0 ≤ Real.sin (u / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])
      have hsin_u : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
        have := Real.sin_two_mul (u / 2)
        simpa [mul_div_cancel₀] using this
      have hcos_half : 0 ≤ Real.cos (u / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩
      have hcos_half_le : Real.cos (u / 2) ≤ 1 := Real.cos_le_one (u / 2)
      have hcos_u : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (u / 2)
        simpa [mul_div_cancel₀] using this
      rw [hsin_u, hcos_u]
      have hsub : 0 ≤ (2 - b) * (1 + 2 * x * (2 * Real.cos (u / 2) ^ 2 - 1) + x ^ 2) -
          2 * Real.cos (u / 2) * (1 + 2 * x * Real.cos (u / 2) + x ^ 2) := by
        have h1 : 0 ≤ (1 - Real.cos (u / 2)) * ((1 - x) ^ 2 - 2 * x * Real.cos (u / 2)) := by
          apply mul_nonneg (by linarith)
          nlinarith [hx0, hq₂, hx'.2, hcos_half, hcos_half_le]
        have h2 : 0 ≤ (-b) * (1 + 2 * x * (2 * Real.cos (u / 2) ^ 2 - 1) + x ^ 2) := by
          apply mul_nonneg (by linarith)
          rw [← hcos_u]; exact hD2.le
        nlinarith
      have hcomb :
          (2 - b) * (2 * Real.sin (u / 2) / (1 + 2 * x * Real.cos (u / 2) + x ^ 2)) -
          2 * (2 * Real.sin (u / 2) * Real.cos (u / 2)) /
            (1 + 2 * x * (2 * Real.cos (u / 2) ^ 2 - 1) + x ^ 2) =
          2 * Real.sin (u / 2) *
            ((2 - b) * (1 + 2 * x * (2 * Real.cos (u / 2) ^ 2 - 1) + x ^ 2) -
              2 * Real.cos (u / 2) * (1 + 2 * x * Real.cos (u / 2) + x ^ 2)) /
            ((1 + 2 * x * Real.cos (u / 2) + x ^ 2) *
              (1 + 2 * x * (2 * Real.cos (u / 2) ^ 2 - 1) + x ^ 2)) := by
        have hD2' : 1 + 2 * x * (2 * Real.cos (u / 2) ^ 2 - 1) + x ^ 2 ≠ 0 := by
          rw [← hcos_u]; exact hD2.ne'
        field_simp [hD1.ne', hD2']
      rw [hcomb]
      apply div_nonneg
      · exact mul_nonneg (by linarith) hsub
      · rw [← hcos_u]
        exact mul_nonneg hD1.le hD2.le
  exact hmono ⟨le_rfl, hq₁₂⟩ ⟨hq₁₂, le_rfl⟩ hq₁₂

/-! ## Section 2: Elementary `arctan` and `cos` bounds and the 1D envelope `G` -/

/-- Alternating Taylor upper bound: for `0 ≤ x`, `arctan x ≤ x - x^3 / 3 + x^5 / 5`. -/
theorem arctan_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  let g : ℝ → ℝ := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t
  have hg : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _
      exact (((((hasDerivAt_id t).sub (((hasDerivAt_pow 3 t).div_const 3))).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub (Real.hasDerivAt_arctan t)).continuousAt).continuousWithinAt
    · intro t _
      exact (((((hasDerivAt_id t).sub (((hasDerivAt_pow 3 t).div_const 3))).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub (Real.hasDerivAt_arctan t)).differentiableAt).differentiableWithinAt
    · intro t _
      have hd : HasDerivAt g ((1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5) - 1 / (1 + t ^ 2)) t := by
        convert (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub (Real.hasDerivAt_arctan t) using 1
        funext u; rfl
      rw [hd.deriv]
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have heq : (1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5) - 1 / (1 + t ^ 2) =
          t ^ 6 / (1 + t ^ 2) := by
        field_simp [hpos.ne']
        ring
      rw [heq]
      positivity
  have hle := hg (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, Real.arctan_zero] at hle
  linarith

/-- Alternating Taylor lower bound: for `0 ≤ x`, `x - x^3 / 3 + x^5 / 5 - x^7 / 7 ≤ arctan x`. -/
theorem poly7_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  let g : ℝ → ℝ := fun t => Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
  have hg : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _
      exact (((Real.hasDerivAt_arctan t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7))).continuousAt).continuousWithinAt
    · intro t _
      exact (((Real.hasDerivAt_arctan t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7))).differentiableAt).differentiableWithinAt
    · intro t _
      have hd : HasDerivAt g
          (1 / (1 + t ^ 2) - (1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5 - 7 * t ^ 6 / 7)) t := by
        convert (Real.hasDerivAt_arctan t).sub
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
            ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)) using 1
        funext u; rfl
      rw [hd.deriv]
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have heq : 1 / (1 + t ^ 2) - (1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5 - 7 * t ^ 6 / 7) =
          t ^ 8 / (1 + t ^ 2) := by
        field_simp [hpos.ne']
        ring
      rw [heq]
      positivity
  have hle := hg (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, Real.arctan_zero] at hle
  linarith

/-- Alternating Taylor upper bound of degree 9 for `0 ≤ x`. -/
theorem arctan_le_poly9 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  let g : ℝ → ℝ := fun t =>
    (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) - Real.arctan t
  have hg : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _
      exact (((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)).sub (Real.hasDerivAt_arctan t)).continuousAt).continuousWithinAt
    · intro t _
      exact (((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)).add
        ((hasDerivAt_pow 9 t).div_const 9)).sub (Real.hasDerivAt_arctan t)).differentiableAt).differentiableWithinAt
    · intro t _
      have hd : HasDerivAt g
          ((1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5 - 7 * t ^ 6 / 7 + 9 * t ^ 8 / 9) -
            1 / (1 + t ^ 2)) t := by
        convert (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub ((hasDerivAt_pow 7 t).div_const 7)).add
          ((hasDerivAt_pow 9 t).div_const 9)).sub (Real.hasDerivAt_arctan t) using 1
        funext u; rfl
      rw [hd.deriv]
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have heq : (1 - 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5 - 7 * t ^ 6 / 7 + 9 * t ^ 8 / 9) -
          1 / (1 + t ^ 2) = t ^ 10 / (1 + t ^ 2) := by
        field_simp [hpos.ne']
        ring
      rw [heq]
      positivity
  have hle := hg (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, Real.arctan_zero] at hle
  linarith

/-- One-dimensional envelope `G_{q, b}(t) = (2 - b) f_q(π - t/2) + f_q(t) - (b / 2) t`. -/
noncomputable def envelopeG (q b t : ℝ) : ℝ :=
  (2 - b) * isoscelesAreaFunction q (Real.pi - t / 2) +
    isoscelesAreaFunction q t - (b / 2) * t

/-- Rational numerator of `G'_{q, b}(t) - shift` in terms of `c = cos (t / 2)`. -/
def envelopeGDerivNum (q b shift c : ℝ) : ℝ :=
  -2 * (2 - b) * q * (q - c) * (1 + 2 * q * (2 * c ^ 2 - 1) + q ^ 2) +
    4 * q * (2 * c ^ 2 - 1 + q) * (1 - 2 * q * c + q ^ 2) -
    (b + 2 * shift) * (1 - 2 * q * c + q ^ 2) * (1 + 2 * q * (2 * c ^ 2 - 1) + q ^ 2)

/-- Derivative of `t ↦ envelopeG q b t - shift * t` expressed via `envelopeGDerivNum`. -/
theorem hasDerivAt_envelopeG_sub {q b shift t : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun x => envelopeG q b x - shift * x)
      (envelopeGDerivNum q b shift (Real.cos (t / 2)) /
        (2 * (1 - 2 * q * Real.cos (t / 2) + q ^ 2) *
          (1 + 2 * q * (2 * Real.cos (t / 2) ^ 2 - 1) + q ^ 2))) t := by
  have hd_arg : HasDerivAt (fun x : ℝ => Real.pi - x / 2) (-1 / 2) t := by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    convert h1.const_sub Real.pi using 1
    ring
  have hd1 := (hasDerivAt_isoscelesAreaFunction (t := Real.pi - t / 2) hq hq1).comp t hd_arg
  have hd1' : HasDerivAt (fun x => (2 - b) * isoscelesAreaFunction q (Real.pi - x / 2))
      ((2 - b) * (2 * q * (Real.cos (Real.pi - t / 2) + q) /
        (1 + 2 * q * Real.cos (Real.pi - t / 2) + q ^ 2) * (-1 / 2))) t :=
    hd1.const_mul (2 - b)
  have hd2 := hasDerivAt_isoscelesAreaFunction (t := t) hq hq1
  have hd3 : HasDerivAt (fun x : ℝ => (b / 2) * x) (b / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (b / 2)
  have hd4 : HasDerivAt (fun x : ℝ => shift * x) shift t := by
    simpa using (hasDerivAt_id t).const_mul shift
  have htot := ((hd1'.add hd2).sub hd3).sub hd4
  convert htot using 1
  · funext x; rfl
  · set c := Real.cos (t / 2)
    have hcos_pi : Real.cos (Real.pi - t / 2) = -c := Real.cos_pi_sub (t / 2)
    have hcos_t : Real.cos t = 2 * c ^ 2 - 1 := by
      have := Real.cos_two_mul (t / 2)
      simpa [mul_div_cancel₀, c] using this
    rw [hcos_pi, hcos_t]
    have hD1 : 0 < 1 - 2 * q * c + q ^ 2 := by
      nlinarith [Real.cos_le_one (t / 2), Real.neg_one_le_cos (t / 2)]
    have hD2 : 0 < 1 + 2 * q * (2 * c ^ 2 - 1) + q ^ 2 := by
      rw [← hcos_t]
      nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    have hD1' : 1 + 2 * q * -c + q ^ 2 = 1 - 2 * q * c + q ^ 2 := by ring
    rw [hD1']
    unfold envelopeGDerivNum
    field_simp [hD1.ne', hD2.ne']
    ring

/-! ### Bernstein sign certificates for `q₀ = 13 / 80` -/

private theorem bernstein_L1_hi {c : ℝ} (hc1 : (3 : ℝ) / 5 ≤ c) (hc2 : c ≤ 1) :
    0 ≤ envelopeGDerivNum (13 / 80) (4 / 25) 0 c := by
  have h1 : 0 ≤ c - 3 / 5 := by linarith
  have h2 : 0 ≤ 1 - c := by linarith
  have heq : envelopeGDerivNum (13 / 80) (4 / 25) 0 c =
      (72697077 / 32768000 : ℝ) * (1 - c) ^ 4 +
      (332554701 / 8192000 : ℝ) * (c - 3 / 5) * (1 - c) ^ 3 +
      (1896473391 / 16384000 : ℝ) * (c - 3 / 5) ^ 2 * (1 - c) ^ 2 +
      (194301273 / 1638400 : ℝ) * (c - 3 / 5) ^ 3 * (1 - c) +
      (270120081 / 6553600 : ℝ) * (c - 3 / 5) ^ 4 := by
    unfold envelopeGDerivNum; ring
  rw [heq]; positivity

private theorem bernstein_L1_lo {c : ℝ} (hc1 : (-1 : ℝ) ≤ c) (hc2 : c ≤ 160 / 281) :
    envelopeGDerivNum (13 / 80) (4 / 25) 0 c ≤ 0 := by
  have h1 : 0 ≤ c + 1 := by linarith
  have h2 : 0 ≤ 160 / 281 - c := by linarith
  have heq : -envelopeGDerivNum (13 / 80) (4 / 25) 0 c =
      (12444720979397437 / 358616740608000000 : ℝ) * (160 / 281 - c) ^ 4 +
      (51781580691789497 / 89654185152000000 : ℝ) * (c + 1) * (160 / 281 - c) ^ 3 +
      (20953863896516279 / 19923152256000000 : ℝ) * (c + 1) ^ 2 * (160 / 281 - c) ^ 2 +
      (45684753972675457 / 89654185152000000 : ℝ) * (c + 1) ^ 3 * (160 / 281 - c) +
      (251067541169357 / 358616740608000000 : ℝ) * (c + 1) ^ 4 := by
    unfold envelopeGDerivNum; ring
  linarith [show 0 ≤ -envelopeGDerivNum (13 / 80) (4 / 25) 0 c by rw [heq]; positivity]

private theorem bernstein_L1_mid {c : ℝ} (hc1 : (160 : ℝ) / 281 ≤ c) (hc2 : c ≤ 3 / 5) :
    0 ≤ envelopeGDerivNum (13 / 80) (4 / 25) (-1 / 100) c := by
  have h1 : 0 ≤ c - 160 / 281 := by linarith
  have h2 : 0 ≤ 3 / 5 - c := by linarith
  have heq : envelopeGDerivNum (13 / 80) (4 / 25) (-1 / 100) c =
      (141756034524348249 / 11202727116800 : ℝ) * (3 / 5 - c) ^ 4 +
      (333771494922492801 / 2800681779200 : ℝ) * (c - 160 / 281) * (3 / 5 - c) ^ 3 +
      (7921804275207336199 / 28006817792000 : ℝ) * (c - 160 / 281) ^ 2 * (3 / 5 - c) ^ 2 +
      (3624010090829228853 / 14003408896000 : ℝ) * (c - 160 / 281) ^ 3 * (3 / 5 - c) +
      (4619081538730357789 / 56013635584000 : ℝ) * (c - 160 / 281) ^ 4 := by
    unfold envelopeGDerivNum; ring
  rw [heq]; positivity

private theorem bernstein_L2_hi {c : ℝ} (hc1 : (12 : ℝ) / 37 ≤ c) (hc2 : c ≤ 1) :
    0 ≤ envelopeGDerivNum (13 / 80) (-41 / 100) 0 c := by
  have h1 : 0 ≤ c - 12 / 37 := by linarith
  have h2 : 0 ≤ 1 - c := by linarith
  have heq : envelopeGDerivNum (13 / 80) (-41 / 100) 0 c =
      (98368336211319 / 1600000000000000 : ℝ) * (1 - c) ^ 4 +
      (2201788789787319 / 400000000000000 : ℝ) * (c - 12 / 37) * (1 - c) ^ 3 +
      (15588151608789957 / 800000000000000 : ℝ) * (c - 12 / 37) ^ 2 * (1 - c) ^ 2 +
      (9081153575639319 / 400000000000000 : ℝ) * (c - 12 / 37) ^ 3 * (1 - c) +
      (13857097907915319 / 1600000000000000 : ℝ) * (c - 12 / 37) ^ 4 := by
    unfold envelopeGDerivNum; ring
  rw [heq]; positivity

private theorem bernstein_L2_mid {c : ℝ} (hc1 : (155 : ℝ) / 493 ≤ c) (hc2 : c ≤ 12 / 37) :
    0 ≤ envelopeGDerivNum (13 / 80) (-41 / 100) (-1 / 100) c := by
  have h1 : 0 ≤ c - 155 / 493 := by linarith
  have h2 : 0 ≤ 12 / 37 - c := by linarith
  have heq : envelopeGDerivNum (13 / 80) (-41 / 100) (-1 / 100) c =
      (4997919637838342995301961 / 4396167663616000000 : ℝ) * (12 / 37 - c) ^ 4 +
      (6791530501540762336040601 / 1099041915904000000 : ℝ) * (c - 155 / 493) * (12 / 37 - c) ^ 3 +
      (25789681090226923759297243 / 2198083831808000000 : ℝ) * (c - 155 / 493) ^ 2 * (12 / 37 - c) ^ 2 +
      (10413008755480495440839001 / 1099041915904000000 : ℝ) * (c - 155 / 493) ^ 3 * (12 / 37 - c) +
      (12240875209792840593621961 / 4396167663616000000 : ℝ) * (c - 155 / 493) ^ 4 := by
    unfold envelopeGDerivNum; ring
  rw [heq]; positivity

private theorem bernstein_L2_neg {c : ℝ} (hc1 : (-73 : ℝ) / 100 ≤ c) (hc2 : c ≤ 155 / 493) :
    envelopeGDerivNum (13 / 80) (-41 / 100) 0 c ≤ 0 := by
  have h1 : 0 ≤ c + 73 / 100 := by linarith
  have h2 : 0 ≤ 155 / 493 - c := by linarith
  have heq : -envelopeGDerivNum (13 / 80) (-41 / 100) 0 c =
      (2329104751558360091 / 1332797058703991208960 : ℝ) * (155 / 493 - c) ^ 4 +
      (468507082359274921733 / 333199264675997802240 : ℝ) * (c + 73 / 100) * (155 / 493 - c) ^ 3 +
      (624096199103470653161 / 222132843117331868160 : ℝ) * (c + 73 / 100) ^ 2 * (155 / 493 - c) ^ 2 +
      (93819290996829110875 / 66639852935199560448 : ℝ) * (c + 73 / 100) ^ 3 * (155 / 493 - c) +
      (701570000259925075 / 266559411740798241792 : ℝ) * (c + 73 / 100) ^ 4 := by
    unfold envelopeGDerivNum; ring
  linarith [show 0 ≤ -envelopeGDerivNum (13 / 80) (-41 / 100) 0 c by rw [heq]; positivity]

private theorem bernstein_L2_tail {c : ℝ} (hc1 : (-1 : ℝ) ≤ c) (hc2 : c ≤ -37 / 50) :
    0 ≤ envelopeGDerivNum (13 / 80) (-41 / 100) 0 c := by
  have h1 : 0 ≤ c + 1 := by linarith
  have h2 : 0 ≤ -37 / 50 - c := by linarith
  have heq : envelopeGDerivNum (13 / 80) (-41 / 100) 0 c =
      (55239216975 / 467943424 : ℝ) * (-37 / 50 - c) ^ 4 +
      (39148781055 / 116985856 : ℝ) * (c + 1) * (-37 / 50 - c) ^ 3 +
      (372268546521 / 1169858560 : ℝ) * (c + 1) ^ 2 * (-37 / 50 - c) ^ 2 +
      (61232915571 / 584929280 : ℝ) * (c + 1) ^ 3 * (-37 / 50 - c) +
      (7174105467 / 2339717120 : ℝ) * (c + 1) ^ 4 := by
    unfold envelopeGDerivNum; ring
  rw [heq]; positivity

private theorem bernstein_L2_dip {c : ℝ} (hc1 : (-37 : ℝ) / 50 ≤ c) (hc2 : c ≤ -73 / 100) :
    envelopeGDerivNum (13 / 80) (-41 / 100) (1 / 100) c ≤ 0 := by
  have h1 : 0 ≤ c + 37 / 50 := by linarith
  have h2 : 0 ≤ -73 / 100 - c := by linarith
  have heq : -envelopeGDerivNum (13 / 80) (-41 / 100) (1 / 100) c =
      (32714871579 / 25600 : ℝ) * (-73 / 100 - c) ^ 4 +
      (42910809227 / 6400 : ℝ) * (c + 37 / 50) * (-73 / 100 - c) ^ 3 +
      (159127931911 / 12800 : ℝ) * (c + 37 / 50) ^ 2 * (-73 / 100 - c) ^ 2 +
      (12622074621 / 1280 : ℝ) * (c + 37 / 50) ^ 3 * (-73 / 100 - c) +
      (73113993927 / 25600 : ℝ) * (c + 37 / 50) ^ 4 := by
    unfold envelopeGDerivNum; ring
  linarith [show 0 ≤ -envelopeGDerivNum (13 / 80) (-41 / 100) (1 / 100) c by rw [heq]; positivity]

/-! ### Monotonicity helpers and exact rational evaluation at Pythagorean angles -/

private theorem envelopeG_sub_monoOn {q b shift t₁ t₂ : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (hnonneg : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ envelopeGDerivNum q b shift (Real.cos (t / 2))) :
    MonotoneOn (fun x => envelopeG q b x - shift * x) (Set.Icc t₁ t₂) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
  · intro t _
    exact (hasDerivAt_envelopeG_sub hq hq1).continuousAt.continuousWithinAt
  · intro t _
    exact (hasDerivAt_envelopeG_sub hq hq1).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_envelopeG_sub hq hq1).deriv]
    have hD1 : 0 < 1 - 2 * q * Real.cos (t / 2) + q ^ 2 := by
      nlinarith [Real.cos_le_one (t / 2), Real.neg_one_le_cos (t / 2)]
    have hD2 : 0 < 1 + 2 * q * (2 * Real.cos (t / 2) ^ 2 - 1) + q ^ 2 := by
      have hcos_t : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (t / 2); simpa [mul_div_cancel₀] using this
      rw [← hcos_t]
      nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    exact div_nonneg (hnonneg t (interior_subset ht)) (by positivity)

private theorem envelopeG_sub_antiOn {q b shift t₁ t₂ : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (hnonpos : ∀ t ∈ Set.Icc t₁ t₂, envelopeGDerivNum q b shift (Real.cos (t / 2)) ≤ 0) :
    AntitoneOn (fun x => envelopeG q b x - shift * x) (Set.Icc t₁ t₂) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
  · intro t _
    exact (hasDerivAt_envelopeG_sub hq hq1).continuousAt.continuousWithinAt
  · intro t _
    exact (hasDerivAt_envelopeG_sub hq hq1).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_envelopeG_sub hq hq1).deriv]
    have hD1 : 0 < 1 - 2 * q * Real.cos (t / 2) + q ^ 2 := by
      nlinarith [Real.cos_le_one (t / 2), Real.neg_one_le_cos (t / 2)]
    have hD2 : 0 < 1 + 2 * q * (2 * Real.cos (t / 2) ^ 2 - 1) + q ^ 2 := by
      have hcos_t : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (t / 2); simpa [mul_div_cancel₀] using this
      rw [← hcos_t]
      nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    exact div_nonpos_of_nonpos_of_nonneg (hnonpos t (interior_subset ht)) (by positivity)

private theorem cos_arctan_pythagorean {c s : ℝ} (hc : 0 < c) (hsq : c ^ 2 + s ^ 2 = 1) :
    Real.cos (Real.arctan (s / c)) = c := by
  rw [Real.cos_arctan]
  have h1 : 1 + (s / c) ^ 2 = (1 / c) ^ 2 := by
    field_simp [hc.ne']
    linarith
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp [hc.ne']

private theorem sin_arctan_pythagorean {c s : ℝ} (hc : 0 < c) (hsq : c ^ 2 + s ^ 2 = 1) :
    Real.sin (Real.arctan (s / c)) = s := by
  rw [Real.sin_arctan]
  have h1 : 1 + (s / c) ^ 2 = (1 / c) ^ 2 := by
    field_simp [hc.ne']
    linarith
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp [hc.ne']

private theorem two_arctan_eq_pi_sub {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    2 * Real.arctan (s / c) = Real.pi - 2 * Real.arctan (c / s) := by
  have hinv : Real.arctan (s / c) = Real.pi / 2 - Real.arctan (c / s) := by
    have h := Real.arctan_inv_of_pos (div_pos hs hc)
    rw [inv_div] at h
    linarith
  linarith

/-- Global 1D bound for the first tangent line (`b₁ = 4 / 25`, `a₁ = 353 / 500`) at `q₀ = 13 / 80`. -/
theorem envelopeG_L1_le {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * Real.pi) :
    envelopeG (13 / 80) (4 / 25) t ≤ 353 / 500 := by
  have hq0 : (0 : ℝ) < 13 / 80 := by norm_num
  have hq1 : (13 : ℝ) / 80 < 1 := by norm_num
  set t1R := 2 * Real.arctan ((4 / 5 : ℝ) / (3 / 5))
  set t1L := 2 * Real.arctan ((231 / 281 : ℝ) / (160 / 281))
  have hc1R : Real.cos (t1R / 2) = 3 / 5 := by
    simpa [t1R] using cos_arctan_pythagorean (c := 3 / 5) (s := 4 / 5) (by norm_num) (by norm_num)
  have hc1L : Real.cos (t1L / 2) = 160 / 281 := by
    simpa [t1L] using cos_arctan_pythagorean (c := 160 / 281) (s := 231 / 281) (by norm_num) (by norm_num)
  have hs1L : Real.sin (t1L / 2) = 231 / 281 := by
    simpa [t1L] using sin_arctan_pythagorean (c := 160 / 281) (s := 231 / 281) (by norm_num) (by norm_num)
  have ht1R_pos : 0 ≤ t1R := by
    dsimp [t1R]; positivity
  have ht1R_le_t1L : t1R ≤ t1L := by
    dsimp [t1R, t1L]
    apply mul_le_mul_of_nonneg_left (Real.arctan_mono (by norm_num)) (by norm_num)
  have ht1L_le_pi : t1L ≤ Real.pi := by
    dsimp [t1L]
    linarith [Real.arctan_lt_pi_div_two ((231 / 281 : ℝ) / (160 / 281))]
  have ht1L_le_2pi : t1L ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  -- Evaluate envelopeG at t1L and bound dt = t1L - t1R
  have hG_t1L : envelopeG (13 / 80) (4 / 25) t1L + (1 / 100 : ℝ) * (t1L - t1R) ≤ 353 / 500 := by
    have hcos_pi : Real.cos (Real.pi - t1L / 2) = -(160 / 281 : ℝ) := by
      rw [Real.cos_pi_sub, hc1L]
    have hsin_pi : Real.sin (Real.pi - t1L / 2) = 231 / 281 := by
      rw [Real.sin_pi_sub, hs1L]
    have hcos_t : Real.cos t1L = 2 * (160 / 281 : ℝ) ^ 2 - 1 := by
      have := Real.cos_two_mul (t1L / 2); simpa [mul_div_cancel₀, hc1L] using this
    have hsin_t : Real.sin t1L = 2 * (231 / 281 : ℝ) * (160 / 281) := by
      have := Real.sin_two_mul (t1L / 2); simpa [mul_div_cancel₀, hs1L, hc1L] using this
    have hf1 : isoscelesAreaFunction (13 / 80) (Real.pi - t1L / 2) =
        2 * Real.arctan (1001 / 6800) := by
      unfold isoscelesAreaFunction
      rw [hsin_pi, hcos_pi]
      congr 2; norm_num
    have hf2 : isoscelesAreaFunction (13 / 80) t1L =
        2 * Real.arctan (320320 / 1985329) := by
      unfold isoscelesAreaFunction
      rw [hsin_t, hcos_t]
      congr 2; norm_num
    have ht1L_eq : t1L = Real.pi - 2 * Real.arctan (160 / 231) := by
      have h := two_arctan_eq_pi_sub (c := (160 / 281 : ℝ)) (s := 231 / 281) (by norm_num) (by norm_num)
      have hr : ((160 / 281 : ℝ) / (231 / 281)) = 160 / 231 := by norm_num
      simpa [t1L, hr] using h
    have ht1R_eq : t1R = Real.pi - 2 * Real.arctan (3 / 4) := by
      have h := two_arctan_eq_pi_sub (c := (3 / 5 : ℝ)) (s := 4 / 5) (by norm_num) (by norm_num)
      have hr : ((3 / 5 : ℝ) / (4 / 5)) = 3 / 4 := by norm_num
      simpa [t1R, hr] using h
    have ha1 := arctan_le_poly5 (x := (1001 / 6800 : ℝ)) (by norm_num)
    have ha2 := arctan_le_poly5 (x := (320320 / 1985329 : ℝ)) (by norm_num)
    have hrL_hi := arctan_le_poly9 (x := (160 / 231 : ℝ)) (by norm_num)
    have hrL_lo := poly7_le_arctan (x := (160 / 231 : ℝ)) (by norm_num)
    have hrR_hi := arctan_le_poly9 (x := (3 / 4 : ℝ)) (by norm_num)
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    unfold envelopeG
    rw [hf1, hf2, ht1L_eq, ht1R_eq]
    norm_num at ha1 ha2 hrL_hi hrL_lo hrR_hi
    linarith
  -- Monotonicity on the three intervals
  have hmid_mono : MonotoneOn (fun x => envelopeG (13 / 80) (4 / 25) x - (-1 / 100) * x)
      (Set.Icc t1R t1L) := by
    apply envelopeG_sub_monoOn hq0 hq1
    intro x hx
    apply bernstein_L1_mid
    · rw [← hc1L]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hx.1, ht1R_pos], by linarith [hx.2, ht1L_le_pi]⟩
        ⟨by linarith [ht1R_pos, ht1R_le_t1L], by linarith [ht1L_le_pi]⟩ (by linarith [hx.2])
    · rw [← hc1R]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ht1R_pos], by linarith [ht1R_le_t1L, ht1L_le_pi]⟩
        ⟨by linarith [hx.1, ht1R_pos], by linarith [hx.2, ht1L_le_pi]⟩ (by linarith [hx.1])
  by_cases hleR : t ≤ t1R
  · have hmono : MonotoneOn (fun x => envelopeG (13 / 80) (4 / 25) x - 0 * x) (Set.Icc 0 t1R) := by
      apply envelopeG_sub_monoOn hq0 hq1
      intro x hx
      apply bernstein_L1_hi
      · rw [← hc1R]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hx.1], by linarith [hx.2, ht1R_le_t1L, ht1L_le_pi]⟩
          ⟨by linarith [ht1R_pos], by linarith [ht1R_le_t1L, ht1L_le_pi]⟩ (by linarith [hx.2])
      · exact Real.cos_le_one _
    have h1 := hmono ⟨ht0, hleR⟩ ⟨ht1R_pos, le_rfl⟩ hleR
    have h2 := hmid_mono ⟨le_rfl, ht1R_le_t1L⟩ ⟨ht1R_le_t1L, le_rfl⟩ ht1R_le_t1L
    linarith
  · push Not at hleR
    by_cases hleL : t ≤ t1L
    · have h1 := hmid_mono ⟨hleR.le, hleL⟩ ⟨ht1R_le_t1L, le_rfl⟩ hleL
      linarith
    · push Not at hleL
      have hanti : AntitoneOn (fun x => envelopeG (13 / 80) (4 / 25) x - 0 * x)
          (Set.Icc t1L (2 * Real.pi)) := by
        apply envelopeG_sub_antiOn hq0 hq1
        intro x hx
        apply bernstein_L1_lo
        · exact Real.neg_one_le_cos _
        · rw [← hc1L]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [ht1R_pos, ht1R_le_t1L], by linarith [ht1L_le_pi]⟩
            ⟨by linarith [hx.1, ht1R_pos, ht1R_le_t1L], by linarith [hx.2]⟩ (by linarith [hx.1])
      have h1 := hanti ⟨le_rfl, ht1L_le_2pi⟩ ⟨hleL.le, ht2⟩ hleL.le
      linarith

private theorem envelopeG_L2_t2L_bound :
    envelopeG (13 / 80) (-41 / 100) (2 * Real.arctan ((468 / 493 : ℝ) / (155 / 493))) +
      (1 / 100 : ℝ) * (2 * Real.arctan ((468 / 493 : ℝ) / (155 / 493)) -
        2 * Real.arctan ((35 / 37 : ℝ) / (12 / 37))) ≤ 1513 / 1000 := by
  set t2R := 2 * Real.arctan ((35 / 37 : ℝ) / (12 / 37))
  set t2L := 2 * Real.arctan ((468 / 493 : ℝ) / (155 / 493))
  have hc2L : Real.cos (t2L / 2) = 155 / 493 := by
    simpa [t2L] using cos_arctan_pythagorean (c := 155 / 493) (s := 468 / 493) (by norm_num) (by norm_num)
  have hs2L : Real.sin (t2L / 2) = 468 / 493 := by
    simpa [t2L] using sin_arctan_pythagorean (c := 155 / 493) (s := 468 / 493) (by norm_num) (by norm_num)
  have hcos_pi : Real.cos (Real.pi - t2L / 2) = -(155 / 493 : ℝ) := by
    rw [Real.cos_pi_sub, hc2L]
  have hsin_pi : Real.sin (Real.pi - t2L / 2) = 468 / 493 := by
    rw [Real.sin_pi_sub, hs2L]
  have hcos_t : Real.cos t2L = 2 * (155 / 493 : ℝ) ^ 2 - 1 := by
    have := Real.cos_two_mul (t2L / 2); simpa [mul_div_cancel₀, hc2L] using this
  have hsin_t : Real.sin t2L = 2 * (468 / 493 : ℝ) * (155 / 493) := by
    have := Real.sin_two_mul (t2L / 2); simpa [mul_div_cancel₀, hs2L, hc2L] using this
  have hf1 : isoscelesAreaFunction (13 / 80) (Real.pi - t2L / 2) =
      2 * Real.arctan (2028 / 12475) := by
    unfold isoscelesAreaFunction
    rw [hsin_pi, hcos_pi]
    congr 2; norm_num
  have hf2 : isoscelesAreaFunction (13 / 80) t2L =
      2 * Real.arctan (628680 / 5636311) := by
    unfold isoscelesAreaFunction
    rw [hsin_t, hcos_t]
    congr 2; norm_num
  have ht2L_eq : t2L = Real.pi - 2 * Real.arctan (155 / 468) := by
    have h := two_arctan_eq_pi_sub (c := (155 / 493 : ℝ)) (s := 468 / 493) (by norm_num) (by norm_num)
    have hr : ((155 / 493 : ℝ) / (468 / 493)) = 155 / 468 := by norm_num
    simpa [t2L, hr] using h
  have ht2R_eq : t2R = Real.pi - 2 * Real.arctan (12 / 35) := by
    have h := two_arctan_eq_pi_sub (c := (12 / 37 : ℝ)) (s := 35 / 37) (by norm_num) (by norm_num)
    have hr : ((12 / 37 : ℝ) / (35 / 37)) = 12 / 35 := by norm_num
    simpa [t2R, hr] using h
  have ha1 := arctan_le_poly5 (x := (2028 / 12475 : ℝ)) (by norm_num)
  have ha2 := arctan_le_poly5 (x := (628680 / 5636311 : ℝ)) (by norm_num)
  have hrL_lo := poly7_le_arctan (x := (155 / 468 : ℝ)) (by norm_num)
  have hrR_hi := arctan_le_poly9 (x := (12 / 35 : ℝ)) (by norm_num)
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  unfold envelopeG
  rw [hf1, hf2, ht2L_eq, ht2R_eq]
  norm_num at ha1 ha2 hrL_lo hrR_hi
  linarith

private theorem arccos_neg74_sub_neg73_le :
    2 * Real.arccos (-37 / 50 : ℝ) - 2 * Real.arccos (-73 / 100 : ℝ) ≤ 1 / 10 := by
  set a := Real.arccos (-73 / 100 : ℝ)
  set b := Real.arccos (-37 / 50 : ℝ)
  have hca : Real.cos a = -73 / 100 := Real.cos_arccos (by norm_num) (by norm_num)
  have hcb : Real.cos b = -37 / 50 := Real.cos_arccos (by norm_num) (by norm_num)
  have ha_ge : Real.pi / 2 ≤ a := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (by norm_num)
  have hab : a ≤ b := Real.arccos_le_arccos (by norm_num)
  have hb_le : b ≤ Real.pi := Real.arccos_le_pi _
  have hsinb : (1 / 2 : ℝ) ≤ Real.sin b := by
    have hsq : Real.sin b ^ 2 = 1 - (-37 / 50 : ℝ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq b, hcb]
    have hnn : 0 ≤ Real.sin b :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hb_le
    nlinarith
  have hsin_ge : ∀ x ∈ Set.Icc a b, (1 / 2 : ℝ) ≤ Real.sin x := by
    intro x hx
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩
      (by linarith [hx.2] : Real.pi - b ≤ Real.pi - x)
    rw [Real.sin_pi_sub, Real.sin_pi_sub] at hmono
    linarith
  have hcos_mono : AntitoneOn (fun x => Real.cos x + (1 / 2 : ℝ) * x) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro x _
      exact ((Real.hasDerivAt_cos x).add ((hasDerivAt_id x).const_mul (1 / 2))).continuousAt.continuousWithinAt
    · intro x _
      exact ((Real.hasDerivAt_cos x).add ((hasDerivAt_id x).const_mul (1 / 2))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun u => Real.cos u + (1 / 2 : ℝ) * u) (-Real.sin x + 1 / 2) x := by
        convert (Real.hasDerivAt_cos x).add ((hasDerivAt_id x).const_mul (1 / 2)) using 1
        · funext u; rfl
        · ring
      rw [hd.deriv]
      linarith [hsin_ge x (interior_subset hx)]
  have hcmp := hcos_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only at hcmp
  rw [hca, hcb] at hcmp
  linarith

/-- Global 1D bound for the second tangent line (`b₂ = -41 / 100`, `a₂ = 303 / 200`) at `q₀ = 13 / 80`. -/
theorem envelopeG_L2_le {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * Real.pi) :
    envelopeG (13 / 80) (-41 / 100) t ≤ 303 / 200 := by
  have hq0 : (0 : ℝ) < 13 / 80 := by norm_num
  have hq1 : (13 : ℝ) / 80 < 1 := by norm_num
  set t2R := 2 * Real.arctan ((35 / 37 : ℝ) / (12 / 37))
  set t2L := 2 * Real.arctan ((468 / 493 : ℝ) / (155 / 493))
  set tA := 2 * Real.arccos (-73 / 100 : ℝ)
  set tB := 2 * Real.arccos (-37 / 50 : ℝ)
  have hc2R : Real.cos (t2R / 2) = 12 / 37 := by
    simpa [t2R] using cos_arctan_pythagorean (c := 12 / 37) (s := 35 / 37) (by norm_num) (by norm_num)
  have hc2L : Real.cos (t2L / 2) = 155 / 493 := by
    simpa [t2L] using cos_arctan_pythagorean (c := 155 / 493) (s := 468 / 493) (by norm_num) (by norm_num)
  have hcA : Real.cos (tA / 2) = -73 / 100 := by
    simpa [tA] using Real.cos_arccos (by norm_num : (-1 : ℝ) ≤ -73 / 100) (by norm_num)
  have hcB : Real.cos (tB / 2) = -37 / 50 := by
    simpa [tB] using Real.cos_arccos (by norm_num : (-1 : ℝ) ≤ -37 / 50) (by norm_num)
  have ht2R_pos : 0 ≤ t2R := by dsimp [t2R]; positivity
  have ht2R_le_t2L : t2R ≤ t2L := by
    dsimp [t2R, t2L]
    apply mul_le_mul_of_nonneg_left (Real.arctan_mono (by norm_num)) (by norm_num)
  have ht2L_le_pi : t2L ≤ Real.pi := by
    dsimp [t2L]
    linarith [Real.arctan_lt_pi_div_two ((468 / 493 : ℝ) / (155 / 493))]
  have htA_ge_pi : Real.pi ≤ tA := by
    have h : Real.pi / 2 ≤ Real.arccos (-73 / 100 : ℝ) := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos (by norm_num)
    dsimp [tA]; linarith
  have ht2L_le_tA : t2L ≤ tA := le_trans ht2L_le_pi htA_ge_pi
  have htA_le_tB : tA ≤ tB := by
    dsimp [tA, tB]
    have h := Real.arccos_le_arccos (x := (-37 / 50 : ℝ)) (y := -73 / 100) (by norm_num)
    linarith
  have htB_le_2pi : tB ≤ 2 * Real.pi := by
    dsimp [tB]; linarith [Real.arccos_le_pi (-37 / 50 : ℝ)]
  have hG_t2L : envelopeG (13 / 80) (-41 / 100) t2L + (1 / 100 : ℝ) * (t2L - t2R) ≤ 1513 / 1000 :=
    envelopeG_L2_t2L_bound
  have hG_2pi : envelopeG (13 / 80) (-41 / 100) (2 * Real.pi) = (41 / 100 : ℝ) * Real.pi := by
    unfold envelopeG
    have h1 : Real.pi - 2 * Real.pi / 2 = 0 := by ring
    rw [h1, isoscelesAreaFunction_zero]
    have h2 : isoscelesAreaFunction (13 / 80) (2 * Real.pi) = 0 := by
      have h := isoscelesAreaFunction_two_pi_sub (13 / 80) 0
      simpa [isoscelesAreaFunction_zero] using h
    rw [h2]; ring
  have hmid_mono : MonotoneOn (fun x => envelopeG (13 / 80) (-41 / 100) x - (-1 / 100) * x)
      (Set.Icc t2R t2L) := by
    apply envelopeG_sub_monoOn hq0 hq1
    intro x hx
    apply bernstein_L2_mid
    · rw [← hc2L]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hx.1, ht2R_pos], by linarith [hx.2, ht2L_le_pi]⟩
        ⟨by linarith [ht2R_pos, ht2R_le_t2L], by linarith [ht2L_le_pi]⟩ (by linarith [hx.2])
    · rw [← hc2R]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ht2R_pos], by linarith [ht2R_le_t2L, ht2L_le_pi]⟩
        ⟨by linarith [hx.1, ht2R_pos], by linarith [hx.2, ht2L_le_pi]⟩ (by linarith [hx.1])
  by_cases hleR : t ≤ t2R
  · have hmono : MonotoneOn (fun x => envelopeG (13 / 80) (-41 / 100) x - 0 * x) (Set.Icc 0 t2R) := by
      apply envelopeG_sub_monoOn hq0 hq1
      intro x hx
      apply bernstein_L2_hi
      · rw [← hc2R]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hx.1], by linarith [hx.2, ht2R_le_t2L, ht2L_le_pi]⟩
          ⟨by linarith [ht2R_pos], by linarith [ht2R_le_t2L, ht2L_le_pi]⟩ (by linarith [hx.2])
      · exact Real.cos_le_one _
    have h1 := hmono ⟨ht0, hleR⟩ ⟨ht2R_pos, le_rfl⟩ hleR
    have h2 := hmid_mono ⟨le_rfl, ht2R_le_t2L⟩ ⟨ht2R_le_t2L, le_rfl⟩ ht2R_le_t2L
    linarith
  · push Not at hleR
    by_cases hleL : t ≤ t2L
    · have h1 := hmid_mono ⟨hleR.le, hleL⟩ ⟨ht2R_le_t2L, le_rfl⟩ hleL
      linarith
    · push Not at hleL
      have hantiA : AntitoneOn (fun x => envelopeG (13 / 80) (-41 / 100) x - 0 * x)
          (Set.Icc t2L tA) := by
        apply envelopeG_sub_antiOn hq0 hq1
        intro x hx
        apply bernstein_L2_neg
        · rw [← hcA]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [hx.1, ht2R_pos, ht2R_le_t2L], by linarith [hx.2, htA_le_tB, htB_le_2pi]⟩
            ⟨by linarith [htA_ge_pi, Real.pi_pos], by linarith [htA_le_tB, htB_le_2pi]⟩ (by linarith [hx.2])
        · rw [← hc2L]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [ht2R_pos, ht2R_le_t2L], by linarith [ht2L_le_pi]⟩
            ⟨by linarith [hx.1, ht2R_pos, ht2R_le_t2L], by linarith [hx.2, htA_le_tB, htB_le_2pi]⟩ (by linarith [hx.1])
      by_cases hleA : t ≤ tA
      · have h1 := hantiA ⟨le_rfl, ht2L_le_tA⟩ ⟨hleL.le, hleA⟩ hleL.le
        linarith
      · push Not at hleA
        by_cases hleB : t ≤ tB
        · have hanti : AntitoneOn (fun x => envelopeG (13 / 80) (-41 / 100) x - (1 / 100) * x)
              (Set.Icc tA tB) := by
            apply envelopeG_sub_antiOn hq0 hq1
            intro x hx
            apply bernstein_L2_dip
            · rw [← hcB]
              exact Real.strictAntiOn_cos.antitoneOn
                ⟨by linarith [hx.1, htA_ge_pi, Real.pi_pos], by linarith [hx.2, htB_le_2pi]⟩
                ⟨by linarith [htA_ge_pi, htA_le_tB, Real.pi_pos], by linarith [htB_le_2pi]⟩ (by linarith [hx.2])
            · rw [← hcA]
              exact Real.strictAntiOn_cos.antitoneOn
                ⟨by linarith [htA_ge_pi, Real.pi_pos], by linarith [htA_le_tB, htB_le_2pi]⟩
                ⟨by linarith [hx.1, htA_ge_pi, Real.pi_pos], by linarith [hx.2, htB_le_2pi]⟩ (by linarith [hx.1])
          have h1 := hanti ⟨le_rfl, htA_le_tB⟩ ⟨hleA.le, hleB⟩ hleA.le
          have h2 := hantiA ⟨le_rfl, ht2L_le_tA⟩ ⟨ht2L_le_tA, le_rfl⟩ ht2L_le_tA
          have hdtAB : tB - tA ≤ 1 / 10 := arccos_neg74_sub_neg73_le
          dsimp only at h1 h2
          linarith
        · push Not at hleB
          have htail : MonotoneOn (fun x => envelopeG (13 / 80) (-41 / 100) x - 0 * x)
              (Set.Icc tB (2 * Real.pi)) := by
            apply envelopeG_sub_monoOn hq0 hq1
            intro x hx
            apply bernstein_L2_tail
            · exact Real.neg_one_le_cos _
            · rw [← hcB]
              exact Real.strictAntiOn_cos.antitoneOn
                ⟨by linarith [htA_ge_pi, htA_le_tB, Real.pi_pos], by linarith [htB_le_2pi]⟩
                ⟨by linarith [hx.1, htA_ge_pi, htA_le_tB, Real.pi_pos], by linarith [hx.2]⟩ (by linarith [hx.1])
          have h1 := htail ⟨hleB.le, ht2⟩ ⟨htB_le_2pi, le_rfl⟩ ht2
          have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
          dsimp only at h1
          linarith

/-! ## Section 3: Inscribed triangle two-tangent bounds and `N = 9` lower bound -/

/-- Signed base angle `φ_q(t) = (f_q(t) + π - t) / 2` of an isosceles sector with central angle `t`.
For `0 < t < π`, this equals `π / 2 - arctan (cos R * tan (t / 2))` as proved in
`IsoscelesGeometry.lean`. For `π < t < 2π`, it is negative, representing the obtuse
circumcenter-outside orientation. -/
noncomputable def signedBaseAngle (q t : ℝ) : ℝ :=
  (isoscelesAreaFunction q t + Real.pi - t) / 2

/-- Algebraic reduction of `Area(T) - b * α` for a spherical triangle inscribed in a circle
with parameter `q` and central angles `t₁ + t₂ + t₃ = 2π`. -/
theorem inscribedTriangle_area_sub_angle (q b t₁ t₂ t₃ : ℝ)
    (hsum : t₁ + t₂ + t₃ = 2 * Real.pi) :
    (isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃) -
      b * (signedBaseAngle q t₁ + signedBaseAngle q t₃) =
    (1 - b / 2) * (isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₃) +
      isoscelesAreaFunction q t₂ - (b / 2) * t₂ := by
  unfold signedBaseAngle
  linear_combination (b / 2) * hsum

/-- First affine bound (`a₁ = 353 / 500`, `b₁ = 4 / 25`) for every spherical triangle inscribed
in a circle of parameter `q ∈ (0, 13 / 80]` (i.e., circumradius `r ≤ arccos (67 / 93)`). -/
theorem inscribedTriangle_L1_bound {q t₁ t₂ t₃ : ℝ}
    (hq0 : 0 < q) (hq : q ≤ 13 / 80)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (hsum : t₁ + t₂ + t₃ = 2 * Real.pi) :
    isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
      353 / 500 + (4 / 25) * (signedBaseAngle q t₁ + signedBaseAngle q t₃) := by
  have hq1 : q < 1 := by linarith
  have hq0_1 : (13 : ℝ) / 80 < 1 := by norm_num
  have hid := inscribedTriangle_area_sub_angle q (4 / 25) t₁ t₂ t₃ hsum
  have hj := isoscelesAreaFunction_pair_jensen hq0 hq1 ht₁ ht₃ (by linarith)
  have hmid : (t₁ + t₃) / 2 = Real.pi - t₂ / 2 := by linarith
  rw [hmid] at hj
  have hstep1 :
      (isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃) -
        (4 / 25 : ℝ) * (signedBaseAngle q t₁ + signedBaseAngle q t₃) ≤
      envelopeG q (4 / 25) t₂ := by
    unfold envelopeG
    linarith
  have hstep2 : envelopeG q (4 / 25) t₂ ≤ 353 / 500 := by
    by_cases ht2_le : t₂ ≤ Real.pi
    · have hmono1 := isoscelesAreaFunction_mono_q hq0 hq hq0_1
        (t := Real.pi - t₂ / 2) ⟨by linarith, by linarith⟩
      have hmono2 := isoscelesAreaFunction_mono_q hq0 hq hq0_1
        (t := t₂) ⟨ht₂, ht2_le⟩
      have hG_le : envelopeG q (4 / 25) t₂ ≤ envelopeG (13 / 80) (4 / 25) t₂ := by
        unfold envelopeG; linarith
      exact le_trans hG_le (envelopeG_L1_le ht₂ (by linarith [Real.pi_pos]))
    · push Not at ht2_le
      set u := 2 * Real.pi - t₂
      have hu0 : 0 ≤ u := by linarith
      have hu_le : u ≤ Real.pi := by linarith
      have hf2_nonpos : isoscelesAreaFunction q t₂ ≤ 0 := by
        have ht2_eq : t₂ = 2 * Real.pi - u := by ring
        rw [ht2_eq, isoscelesAreaFunction_two_pi_sub]
        linarith [isoscelesAreaFunction_nonneg hq0 hq1 ⟨hu0, hu_le⟩]
      have harg_eq : Real.pi - t₂ / 2 = u / 2 := by ring
      have hf1_le : isoscelesAreaFunction q (Real.pi - t₂ / 2) ≤ 2 * (13 / 80 : ℝ) := by
        rw [harg_eq]
        have hm := isoscelesAreaFunction_mono_q hq0 hq hq0_1 (t := u / 2)
          ⟨by linarith, by linarith [Real.pi_pos]⟩
        have ha : isoscelesAreaFunction (13 / 80) (u / 2) ≤ 2 * (13 / 80 : ℝ) := by
          unfold isoscelesAreaFunction
          have hsin : Real.sin (u / 2) ≤ 1 := Real.sin_le_one _
          have hsin0 : 0 ≤ Real.sin (u / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          have hcos0 : 0 ≤ Real.cos (u / 2) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
          have harg_le : (13 / 80 : ℝ) * Real.sin (u / 2) / (1 + (13 / 80 : ℝ) * Real.cos (u / 2)) ≤
              13 / 80 := by
            rw [div_le_iff₀ (by nlinarith)]
            nlinarith
          have harctan : Real.arctan ((13 / 80 : ℝ) * Real.sin (u / 2) /
              (1 + (13 / 80 : ℝ) * Real.cos (u / 2))) ≤ 13 / 80 := by
            have h1 := arctan_le_poly5 (x := (13 / 80 : ℝ)) (by norm_num)
            have h2 := Real.arctan_mono harg_le
            linarith [show (13 / 80 : ℝ) - (13 / 80) ^ 3 / 3 + (13 / 80) ^ 5 / 5 ≤ 13 / 80 by norm_num]
          linarith
        linarith
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      unfold envelopeG
      linarith
  linarith

/-- Second affine bound (`a₂ = 303 / 200`, `b₂ = -41 / 100`) for every spherical triangle
inscribed in a circle of parameter `q ∈ (0, 13 / 80]`. -/
theorem inscribedTriangle_L2_bound {q t₁ t₂ t₃ : ℝ}
    (hq0 : 0 < q) (hq : q ≤ 13 / 80)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (hsum : t₁ + t₂ + t₃ = 2 * Real.pi) :
    isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
      303 / 200 + (-41 / 100) * (signedBaseAngle q t₁ + signedBaseAngle q t₃) := by
  have hq1 : q < 1 := by linarith
  have hq0_1 : (13 : ℝ) / 80 < 1 := by norm_num
  have hid := inscribedTriangle_area_sub_angle q (-41 / 100) t₁ t₂ t₃ hsum
  have hj := isoscelesAreaFunction_pair_jensen hq0 hq1 ht₁ ht₃ (by linarith)
  have hmid : (t₁ + t₃) / 2 = Real.pi - t₂ / 2 := by linarith
  rw [hmid] at hj
  have hstep1 :
      (isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃) -
        (-41 / 100 : ℝ) * (signedBaseAngle q t₁ + signedBaseAngle q t₃) ≤
      envelopeG q (-41 / 100) t₂ := by
    unfold envelopeG
    linarith
  have hstep2 : envelopeG q (-41 / 100) t₂ ≤ 303 / 200 := by
    have hG_le : envelopeG q (-41 / 100) t₂ ≤ envelopeG (13 / 80) (-41 / 100) t₂ := by
      by_cases ht2_le : t₂ ≤ Real.pi
      · have hmono1 := isoscelesAreaFunction_mono_q hq0 hq hq0_1
          (t := Real.pi - t₂ / 2) ⟨by linarith, by linarith⟩
        have hmono2 := isoscelesAreaFunction_mono_q hq0 hq hq0_1
          (t := t₂) ⟨ht₂, ht2_le⟩
        unfold envelopeG; linarith
      · push Not at ht2_le
        set u := 2 * Real.pi - t₂
        have hu : u ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
        have harg : Real.pi - t₂ / 2 = u / 2 := by ring
        have ht2_eq : t₂ = 2 * Real.pi - u := by ring
        have hmono := obtuse_combo_mono_q (b := -41 / 100) (by norm_num) hq0 hq (by norm_num) hu
        unfold envelopeG
        rw [harg]
        have hf_q : isoscelesAreaFunction q t₂ = -isoscelesAreaFunction q u := by
          rw [ht2_eq, isoscelesAreaFunction_two_pi_sub]
        have hf_q0 : isoscelesAreaFunction (13 / 80) t₂ = -isoscelesAreaFunction (13 / 80) u := by
          rw [ht2_eq, isoscelesAreaFunction_two_pi_sub]
        rw [hf_q, hf_q0]
        linarith
    exact le_trans hG_le (envelopeG_L2_le ht₂ (by linarith))
  linarith

/-! ### Abstract inscribed spherical triangulation and the `N = 9` contradiction -/

/-- Combinatorial-analytic model of a spherical triangulation of `S²` with `N` vertices and
`F = 2 * N - 4` triangles, each inscribed in a circle of parameter `q_f ∈ (0, q_max]`,
with total area `4π` and interior angle sum `2π` at each vertex. -/
structure SphericalInscribedTriangulation (N : ℕ) (qMax : ℝ) where
  /-- Number of triangular faces (equals `2 * N - 4` for a spherical triangulation). -/
  F : ℕ
  /-- Each face has three vertices `(v 0, v 1, v 2)`. -/
  verts : Fin F → Fin 3 → Fin N
  /-- Circumradius parameter `q = (1 - cos r) / (1 + cos r)` of each face. -/
  qFace : Fin F → ℝ
  /-- Central angles `(t 0, t 1, t 2)` opposite the three edges of each face. -/
  tFace : Fin F → Fin 3 → ℝ
  hF : F = 2 * N - 4
  hq_pos : ∀ f, 0 < qFace f
  hq_le : ∀ f, qFace f ≤ qMax
  ht_nonneg : ∀ f k, 0 ≤ tFace f k
  ht_sum : ∀ f, tFace f 0 + tFace f 1 + tFace f 2 = 2 * Real.pi
  /-- Total area of the triangulation is `4π`. -/
  harea_sum :
    ∑ f : Fin F, (isoscelesAreaFunction (qFace f) (tFace f 0) +
      isoscelesAreaFunction (qFace f) (tFace f 1) +
      isoscelesAreaFunction (qFace f) (tFace f 2)) = 4 * Real.pi
  /-- Interior angles around each vertex `v` sum to `2π`. Here corner `k` of face `f`
  has interior angle `signedBaseAngle q (t ((k + 1) % 3)) + signedBaseAngle q (t ((k + 2) % 3))`. -/
  hangle_sum : ∀ v : Fin N,
    ∑ f : Fin F, ∑ k : Fin 3,
      (if verts f k = v then
        signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
        signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
      else 0) = 2 * Real.pi

/-- Algebraic Girard identity for the analytic area function: when `t₁ + t₂ + t₃ = 2π`,
the analytic area equals the sum of the three corner angles minus `π`. -/
theorem isoscelesAreaFunction_sum_eq_girard (q t₁ t₂ t₃ : ℝ)
    (hsum : t₁ + t₂ + t₃ = 2 * Real.pi) :
    isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ =
      (signedBaseAngle q t₁ + signedBaseAngle q t₃) +
      (signedBaseAngle q t₁ + signedBaseAngle q t₂) +
      (signedBaseAngle q t₂ + signedBaseAngle q t₃) - Real.pi := by
  unfold signedBaseAngle
  linarith

/-- Purely algebraic derivation of the face count `F = 2 * N - 4` from the total area `4π`
and vertex angle sums `2π`, using Girard's identity on each face. This avoids needing a
general Euler characteristic library. -/
theorem face_count_eq_two_mul_sub_four {N F : ℕ}
    (verts : Fin F → Fin 3 → Fin N)
    (qFace : Fin F → ℝ)
    (tFace : Fin F → Fin 3 → ℝ)
    (ht_sum : ∀ f, tFace f 0 + tFace f 1 + tFace f 2 = 2 * Real.pi)
    (harea_sum :
      ∑ f : Fin F, (isoscelesAreaFunction (qFace f) (tFace f 0) +
        isoscelesAreaFunction (qFace f) (tFace f 1) +
        isoscelesAreaFunction (qFace f) (tFace f 2)) = 4 * Real.pi)
    (hangle_sum : ∀ v : Fin N,
      ∑ f : Fin F, ∑ k : Fin 3,
        (if verts f k = v then
          signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
          signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        else 0) = 2 * Real.pi) :
    F = 2 * N - 4 := by
  let cornerAngle : Fin F → Fin 3 → ℝ := fun f k =>
    signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
    signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
  have hface : ∀ f : Fin F,
      isoscelesAreaFunction (qFace f) (tFace f 0) +
      isoscelesAreaFunction (qFace f) (tFace f 1) +
      isoscelesAreaFunction (qFace f) (tFace f 2) =
      (∑ k : Fin 3, cornerAngle f k) - Real.pi := by
    intro f
    have hg := isoscelesAreaFunction_sum_eq_girard (qFace f) (tFace f 0) (tFace f 1) (tFace f 2)
      (ht_sum f)
    have hsum3 : (∑ k : Fin 3, cornerAngle f k) =
        (signedBaseAngle (qFace f) (tFace f 1) + signedBaseAngle (qFace f) (tFace f 2)) +
        (signedBaseAngle (qFace f) (tFace f 2) + signedBaseAngle (qFace f) (tFace f 0)) +
        (signedBaseAngle (qFace f) (tFace f 0) + signedBaseAngle (qFace f) (tFace f 1)) := by
      simp [Fin.sum_univ_three, cornerAngle]
    rw [hsum3]
    linarith
  have hsum_angles : (∑ f : Fin F, ∑ k : Fin 3, cornerAngle f k) = (N : ℝ) * (2 * Real.pi) := by
    have hswap : (∑ v : Fin N, ∑ f : Fin F, ∑ k : Fin 3,
        if verts f k = v then cornerAngle f k else 0) =
        ∑ f : Fin F, ∑ k : Fin 3, cornerAngle f k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      simp
    rw [← hswap]
    have hv : ∀ v : Fin N, (∑ f : Fin F, ∑ k : Fin 3,
        if verts f k = v then cornerAngle f k else 0) = 2 * Real.pi := hangle_sum
    simp_rw [hv]
    simp [Finset.sum_const, Finset.card_univ]
  have harea_eq : (4 : ℝ) * Real.pi = (N : ℝ) * (2 * Real.pi) - (F : ℝ) * Real.pi := by
    rw [← harea_sum]
    simp_rw [hface]
    rw [Finset.sum_sub_distrib, hsum_angles]
    simp [Finset.sum_const, Finset.card_univ]
  have hF_real : (F : ℝ) + 4 = 2 * (N : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : ((F : ℝ) + 4) * Real.pi = (2 * (N : ℝ)) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi hmul
  have hF_nat : F + 4 = 2 * N := by exact_mod_cast hF_real
  omega

/-- Construct a `SphericalInscribedTriangulation` without supplying `hF`: the face count
`F = 2 * N - 4` is derived automatically from `harea_sum` and `hangle_sum`. -/
def SphericalInscribedTriangulation.mkOfAreaAndAngleSum {N : ℕ} {qMax : ℝ}
    (F : ℕ)
    (verts : Fin F → Fin 3 → Fin N)
    (qFace : Fin F → ℝ)
    (tFace : Fin F → Fin 3 → ℝ)
    (hq_pos : ∀ f, 0 < qFace f)
    (hq_le : ∀ f, qFace f ≤ qMax)
    (ht_nonneg : ∀ f k, 0 ≤ tFace f k)
    (ht_sum : ∀ f, tFace f 0 + tFace f 1 + tFace f 2 = 2 * Real.pi)
    (harea_sum :
      ∑ f : Fin F, (isoscelesAreaFunction (qFace f) (tFace f 0) +
        isoscelesAreaFunction (qFace f) (tFace f 1) +
        isoscelesAreaFunction (qFace f) (tFace f 2)) = 4 * Real.pi)
    (hangle_sum : ∀ v : Fin N,
      ∑ f : Fin F, ∑ k : Fin 3,
        (if verts f k = v then
          signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
          signedBaseAngle (qFace f) (tFace f ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        else 0) = 2 * Real.pi) :
    SphericalInscribedTriangulation N qMax where
  F := F
  verts := verts
  qFace := qFace
  tFace := tFace
  hF := face_count_eq_two_mul_sub_four verts qFace tFace ht_sum harea_sum hangle_sum
  hq_pos := hq_pos
  hq_le := hq_le
  ht_nonneg := ht_nonneg
  ht_sum := ht_sum
  harea_sum := harea_sum
  hangle_sum := hangle_sum

/-- Main theorem (N = 9): No 9-vertex inscribed spherical triangulation exists with
all circumradii having parameter `q ≤ 13 / 80` (i.e., `r ≤ arccos (67 / 93) ≈ 43.910°`).
This strictly improves L. Fejes Tóth's (1943) bound (`≈ 43.616°`) by more than `0.29°`. -/
theorem no_triangulation_nine_of_q_le (T : SphericalInscribedTriangulation 9 (13 / 80)) : False := by
  let area : Fin T.F → ℝ := fun f =>
    isoscelesAreaFunction (T.qFace f) (T.tFace f 0) +
    isoscelesAreaFunction (T.qFace f) (T.tFace f 1) +
    isoscelesAreaFunction (T.qFace f) (T.tFace f 2)
  let cornerAngle : Fin T.F → Fin 3 → ℝ := fun f k =>
    signedBaseAngle (T.qFace f) (T.tFace f ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
    signedBaseAngle (T.qFace f) (T.tFace f ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
  -- Both affine bounds hold at every corner (f, k)
  have hL1 : ∀ f : Fin T.F, ∀ k : Fin 3,
      area f ≤ 353 / 500 + (4 / 25 : ℝ) * cornerAngle f k := by
    intro f k
    fin_cases k
    · have h := inscribedTriangle_L1_bound (T.hq_pos f) (T.hq_le f)
        (T.ht_nonneg f 1) (T.ht_nonneg f 0) (T.ht_nonneg f 2) (by linarith [T.ht_sum f])
      have ha : area f = isoscelesAreaFunction (T.qFace f) (T.tFace f 1) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 0) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 2) := by dsimp [area]; ring
      rw [ha]; exact h
    · have h := inscribedTriangle_L1_bound (T.hq_pos f) (T.hq_le f)
        (T.ht_nonneg f 2) (T.ht_nonneg f 1) (T.ht_nonneg f 0) (by linarith [T.ht_sum f])
      have ha : area f = isoscelesAreaFunction (T.qFace f) (T.tFace f 2) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 1) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 0) := by dsimp [area]; ring
      rw [ha]; exact h
    · have h := inscribedTriangle_L1_bound (T.hq_pos f) (T.hq_le f)
        (T.ht_nonneg f 0) (T.ht_nonneg f 2) (T.ht_nonneg f 1) (by linarith [T.ht_sum f])
      have ha : area f = isoscelesAreaFunction (T.qFace f) (T.tFace f 0) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 2) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 1) := by dsimp [area]; ring
      rw [ha]; exact h
  have hL2 : ∀ f : Fin T.F, ∀ k : Fin 3,
      area f ≤ 303 / 200 + (-41 / 100 : ℝ) * cornerAngle f k := by
    intro f k
    fin_cases k
    · have h := inscribedTriangle_L2_bound (T.hq_pos f) (T.hq_le f)
        (T.ht_nonneg f 1) (T.ht_nonneg f 0) (T.ht_nonneg f 2) (by linarith [T.ht_sum f])
      have ha : area f = isoscelesAreaFunction (T.qFace f) (T.tFace f 1) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 0) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 2) := by dsimp [area]; ring
      rw [ha]; exact h
    · have h := inscribedTriangle_L2_bound (T.hq_pos f) (T.hq_le f)
        (T.ht_nonneg f 2) (T.ht_nonneg f 1) (T.ht_nonneg f 0) (by linarith [T.ht_sum f])
      have ha : area f = isoscelesAreaFunction (T.qFace f) (T.tFace f 2) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 1) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 0) := by dsimp [area]; ring
      rw [ha]; exact h
    · have h := inscribedTriangle_L2_bound (T.hq_pos f) (T.hq_le f)
        (T.ht_nonneg f 0) (T.ht_nonneg f 2) (T.ht_nonneg f 1) (by linarith [T.ht_sum f])
      have ha : area f = isoscelesAreaFunction (T.qFace f) (T.tFace f 0) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 2) +
          isoscelesAreaFunction (T.qFace f) (T.tFace f 1) := by dsimp [area]; ring
      rw [ha]; exact h
  -- Degree of each vertex v
  let deg : Fin 9 → ℕ := fun v =>
    ∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then 1 else 0
  -- Sum of degrees equals 3 * F = 42
  have hdeg_sum : (∑ v : Fin 9, (deg v : ℝ)) = 42 := by
    have h1 : ∑ v : Fin 9, deg v = ∑ f : Fin T.F, ∑ k : Fin 3, (1 : ℕ) := by
      simp only [deg]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      simp
    have h2 : ∑ v : Fin 9, deg v = 3 * T.F := by
      rw [h1]
      simp [Finset.sum_const, Finset.card_univ, mul_comm]
    have h3 : (∑ v : Fin 9, (deg v : ℝ)) = (3 * T.F : ℕ) := by
      rw [← Nat.cast_sum, h2]
    rw [h3, T.hF]
    norm_num
  -- Sum of incident areas around each vertex v is bounded by the secant line through d = 4 and d = 5
  -- At d = 4: 4 * (303/200) + 2π * (-41/100) = 606/100 - (41/50) * π
  -- At d = 5: 5 * (353/500) + 2π * (4/25)    = 353/100 + (8/25) * π
  -- Secant slope c = (353/100 + (8/25)*π) - (606/100 - (41/50)*π) = -253/100 + (57/50)*π
  -- Secant intercept e = 5 * (606/100 - (41/50)*π) - 4 * (353/100 + (8/25)*π) = 1618/100 - (269/50)*π
  let cSec : ℝ := -253 / 100 + (57 / 50) * Real.pi
  let eSec : ℝ := 1618 / 100 - (269 / 50) * Real.pi
  have hvertex : ∀ v : Fin 9,
      (∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0) ≤
        cSec * (deg v : ℝ) + eSec := by
    intro v
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    by_cases hd : deg v ≤ 4
    · have hsum_le : (∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0) ≤
          (303 / 200 : ℝ) * (deg v : ℝ) + (-41 / 100 : ℝ) * (2 * Real.pi) := by
        have hstep : (∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0) ≤
            ∑ f : Fin T.F, ∑ k : Fin 3,
              if T.verts f k = v then (303 / 200 : ℝ) + (-41 / 100 : ℝ) * cornerAngle f k else 0 := by
          apply Finset.sum_le_sum; intro f _
          apply Finset.sum_le_sum; intro k _
          split_ifs
          · exact hL2 f k
          · exact le_rfl
        have hsplit : (∑ f : Fin T.F, ∑ k : Fin 3,
              if T.verts f k = v then (303 / 200 : ℝ) + (-41 / 100 : ℝ) * cornerAngle f k else 0) =
            (303 / 200 : ℝ) * (deg v : ℝ) +
              (-41 / 100 : ℝ) * (∑ f : Fin T.F, ∑ k : Fin 3,
                if T.verts f k = v then cornerAngle f k else 0) := by
          simp only [deg, Nat.cast_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro f _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          split_ifs <;> ring
        rw [hsplit, T.hangle_sum v] at hstep
        exact hstep
      have hd_real : (deg v : ℝ) ≤ 4 := by exact_mod_cast hd
      have hsec : (303 / 200 : ℝ) * (deg v : ℝ) + (-41 / 100 : ℝ) * (2 * Real.pi) ≤
          cSec * (deg v : ℝ) + eSec := by
        dsimp [cSec, eSec]
        -- Difference is (4 - d) * (303/200 - cSec) = (4 - d) * (809/200 - 57/50 * π) ≥ 0 since π < 3.1416
        nlinarith
      linarith
    · push Not at hd
      have hd5 : 5 ≤ deg v := hd
      have hsum_le : (∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0) ≤
          (353 / 500 : ℝ) * (deg v : ℝ) + (4 / 25 : ℝ) * (2 * Real.pi) := by
        have hstep : (∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0) ≤
            ∑ f : Fin T.F, ∑ k : Fin 3,
              if T.verts f k = v then (353 / 500 : ℝ) + (4 / 25 : ℝ) * cornerAngle f k else 0 := by
          apply Finset.sum_le_sum; intro f _
          apply Finset.sum_le_sum; intro k _
          split_ifs
          · exact hL1 f k
          · exact le_rfl
        have hsplit : (∑ f : Fin T.F, ∑ k : Fin 3,
              if T.verts f k = v then (353 / 500 : ℝ) + (4 / 25 : ℝ) * cornerAngle f k else 0) =
            (353 / 500 : ℝ) * (deg v : ℝ) +
              (4 / 25 : ℝ) * (∑ f : Fin T.F, ∑ k : Fin 3,
                if T.verts f k = v then cornerAngle f k else 0) := by
          simp only [deg, Nat.cast_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro f _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          split_ifs <;> ring
        rw [hsplit, T.hangle_sum v] at hstep
        exact hstep
      have hd_real : (5 : ℝ) ≤ (deg v : ℝ) := by exact_mod_cast hd5
      have hsec : (353 / 500 : ℝ) * (deg v : ℝ) + (4 / 25 : ℝ) * (2 * Real.pi) ≤
          cSec * (deg v : ℝ) + eSec := by
        dsimp [cSec, eSec]
        -- Difference is (d - 5) * (cSec - 353/500) = (d - 5) * (57/50 * π - 1618/500) ≥ 0 since π > 3.1415
        nlinarith
      linarith
  -- Sum over all 9 vertices: LHS = 3 * 4π = 12π, RHS = 42 * cSec + 9 * eSec < 12π
  have htotal_le :
      (∑ v : Fin 9, ∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0) ≤
        cSec * (∑ v : Fin 9, (deg v : ℝ)) + 9 * eSec := by
    calc
      (∑ v : Fin 9, ∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0)
        ≤ ∑ v : Fin 9, (cSec * (deg v : ℝ) + eSec) := Finset.sum_le_sum fun v _ => hvertex v
      _ = cSec * (∑ v : Fin 9, (deg v : ℝ)) + 9 * eSec := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, Finset.card_univ]
  have hlhs :
      (∑ v : Fin 9, ∑ f : Fin T.F, ∑ k : Fin 3, if T.verts f k = v then area f else 0) =
        12 * Real.pi := by
    rw [Finset.sum_comm]
    have h1 : ∀ f : Fin T.F,
        (∑ v : Fin 9, ∑ k : Fin 3, if T.verts f k = v then area f else 0) = 3 * area f := by
      intro f
      rw [Finset.sum_comm]
      have h2 : ∀ k : Fin 3, (∑ v : Fin 9, if T.verts f k = v then area f else 0) = area f := by
        intro k; simp
      simp [h2, Finset.sum_const, Finset.card_univ]
    simp_rw [h1]
    rw [← Finset.mul_sum, T.harea_sum]
    ring
  rw [hlhs, hdeg_sum] at htotal_le
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  dsimp [cSec, eSec] at htotal_le
  linarith

/-- Degree conversion: the new lower bound angle `arccos (67 / 93)` strictly exceeds `43.9°`
(whereas L. Fejes Tóth's 1943 bound for `N = 9` is `≈ 43.6164°`). -/
theorem arccos_67_div_93_gt_43_9_deg :
    (439 / 10 : ℝ) < (180 / Real.pi) * Real.arccos (67 / 93) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  set θ := (439 / 10 : ℝ) * Real.pi / 180
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hθ_le_pi : θ ≤ Real.pi := by dsimp [θ]; linarith
  have hθ_lt : θ < 7663 / 10000 := by dsimp [θ]; linarith
  -- cos θ ≥ 1 - θ^2 / 2 + θ^4 / 24 - θ^6 / 720 (using Real.cos_bound or elementary calculus)
  have hcos_gt : (67 / 93 : ℝ) < Real.cos θ := by
    have hs3 : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := by
      intro u hu
      let g : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
      have hg : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro t _
          exact ((Real.hasDerivAt_sin t).sub
            ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).continuousAt.continuousWithinAt
        · intro t _
          exact ((Real.hasDerivAt_sin t).sub
            ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).differentiableAt.differentiableWithinAt
        · intro t _
          have hd : HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t := by
            convert (Real.hasDerivAt_sin t).sub
              ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)) using 1
            · funext v; rfl
            · norm_num; ring
          rw [hd.deriv]
          linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
      have hle := hg (Set.mem_Ici.mpr le_rfl) hu hu
      simp only [g, Real.sin_zero] at hle
      linarith
    have hc4 : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
      intro u hu
      let g : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
      have hg : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro t _
          exact (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).continuousAt).continuousWithinAt
        · intro t _
          exact (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).differentiableAt).differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := interior_subset ht
          have hd : HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := by
            convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1
            norm_num; ring
          rw [hd.deriv]
          linarith [hs3 t ht0]
      have hle := hg (Set.mem_Ici.mpr le_rfl) hu hu
      simp only [g, Real.cos_zero] at hle
      linarith
    have hs5 : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
      intro u hu
      let g : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
      have hg : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro t _
          exact (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).continuousAt).continuousWithinAt
        · intro t _
          exact (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).differentiableAt).differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := interior_subset ht
          have hd : HasDerivAt g ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
            convert (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
              ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t) using 1
            · funext v; rfl
            · norm_num; ring
          rw [hd.deriv]
          linarith [hc4 t ht0]
      have hle := hg (Set.mem_Ici.mpr le_rfl) hu hu
      simp only [g, Real.sin_zero] at hle
      linarith
    have hcos_ge : 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 ≤ Real.cos θ := by
      let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
      have hg : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro t _
          exact ((Real.hasDerivAt_cos t).sub
            ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).continuousAt.continuousWithinAt
        · intro t _
          exact ((Real.hasDerivAt_cos t).sub
            ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := interior_subset ht
          have hd : HasDerivAt g ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
            convert (Real.hasDerivAt_cos t).sub
              ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
                ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)) using 1
            norm_num; ring
          rw [hd.deriv]
          linarith [hs5 t ht0]
      have hle := hg (Set.mem_Ici.mpr le_rfl) hθ_nonneg hθ_nonneg
      simp only [g, Real.cos_zero] at hle
      linarith
    -- Since θ < 7663/10000 and 1 - x^2/2 + x^4/24 - x^6/720 is decreasing on [0, 1],
    -- compare via θ^2 < (7663/10000)^2
    have hθ2_le : θ ^ 2 ≤ (7663 / 10000 : ℝ) ^ 2 := by nlinarith
    have hpoly : (67 / 93 : ℝ) < 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 := by
      have hu0 : 0 ≤ (7663 / 10000 : ℝ) ^ 2 - θ ^ 2 := by linarith
      have ht2_0 : 0 ≤ θ ^ 2 := sq_nonneg θ
      have hdec : 1 - (7663 / 10000 : ℝ) ^ 2 / 2 + (7663 / 10000 : ℝ) ^ 4 / 24 -
          (7663 / 10000 : ℝ) ^ 6 / 720 ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 := by
        have hfact : (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720) -
            (1 - (7663 / 10000 : ℝ) ^ 2 / 2 + (7663 / 10000 : ℝ) ^ 4 / 24 -
              (7663 / 10000 : ℝ) ^ 6 / 720) =
            ((7663 / 10000 : ℝ) ^ 2 - θ ^ 2) *
              (1 / 2 - ((7663 / 10000 : ℝ) ^ 2 + θ ^ 2) / 24 +
                ((7663 / 10000 : ℝ) ^ 4 + (7663 / 10000 : ℝ) ^ 2 * θ ^ 2 + θ ^ 4) / 720) := by
          ring
        rw [← sub_nonneg, hfact]
        apply mul_nonneg hu0
        nlinarith [sq_nonneg (θ ^ 2)]
      norm_num at hdec
      linarith
    linarith
  have hlt : θ < Real.arccos (67 / 93) := by
    rw [← Real.arccos_cos hθ_nonneg hθ_le_pi]
    exact Real.arccos_lt_arccos (by norm_num) hcos_gt (Real.cos_le_one θ)
  have hmul : (439 / 10 : ℝ) * Real.pi < 180 * Real.arccos (67 / 93) := by
    dsimp [θ] at hlt; linarith
  have hdiv : (439 / 10 : ℝ) < (180 * Real.arccos (67 / 93)) / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]; exact hmul
  simpa [div_mul_eq_mul_div] using hdiv

end Geodesy.Spherical
