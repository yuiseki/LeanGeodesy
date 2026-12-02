import LeanGeodesy.Spherical.CoveringTriangulationBridge
import LeanGeodesy.Spherical.CoveringBenchmarks

/-!
# Classical L. Fejes Tóth (1943) Spherical Covering Lower Bound for All `N > 2` (P4)

Using the generic P1 covering-to-triangulation bridge and the signed isosceles area theory,
this module formalizes L. Fejes Tóth's (1943) classical lower bound for all `N > 2`:

  `r(N) ≥ arccos (cot (N * π / (6 * (N - 2))) / √3)`

and deduces the global optimality of the regular octahedron for `N = 6` (`covering_6_optimal`).

- **P4.1**: `isoscelesAreaFunction_sum_le_equilateral` proves that any spherical triangle
  inscribed in a small circle of parameter `q ∈ (0, 1)` (circumcenter inside, on an edge,
  or outside) has area at most `3 * f_q(2π / 3) = 6 * arctan (1 / (√3 * cos R)) - π`.
- **P4.2**: `fejesToth_covering_lower_bound` proves L. Fejes Tóth's general lower bound for
  every `N > 2` and every `N`-point covering configuration (including degenerate ones).
- **P4.3**: `covering_6_optimal` combines `fejesToth_covering_lower_bound` at `N = 6` with
  `coveringRadius_octahedron6` to prove `(∃ p : Fin 6 → UnitSphere, IsCovering p r) ↔ arccos (1 / √3) ≤ r`.
-/

namespace Geodesy.Spherical

open Real

/-! ## Section 1: Fixed-circumradius spherical triangle area maximization (P4.1) -/

/-- `isoscelesAreaFunction q` is monotone on `[0, π / 2]` for `0 < q < 1`. -/
private theorem isoscelesAreaFunction_monotoneOn_Icc_pi_div_two {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    MonotoneOn (isoscelesAreaFunction q) (Set.Icc 0 (Real.pi / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
  · intro t _
    exact (hasDerivAt_isoscelesAreaFunction hq0 hq1).continuousAt.continuousWithinAt
  · intro t _
    exact (hasDerivAt_isoscelesAreaFunction hq0 hq1).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_isoscelesAreaFunction hq0 hq1).deriv]
    have hmem := interior_subset ht
    have hcos_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩
    have hden : 0 < 1 + 2 * q * Real.cos t + q ^ 2 := by
      nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    exact div_nonneg (by nlinarith) hden.le

/-- `isoscelesAreaFunction q t ≤ 0` for `t ∈ [π, 2π]` and `0 < q < 1`. -/
private theorem isoscelesAreaFunction_nonpos_of_mem_Icc_pi_two_pi {q t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ht1 : Real.pi ≤ t) (ht2 : t ≤ 2 * Real.pi) :
    isoscelesAreaFunction q t ≤ 0 := by
  unfold isoscelesAreaFunction
  have hden : 0 < 1 + q * Real.cos t := by
    nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  have hsin_np : Real.sin t ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t - Real.pi) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have harg_np : q * Real.sin t / (1 + q * Real.cos t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0.le hsin_np) hden.le
  have harctan_np : Real.arctan (q * Real.sin t / (1 + q * Real.cos t)) ≤ 0 := by
    rw [← Real.arctan_zero]
    exact Real.arctan_mono harg_np
  linarith

/-- P4.1: Global fixed-circumradius area maximization (circumcenter inside, on an edge,
or outside): for `0 < q < 1` and `t₁, t₂, t₃ ≥ 0` with `t₁ + t₂ + t₃ = 2π`,
`f_q(t₁) + f_q(t₂) + f_q(t₃) ≤ 3 * f_q(2π / 3)`. -/
theorem isoscelesAreaFunction_sum_le_equilateral {q t₁ t₂ t₃ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃)
    (hsum : t₁ + t₂ + t₃ = 2 * Real.pi) :
    isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
      3 * isoscelesAreaFunction q (2 * Real.pi / 3) := by
  -- Helper for the case where the third angle exceeds π
  have hgt_pi : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → Real.pi < c → a + b + c = 2 * Real.pi →
      isoscelesAreaFunction q a + isoscelesAreaFunction q b + isoscelesAreaFunction q c ≤
        3 * isoscelesAreaFunction q (2 * Real.pi / 3) := by
    intro a b c ha hb hc habc
    have hab_le_pi : a + b ≤ Real.pi := by linarith
    have hpair := isoscelesAreaFunction_pair_jensen hq0 hq1 ha hb (by linarith)
    have hmid_le : (a + b) / 2 ≤ Real.pi / 2 := by linarith
    have hmono := isoscelesAreaFunction_monotoneOn_Icc_pi_div_two hq0 hq1
      ⟨by linarith, hmid_le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hmid_le
    have hc_np := isoscelesAreaFunction_nonpos_of_mem_Icc_pi_two_pi hq0 hq1 hc.le (by linarith)
    have hjen := isoscelesAreaFunction_three_angle_jensen hq0 hq1
      (t₁ := Real.pi / 2) (t₂ := Real.pi / 2) (t₃ := Real.pi)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by ring)
    rw [isoscelesAreaFunction_pi q] at hjen
    linarith
  by_cases h1 : t₁ ≤ Real.pi
  · by_cases h2 : t₂ ≤ Real.pi
    · by_cases h3 : t₃ ≤ Real.pi
      · exact isoscelesAreaFunction_three_angle_jensen hq0 hq1 ⟨ht₁, h1⟩ ⟨ht₂, h2⟩ ⟨ht₃, h3⟩ hsum
      · push Not at h3
        exact hgt_pi t₁ t₂ t₃ ht₁ ht₂ h3 hsum
    · push Not at h2
      have h := hgt_pi t₁ t₃ t₂ ht₁ ht₃ h2 (by linarith)
      linarith
  · push Not at h1
    have h := hgt_pi t₂ t₃ t₁ ht₂ ht₃ h1 (by linarith)
    linarith

/-- Closed-form equilateral spherical triangle area identity:
for `0 < R < π / 2` and `q = (1 - cos R) / (1 + cos R)`,
`3 * isoscelesAreaFunction q (2π / 3) = 6 * arctan (1 / (√3 * cos R)) - π`. -/
theorem three_mul_isoscelesAreaFunction_two_pi_div_three {R : ℝ}
    (hR0 : 0 < R) (hR : R < Real.pi / 2) :
    let q := (1 - Real.cos R) / (1 + Real.cos R)
    3 * isoscelesAreaFunction q (2 * Real.pi / 3) =
      6 * Real.arctan (1 / (Real.sqrt 3 * Real.cos R)) - Real.pi := by
  intro q
  have hc_pos : 0 < Real.cos R := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hR⟩
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  set u := 1 / (Real.sqrt 3 * Real.cos R)
  set v := 1 / Real.sqrt 3
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hsub : Real.arctan u - Real.arctan v = Real.arctan ((u - v) / (1 + u * v)) := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by nlinarith [mul_pos hu_pos hv_pos])]
    congr 1; ring
  have harc_v : Real.arctan v = Real.pi / 6 := by
    dsimp [v]
    rw [← Real.tan_pi_div_six, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harg_eq : q * Real.sin (2 * Real.pi / 3) / (1 + q * Real.cos (2 * Real.pi / 3)) =
      (u - v) / (1 + u * v) := by
    rw [hsin, hcos]
    dsimp [q, u, v]
    have h1 : 1 + Real.cos R ≠ 0 := by linarith
    have h2 : Real.sqrt 3 * Real.cos R ≠ 0 := (mul_pos hsqrt3 hc_pos).ne'
    have h3 : 1 + 3 * Real.cos R ≠ 0 := by linarith
    have h4 : (1 + Real.cos R) * 2 + -(1 - Real.cos R) ≠ 0 := by linarith
    have h5 : Real.sqrt 3 * Real.cos R * Real.sqrt 3 + 1 ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5, hsqrt3.ne', hc_pos.ne']
    rw [hsq3]; ring
  unfold isoscelesAreaFunction
  rw [harg_eq, ← hsub, harc_v]
  ring

/-! ## Section 2: L. Fejes Tóth's (1943) General Lower Bound for All `N > 2` (P4.2) -/

/-- P4.2: Classical L. Fejes Tóth (1943) general spherical covering lower bound for all `N > 2`:
every `N`-point covering of `S²` has covering radius
`r ≥ arccos (cos ω_N / (√3 * sin ω_N))` where `ω_N = N * π / (6 * (N - 2))`
(equivalently `arccos (cot ω_N / √3)`). -/
theorem fejesToth_covering_lower_bound {N : ℕ} (hN : 2 < N)
    {p : Fin N → UnitSphere} {r : ℝ} (hcov : IsCovering p r) :
    Real.arccos (Real.cos ((N : ℝ) * Real.pi / (6 * ((N : ℝ) - 2))) /
      (Real.sqrt 3 * Real.sin ((N : ℝ) * Real.pi / (6 * ((N : ℝ) - 2))))) ≤ r := by
  by_cases hN3 : N = 3
  · subst hN3
    have harg : ((3 : ℕ) : ℝ) * Real.pi / (6 * (((3 : ℕ) : ℝ) - 2)) = Real.pi / 2 := by
      norm_num; ring
    rw [harg, Real.cos_pi_div_two, zero_div, Real.arccos_zero]
    exact (covering_3_optimal r).1 ⟨p, hcov⟩
  · have hN4 : 4 ≤ N := by omega
    have hN4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    set ω := (N : ℝ) * Real.pi / (6 * ((N : ℝ) - 2))
    have hω_gt : Real.pi / 6 < ω := by
      dsimp [ω]
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      nlinarith [Real.pi_pos]
    have hω_le : ω ≤ Real.pi / 3 := by
      dsimp [ω]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hω_pos : 0 < ω := lt_trans (by positivity) hω_gt
    have hω_lt_pi2 : ω < Real.pi / 2 := lt_of_le_of_lt hω_le (by linarith [Real.pi_pos])
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω_lt_pi2⟩
    have htan_pos : 0 < Real.tan ω := Real.tan_pos_of_pos_of_lt_pi_div_two hω_pos hω_lt_pi2
    have htan_gt : 1 / Real.sqrt 3 < Real.tan ω := by
      rw [← Real.tan_pi_div_six]
      exact Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hω_lt_pi2⟩ hω_gt
    have hcot_eq : Real.cos ω / (Real.sqrt 3 * Real.sin ω) = (Real.tan ω)⁻¹ / Real.sqrt 3 := by
      rw [Real.tan_eq_sin_div_cos, inv_div]; ring
    have hc_pos : 0 < Real.cos ω / (Real.sqrt 3 * Real.sin ω) := by positivity
    have hc_lt1 : Real.cos ω / (Real.sqrt 3 * Real.sin ω) < 1 := by
      rw [hcot_eq, div_lt_one hsqrt3, inv_lt_comm₀ htan_pos hsqrt3]
      simpa [one_div] using htan_gt
    set R₀ := Real.arccos (Real.cos ω / (Real.sqrt 3 * Real.sin ω))
    have hR₀_lt : R₀ < Real.pi / 2 := by
      dsimp [R₀]; rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by linarith) hc_pos hc_lt1.le
    -- Prove R₀ ≤ r by contradiction using the P1 generic bridge!
    by_contra hlt
    push Not at hlt
    obtain ⟨q, r', hgp, hr'0, hr'_lt, hcov', -⟩ :=
      exists_generalPosition_covering_lt p hlt hR₀_lt hcov
    have hr'_pi2 : r' < Real.pi / 2 := lt_trans hr'_lt hR₀_lt
    -- Any acute covering with N points has r' > 0 (since N points cannot cover all of S² with radius 0)
    have hr'_pos : 0 < r' := by
      by_contra h0; push Not at h0
      have hr'eq : r' = 0 := le_antisymm h0 hr'0
      -- Since T exists at r' < R₀, actually even easier: take any face f of T; h_f < 1 gives cos r' < 1!
      have T := triangulation_of_generalPosition_covering hgp hr'0 le_rfl hr'_pi2 hcov'
      have hF_pos : 0 < T.F := by rw [T.hF]; omega
      have hq_pos := T.hq_pos ⟨0, hF_pos⟩
      have hq_le := T.hq_le ⟨0, hF_pos⟩
      have hq0_eq : (1 - Real.cos r') / (1 + Real.cos r') = 0 := by
        rw [hr'eq, Real.cos_zero]; norm_num
      linarith
    let T := triangulation_of_generalPosition_covering hgp hr'0 le_rfl hr'_pi2 hcov'
    set q' := (1 - Real.cos r') / (1 + Real.cos r')
    have hcos_r'_pos : 0 < Real.cos r' :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr'_pi2⟩
    have hcos_r'_lt1 : Real.cos r' < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨hr'0, by linarith [Real.pi_pos]⟩ hr'_pos
    have hq'_pos : 0 < q' := div_pos (by linarith) (by linarith)
    have hq'_lt1 : q' < 1 := by dsimp [q']; rw [div_lt_one (by linarith)]; linarith
    -- Each face has area ≤ 3 * f_{q'}(2π / 3)
    have hface_le : ∀ f : Fin T.F,
        isoscelesAreaFunction (T.qFace f) (T.tFace f 0) +
        isoscelesAreaFunction (T.qFace f) (T.tFace f 1) +
        isoscelesAreaFunction (T.qFace f) (T.tFace f 2) ≤
        3 * isoscelesAreaFunction q' (2 * Real.pi / 3) := by
      intro f
      have hqf0 := T.hq_pos f
      have hqf_le := T.hq_le f
      have hqf_lt1 : T.qFace f < 1 := lt_of_le_of_lt hqf_le hq'_lt1
      have h1 := isoscelesAreaFunction_sum_le_equilateral hqf0 hqf_lt1
        (T.ht_nonneg f 0) (T.ht_nonneg f 1) (T.ht_nonneg f 2) (T.ht_sum f)
      -- f_q(2π / 3) is monotone in q on (0, 1) since sin(2π/3) > 0!
      have h2 : isoscelesAreaFunction (T.qFace f) (2 * Real.pi / 3) ≤
          isoscelesAreaFunction q' (2 * Real.pi / 3) := by
        unfold isoscelesAreaFunction
        have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
            Real.sin_pi_sub, Real.sin_pi_div_three]
        have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
          rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
            Real.cos_pi_sub, Real.cos_pi_div_three]
        rw [hsin, hcos]
        have harg : T.qFace f * (Real.sqrt 3 / 2) / (1 + T.qFace f * -(1 / 2)) ≤
            q' * (Real.sqrt 3 / 2) / (1 + q' * -(1 / 2)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [hsqrt3]
        linarith [Real.arctan_mono harg]
      linarith
    have h4pi_le : 4 * Real.pi ≤
        (2 * (N : ℝ) - 4) * (6 * Real.arctan (1 / (Real.sqrt 3 * Real.cos r')) - Real.pi) := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hface_le f)
      rw [T.harea_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        T.hF, three_mul_isoscelesAreaFunction_two_pi_div_three hr'_pos hr'_pi2] at hsum
      have hcast : ((2 * N - 4 : ℕ) : ℝ) = 2 * (N : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega : 4 ≤ 2 * N), Nat.cast_mul]; norm_num
      rwa [hcast] at hsum
    have hω_le_arc : ω ≤ Real.arctan (1 / (Real.sqrt 3 * Real.cos r')) := by
      dsimp [ω]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have htan_le : Real.tan ω ≤ 1 / (Real.sqrt 3 * Real.cos r') := by
      have harc_lt : Real.arctan (1 / (Real.sqrt 3 * Real.cos r')) < Real.pi / 2 :=
        Real.arctan_lt_pi_div_two _
      have harc_gt : -(Real.pi / 2) < Real.arctan (1 / (Real.sqrt 3 * Real.cos r')) :=
        Real.neg_pi_div_two_lt_arctan _
      have hm := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], hω_lt_pi2⟩ ⟨harc_gt, harc_lt⟩ hω_le_arc
      rwa [Real.tan_arctan] at hm
    have hcos_le : Real.cos r' ≤ Real.cos ω / (Real.sqrt 3 * Real.sin ω) := by
      rw [hcot_eq]
      have h1 : Real.tan ω * (Real.sqrt 3 * Real.cos r') ≤ 1 :=
        (le_div_iff₀ (mul_pos hsqrt3 hcos_r'_pos)).mp htan_le
      rw [le_div_iff₀ hsqrt3]
      have h2 : Real.cos r' * Real.sqrt 3 ≤ (Real.tan ω)⁻¹ := by
        rw [le_inv_comm₀ (mul_pos hcos_r'_pos hsqrt3) htan_pos, ← one_div,
          le_div_iff₀ (mul_pos hcos_r'_pos hsqrt3)]
        linarith
      exact h2
    have hcos_gt : Real.cos ω / (Real.sqrt 3 * Real.sin ω) < Real.cos r' := by
      have h := Real.strictAntiOn_cos
        ⟨hr'0, by linarith [Real.pi_pos]⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hr'_lt
      rwa [Real.cos_arccos (by linarith) hc_lt1.le] at h
    linarith

/-! ## Section 3: Global Optimality of the Regular Octahedron for `N = 6` (P4.3) -/

/-- P4.3: Global optimality of the regular octahedron for `N = 6` equal spherical caps:
6 closed caps of radius `r` cover `S²` if and only if `arccos (1 / √3) ≤ r` (`≈ 54.7356°`). -/
theorem covering_6_optimal (r : ℝ) :
    (∃ p : Fin 6 → UnitSphere, IsCovering p r) ↔ Real.arccos (1 / Real.sqrt 3) ≤ r := by
  constructor
  · rintro ⟨p, hcov⟩
    have h := fejesToth_covering_lower_bound (N := 6) (by omega) hcov
    have harg : ((6 : ℕ) : ℝ) * Real.pi / (6 * (((6 : ℕ) : ℝ) - 2)) = Real.pi / 4 := by
      norm_num; ring
    rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
    have hsimp : Real.sqrt 2 / 2 / (Real.sqrt 3 * (Real.sqrt 2 / 2)) = 1 / Real.sqrt 3 := by
      have h2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
      field_simp [h2]
    rwa [hsimp] at h
  · intro hr
    refine ⟨octahedron6, ?_⟩
    have hrad : coveringRadius (by norm_num : 1 ≤ 6) octahedron6 ≤ r := by
      rw [coveringRadius_octahedron6]; exact hr
    exact (coveringRadius_le_iff (by norm_num : 1 ≤ 6) octahedron6 r).mp hrad

end Geodesy.Spherical
