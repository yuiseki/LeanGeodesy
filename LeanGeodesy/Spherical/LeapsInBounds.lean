import LeanGeodesy.Spherical.CoveringLowerBound
import LeanGeodesy.Spherical.VertexAngleSum
import LeanGeodesy.Spherical.CoveringTriangulationBridge
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Compatibility with Leaps in Bounds spherical-covering statements

The target repository states covering radii in degrees and uses vectors in
`EuclideanSpace ℝ (Fin 3)`. This file proves the exact degree-valued lower and
upper statements for two and three caps from LeanGeodesy's geodesic covering
theorems. The propositions below unfold Leaps in Bounds' `Covers`,
`LowerBound`, and `UpperBound` definitions.
-/

namespace Geodesy.Spherical

open Real InnerProductGeometry

private noncomputable def externalConfig {n : ℕ} (x : Fin n → E3)
    (hx : ∀ i, ‖x i‖ = 1) : Fin n → UnitSphere := fun i => ⟨x i, hx i⟩

private theorem angle_eq_geoDist (u v : UnitSphere) :
    InnerProductGeometry.angle u.1 v.1 = geoDist u v := by
  rw [InnerProductGeometry.angle, geoDist_eq_arccos_inner]
  rw [u.2, v.2]
  norm_num

private theorem externalCovers_iff_isCovering {n : ℕ} (a : ℝ) (x : Fin n → E3)
    (hx : ∀ i, ‖x i‖ = 1) :
    ((∀ i, ‖x i‖ = 1) ∧
      ∀ y : E3, ‖y‖ = 1 →
        ∃ i, InnerProductGeometry.angle (x i) y ≤ a * Real.pi / 180) ↔
      IsCovering (externalConfig x hx) (a * Real.pi / 180) := by
  constructor
  · rintro ⟨_, hcover⟩ y
    obtain ⟨i, hi⟩ := hcover y.1 y.2
    refine ⟨i, ?_⟩
    change geoDist (externalConfig x hx i) y ≤ a * Real.pi / 180
    rw [← angle_eq_geoDist]
    simpa [externalConfig] using hi
  · intro hcover
    refine ⟨hx, ?_⟩
    intro y hy
    let uy : UnitSphere := ⟨y, hy⟩
    obtain ⟨i, hi⟩ := hcover uy
    refine ⟨i, ?_⟩
    change geoDist (externalConfig x hx i) uy ≤ a * Real.pi / 180 at hi
    change InnerProductGeometry.angle (externalConfig x hx i).1 uy.1 ≤ a * Real.pi / 180
    rw [angle_eq_geoDist]
    exact hi

private theorem degree_of_rad_lower_bound {a : ℝ}
    (h : Real.pi / 2 ≤ a * Real.pi / 180) : (90 : ℝ) ≤ a := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hmul : (90 : ℝ) * Real.pi ≤ a * Real.pi := by nlinarith
  have hmul' : Real.pi * 90 ≤ Real.pi * a := by nlinarith
  exact (mul_le_mul_iff_right₀ hp).mp hmul'

private theorem external_lower_bound_of_isCovering {n : ℕ} (a : ℝ)
    (x : Fin n → E3) (hx : ∀ i, ‖x i‖ = 1)
    (hcover : IsCovering (externalConfig x hx) (a * Real.pi / 180))
    (hoptimal : ∀ r : ℝ, (∃ p : Fin n → UnitSphere, IsCovering p r) →
      Real.pi / 2 ≤ r) : (90 : ℝ) ≤ a := by
  exact degree_of_rad_lower_bound (hoptimal _ ⟨externalConfig x hx, hcover⟩)

/-- Leaps in Bounds' `LowerBound 2 90`, with its `Covers` definition unfolded.
This is a formalization of the known exact value, not a new bound. -/
theorem leaps_sphericalCovering_lower_two :
    ∀ a : ℝ, ∀ x : Fin 2 → E3,
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : E3, ‖y‖ = 1 →
          ∃ i, InnerProductGeometry.angle (x i) y ≤ a * Real.pi / 180) →
        (90 : ℝ) ≤ a := by
  intro a x hc
  have hcover := (externalCovers_iff_isCovering a x hc.1).mp hc
  exact external_lower_bound_of_isCovering a x hc.1 hcover
    (fun r h => (covering_2_optimal r).1 h)

/-- Leaps in Bounds' `LowerBound 3 90`, with its `Covers` definition unfolded.
This is a formalization of the known exact value, not a new bound. -/
theorem leaps_sphericalCovering_lower_three :
    ∀ a : ℝ, ∀ x : Fin 3 → E3,
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : E3, ‖y‖ = 1 →
          ∃ i, InnerProductGeometry.angle (x i) y ≤ a * Real.pi / 180) →
        (90 : ℝ) ≤ a := by
  intro a x hc
  have hcover := (externalCovers_iff_isCovering a x hc.1).mp hc
  exact external_lower_bound_of_isCovering a x hc.1 hcover
    (fun r h => by
      have h' := (covering_3_optimal r).1 h
      linarith)

/-- The exact degree-valued lower bound for four caps. Its value is not a
Leaps in Bounds radical, so this theorem is a compatibility result and does
not by itself produce the site's decimal certificate. -/
theorem leaps_sphericalCovering_lower_four_exact :
    ∀ a : ℝ, ∀ x : Fin 4 → E3,
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : E3, ‖y‖ = 1 →
          ∃ i, InnerProductGeometry.angle (x i) y ≤ a * Real.pi / 180) →
        (180 / Real.pi * Real.arccos (1 / 3)) ≤ a := by
  intro a x hc
  have hcover := (externalCovers_iff_isCovering a x hc.1).mp hc
  have hr := (covering_4_optimal (a * Real.pi / 180)).1
    ⟨externalConfig x hc.1, hcover⟩
  have hscale : 0 ≤ 180 / Real.pi := by positivity
  calc
    180 / Real.pi * Real.arccos (1 / 3) =
        Real.arccos (1 / 3) * (180 / Real.pi) := by ring
    _ ≤ (a * Real.pi / 180) * (180 / Real.pi) :=
        mul_le_mul_of_nonneg_right hr hscale
    _ = a := by field_simp [Real.pi_ne_zero]

/-- A coarse rational degree lower bound for four caps. This is a rigorous
fallback certificate value; it is not the sharper decimal bound in the site's
current upper certificate. -/
theorem sphericalCovering_four_lower_70_le_exact_angle :
    (70 : ℝ) ≤ 180 / Real.pi * Real.arccos (1 / 3) := by
  let x : ℝ := Real.pi / 9
  have hxlo : (157 / 450 : ℝ) < x := by
    dsimp [x]
    nlinarith [Real.pi_gt_d2]
  have hxhi : x < (7 / 20 : ℝ) := by
    dsimp [x]
    nlinarith [Real.pi_lt_d2]
  have hxpos : 0 < x := by linarith
  have hcub : x ^ 3 ≤ (7 / 20 : ℝ) ^ 3 := by
    gcongr
  have hsin := Real.sin_gt_sub_cube hxpos
  have hsinlower : (1 / 3 : ℝ) < Real.sin x := by
    have hrat : (1 / 3 : ℝ) < 157 / 450 - (7 / 20 : ℝ) ^ 3 / 6 := by norm_num
    linarith
  have hcos : (1 / 3 : ℝ) < Real.cos (70 * Real.pi / 180) := by
    rw [show 70 * Real.pi / 180 = Real.pi / 2 - x by dsimp [x]; ring,
      Real.cos_pi_div_two_sub]
    exact hsinlower
  have hangle_nonneg : 0 ≤ 70 * Real.pi / 180 := by positivity
  have hangle_le_pi : 70 * Real.pi / 180 ≤ Real.pi := by
    nlinarith [Real.pi_pos]
  have harccos : 70 * Real.pi / 180 ≤ Real.arccos (1 / 3) := by
    calc
      70 * Real.pi / 180 = Real.arccos (Real.cos (70 * Real.pi / 180)) := by
        symm
        exact Real.arccos_cos hangle_nonneg hangle_le_pi
      _ ≤ Real.arccos (1 / 3) := Real.arccos_le_arccos hcos.le
  have hscale : 0 < 180 / Real.pi := by positivity
  have := mul_le_mul_of_nonneg_left harccos hscale.le
  calc
    70 = 180 / Real.pi * (70 * Real.pi / 180) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ 180 / Real.pi * Real.arccos (1 / 3) := this

/-- Leaps in Bounds' `UpperBound 2 90`, with its `Covers` definition unfolded. -/
theorem leaps_sphericalCovering_upper_two :
    ∃ x : Fin 2 → E3,
      (∀ i, ‖x i‖ = 1) ∧
        ∀ y : E3, ‖y‖ = 1 →
          ∃ i, InnerProductGeometry.angle (x i) y ≤ (90 : ℝ) * Real.pi / 180 := by
  let x : Fin 2 → E3 := fun i => (poles2 i).1
  have hx : ∀ i, ‖x i‖ = 1 := fun i => (poles2 i).2
  refine ⟨x, hx, ?_⟩
  have hsum : ∑ i, (poles2 i).1 = 0 := by
    rw [Fin.sum_univ_two]
    simp only [poles2, vec3_add]
    ext i
    fin_cases i <;> simp
  have hcover : IsCovering poles2 (Real.pi / 2) :=
    isCovering_pi_div_two_of_sum_eq_zero (by norm_num) hsum
  have hp : externalConfig x hx = poles2 := by
    funext i
    rfl
  have hr : (90 : ℝ) * Real.pi / 180 = Real.pi / 2 := by ring
  have hcover' : IsCovering (externalConfig x hx) (90 * Real.pi / 180) := by
    rw [hp, hr]
    exact hcover
  have hex := (externalCovers_iff_isCovering (90 : ℝ) x hx).mpr hcover'
  exact hex.2

/-- Leaps in Bounds' `UpperBound 3 90`, with its `Covers` definition unfolded. -/
theorem leaps_sphericalCovering_upper_three :
    ∃ x : Fin 3 → E3,
      (∀ i, ‖x i‖ = 1) ∧
        ∀ y : E3, ‖y‖ = 1 →
          ∃ i, InnerProductGeometry.angle (x i) y ≤ (90 : ℝ) * Real.pi / 180 := by
  let x : Fin 3 → E3 := fun i => (eqTriangle3 i).1
  have hx : ∀ i, ‖x i‖ = 1 := fun i => (eqTriangle3 i).2
  refine ⟨x, hx, ?_⟩
  have hsum : ∑ i, (eqTriangle3 i).1 = 0 := by
    rw [Fin.sum_univ_three]
    simp only [eqTriangle3, vec3_add]
    ext i
    fin_cases i <;> (simp; try ring)
  have hcover : IsCovering eqTriangle3 (Real.pi / 2) :=
    isCovering_pi_div_two_of_sum_eq_zero (by norm_num) hsum
  have hp : externalConfig x hx = eqTriangle3 := by
    funext i
    rfl
  have hr : (90 : ℝ) * Real.pi / 180 = Real.pi / 2 := by ring
  have hcover' : IsCovering (externalConfig x hx) (90 * Real.pi / 180) := by
    rw [hp, hr]
    exact hcover
  have hex := (externalCovers_iff_isCovering (90 : ℝ) x hx).mpr hcover'
  exact hex.2

/-- Unconditional Leaps in Bounds `LowerBound 9 (439 / 10)` for `spherical-covering-9`,
with `Covers` unfolded using only Mathlib's `EuclideanSpace ℝ (Fin 3)` and
`InnerProductGeometry.angle`. Strictly improves L. Fejes Tóth's 1943 lower bound
(`≈ 43.6164°`) with zero extra hypotheses. -/
theorem leaps_sphericalCovering_lower_nine_43_9 :
    ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ = 1 →
            ∃ i, InnerProductGeometry.angle (x i) y ≤
              b * Real.pi / 180) →
      (439 / 10 : ℝ) ≤ b := by
  intro b x hc
  have hcover := (externalCovers_iff_isCovering b x hc.1).mp hc
  have hlt := covering_nine_lower_43_9 hcover
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : Real.pi * (439 / 10 : ℝ) < Real.pi * b := by linarith
  exact ((mul_lt_mul_iff_right₀ hpi).mp hmul).le

/-- Unconditional Leaps in Bounds `RadicalLowerBound 9 [(439, 1)] 10` for `spherical-covering-9`,
with `Covers`, `LowerBound`, and `LeapsInBounds.radical` fully unfolded into Mathlib definitions
so that it matches `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(439, 1)] 10` by
`Iff.rfl`. -/
theorem leaps_sphericalCovering_radicalLower_nine_43_9 :
    ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ = 1 →
            ∃ i, InnerProductGeometry.angle (x i) y ≤
              b * Real.pi / 180) →
      ((([(439, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / (10 : ℕ)) ≤ b := by
  intro b x hc
  have h := leaps_sphericalCovering_lower_nine_43_9 b x hc
  simpa [Real.sqrt_one] using h

/-- Elementary 6th-order Taylor lower bound `1 - u²/2 + u⁴/24 - u⁶/720 ≤ cos u` for `u ≥ 0`. -/
theorem one_sub_sq_add_pow4_sub_pow6_le_cos {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
  have hs3 : ∀ v : ℝ, 0 ≤ v → v - v ^ 3 / 6 ≤ Real.sin v := by
    intro v hv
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
          · funext w; rfl
          · norm_num; ring
        rw [hd.deriv]
        linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    have hle := hg (Set.mem_Ici.mpr le_rfl) hv hv
    simp only [g, Real.sin_zero] at hle
    linarith
  have hc4 : ∀ v : ℝ, 0 ≤ v → Real.cos v ≤ 1 - v ^ 2 / 2 + v ^ 4 / 24 := by
    intro v hv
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
    have hle := hg (Set.mem_Ici.mpr le_rfl) hv hv
    simp only [g, Real.cos_zero] at hle
    linarith
  have hs5 : ∀ v : ℝ, 0 ≤ v → Real.sin v ≤ v - v ^ 3 / 6 + v ^ 5 / 120 := by
    intro v hv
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
          · funext w; rfl
          · norm_num; ring
        rw [hd.deriv]
        linarith [hc4 t ht0]
    have hle := hg (Set.mem_Ici.mpr le_rfl) hv hv
    simp only [g, Real.sin_zero] at hle
    linarith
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
  have hle := hg (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, Real.cos_zero] at hle
  linarith

/-- P2.1: Sharper rational degree lower bound `43.909° < (180 / π) * arccos (67 / 93)`
extracted directly from the existing `q₀ = 13 / 80` threshold (`≈ 43.909998°`). -/
theorem arccos_67_div_93_gt_43_909_deg :
    (43909 / 1000 : ℝ) < (180 / Real.pi) * Real.arccos (67 / 93) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  set θ := (43909 / 1000 : ℝ) * Real.pi / 180
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hθ_le_pi : θ ≤ Real.pi := by dsimp [θ]; linarith
  have hθ_lt : θ < 766357 / 1000000 := by dsimp [θ]; linarith
  have hcos_ge := one_sub_sq_add_pow4_sub_pow6_le_cos hθ_nonneg
  have hθ2_le : θ ^ 2 ≤ (766357 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hcos_gt : (67 / 93 : ℝ) < Real.cos θ := by
    have hu0 : 0 ≤ (766357 / 1000000 : ℝ) ^ 2 - θ ^ 2 := by linarith
    have ht2_0 : 0 ≤ θ ^ 2 := sq_nonneg θ
    have hdec : 1 - (766357 / 1000000 : ℝ) ^ 2 / 2 + (766357 / 1000000 : ℝ) ^ 4 / 24 -
        (766357 / 1000000 : ℝ) ^ 6 / 720 ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 := by
      have hfact : (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720) -
          (1 - (766357 / 1000000 : ℝ) ^ 2 / 2 + (766357 / 1000000 : ℝ) ^ 4 / 24 -
            (766357 / 1000000 : ℝ) ^ 6 / 720) =
          ((766357 / 1000000 : ℝ) ^ 2 - θ ^ 2) *
            (1 / 2 - ((766357 / 1000000 : ℝ) ^ 2 + θ ^ 2) / 24 +
              ((766357 / 1000000 : ℝ) ^ 4 + (766357 / 1000000 : ℝ) ^ 2 * θ ^ 2 + θ ^ 4) / 720) := by
        ring
      rw [← sub_nonneg, hfact]
      apply mul_nonneg hu0
      nlinarith [sq_nonneg (θ ^ 2)]
    norm_num at hdec
    linarith
  have hlt : θ < Real.arccos (67 / 93) := by
    rw [← Real.arccos_cos hθ_nonneg hθ_le_pi]
    exact Real.arccos_lt_arccos (by norm_num) hcos_gt (Real.cos_le_one θ)
  have hmul : (43909 / 1000 : ℝ) * Real.pi < 180 * Real.arccos (67 / 93) := by
    dsimp [θ] at hlt; linarith
  have hdiv : (43909 / 1000 : ℝ) < (180 * Real.arccos (67 / 93)) / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]; exact hmul
  simpa [div_mul_eq_mul_div] using hdiv

/-- P2.1: Unconditional Leaps in Bounds `LowerBound 9 (43909 / 1000)` (`43.909°`),
derived from `covering_nine_lower_arccos_67_93` via the P1 generic bridge. -/
theorem leaps_sphericalCovering_lower_nine_43_909 :
    ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ = 1 →
            ∃ i, InnerProductGeometry.angle (x i) y ≤
              b * Real.pi / 180) →
      (43909 / 1000 : ℝ) ≤ b := by
  intro b x hc
  have hcover := (externalCovers_iff_isCovering b x hc.1).mp hc
  have harc := covering_nine_lower_arccos_67_93 hcover
  have hdeg := arccos_67_div_93_gt_43_909_deg
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul1 : (43909 / 1000 : ℝ) * Real.pi < 180 * Real.arccos (67 / 93) := by
    have h1 : (43909 / 1000 : ℝ) < (180 * Real.arccos (67 / 93)) / Real.pi := by
      simpa [div_mul_eq_mul_div] using hdeg
    rwa [lt_div_iff₀ hpi] at h1
  have hmul2 : Real.pi * (43909 / 1000 : ℝ) < Real.pi * b := by linarith
  exact ((mul_lt_mul_iff_right₀ hpi).mp hmul2).le

/-- P2.1: Unconditional Leaps in Bounds `RadicalLowerBound 9 [(43909, 1)] 1000` (`43.909°`),
matching `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(43909, 1)] 1000` by `Iff.rfl`. -/
theorem leaps_sphericalCovering_radicalLower_nine_43_909 :
    ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ = 1 →
            ∃ i, InnerProductGeometry.angle (x i) y ≤
              b * Real.pi / 180) →
      ((([(43909, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / (1000 : ℕ)) ≤ b := by
  intro b x hc
  have h := leaps_sphericalCovering_lower_nine_43_909 b x hc
  simpa [Real.sqrt_one] using h

/-- Reusable 6th-order Taylor degree-conversion helper (P3.4):
proves `deg < (180 / π) * arccos c` from a rational upper bound `θHi` on `deg * π / 180`
such that `c < 1 - θHi^2 / 2 + θHi^4 / 24 - θHi^6 / 720`. -/
theorem arccos_gt_deg_of_taylor {deg c θHi : ℝ}
    (hdeg0 : 0 ≤ deg) (hdeg180 : deg ≤ 180)
    (hc_ge : -1 ≤ c)
    (hθ : deg * 3.14159265358979323847 / 180 ≤ θHi)
    (hθ_le : θHi ≤ 2)
    (hpoly : c < 1 - θHi ^ 2 / 2 + θHi ^ 4 / 24 - θHi ^ 6 / 720) :
    deg < (180 / Real.pi) * Real.arccos c := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  set θ := deg * Real.pi / 180
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hθ_le_pi : θ ≤ Real.pi := by
    dsimp [θ]
    nlinarith
  have hθ_le_hi : θ ≤ θHi := by
    have h1 : deg * Real.pi / 180 ≤ deg * 3.14159265358979323847 / 180 := by
      have : deg * Real.pi ≤ deg * 3.14159265358979323847 :=
        mul_le_mul_of_nonneg_left hpi_hi.le hdeg0
      linarith
    exact le_trans h1 hθ
  have hcos_ge := one_sub_sq_add_pow4_sub_pow6_le_cos hθ_nonneg
  have hθ2_le : θ ^ 2 ≤ θHi ^ 2 := by nlinarith
  have hdec : 1 - θHi ^ 2 / 2 + θHi ^ 4 / 24 - θHi ^ 6 / 720 ≤
      1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 := by
    have hfact : (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720) -
        (1 - θHi ^ 2 / 2 + θHi ^ 4 / 24 - θHi ^ 6 / 720) =
        (θHi ^ 2 - θ ^ 2) *
          (1 / 2 - (θHi ^ 2 + θ ^ 2) / 24 + (θHi ^ 4 + θHi ^ 2 * θ ^ 2 + θ ^ 4) / 720) := by
      ring
    rw [← sub_nonneg, hfact]
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg (θ ^ 2), sq_nonneg (θHi ^ 2)]
  have hcos_gt : c < Real.cos θ := by linarith
  have hlt : θ < Real.arccos c := by
    rw [← Real.arccos_cos hθ_nonneg hθ_le_pi]
    exact Real.arccos_lt_arccos hc_ge hcos_gt (Real.cos_le_one θ)
  have hmul : deg * Real.pi < 180 * Real.arccos c := by
    dsimp [θ] at hlt; linarith
  have hdiv : deg < (180 * Real.arccos c) / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]; exact hmul
  simpa [div_mul_eq_mul_div] using hdiv

/-- Generic Leaps in Bounds `LowerBound n deg` transfer from an unconditional `arccos` lower bound. -/
theorem leaps_sphericalCovering_lower_of_arccos {n : ℕ} {c deg : ℝ}
    (hcov_arccos : ∀ {p : Fin n → UnitSphere} {r : ℝ}, IsCovering p r → Real.arccos c ≤ r)
    (hdeg : deg < (180 / Real.pi) * Real.arccos c) :
    ∀ b : ℝ, ∀ x : Fin n → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ = 1 →
            ∃ i, InnerProductGeometry.angle (x i) y ≤
              b * Real.pi / 180) →
      deg ≤ b := by
  intro b x hc
  have hcover := (externalCovers_iff_isCovering b x hc.1).mp hc
  have harc := hcov_arccos hcover
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul1 : deg * Real.pi < 180 * Real.arccos c := by
    have h1 : deg < (180 * Real.arccos c) / Real.pi := by
      simpa [div_mul_eq_mul_div] using hdeg
    rwa [lt_div_iff₀ hpi] at h1
  have hmul2 : Real.pi * deg < Real.pi * b := by linarith
  exact ((mul_lt_mul_iff_right₀ hpi).mp hmul2).le

/-- Generic Leaps in Bounds `RadicalLowerBound n [(num, 1)] den` transfer. -/
theorem leaps_sphericalCovering_radicalLower_of_arccos {n : ℕ} {c : ℝ} {num : ℤ} {den : ℕ}
    (hcov_arccos : ∀ {p : Fin n → UnitSphere} {r : ℝ}, IsCovering p r → Real.arccos c ≤ r)
    (hdeg : ((num : ℝ) / (den : ℕ)) < (180 / Real.pi) * Real.arccos c) :
    ∀ b : ℝ, ∀ x : Fin n → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ = 1 →
            ∃ i, InnerProductGeometry.angle (x i) y ≤
              b * Real.pi / 180) →
      ((([(num, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / (den : ℕ)) ≤ b := by
  intro b x hc
  have h := leaps_sphericalCovering_lower_of_arccos hcov_arccos hdeg b x hc
  simpa [Real.sqrt_one] using h

end Geodesy.Spherical
