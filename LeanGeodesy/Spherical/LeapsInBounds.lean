import LeanGeodesy.Spherical.CoveringLowerBound
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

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

end Geodesy.Spherical
