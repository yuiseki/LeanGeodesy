import LeanGeodesy.Spherical.TriangleAngle
import LeanGeodesy.Spherical.IsoscelesArea

/-!
# Coordinate model for an isosceles spherical triangle

This module connects the analytic sector-area function to the existing
vertex-based spherical triangle and its Girard area theorem.
-/

namespace Geodesy.Spherical

open Real InnerProductGeometry
open scoped RealInnerProductSpace

private theorem unitVec3_of_sq {x y z : ℝ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ‖vec3 x y z‖ = 1 := by
  have hs : ‖vec3 x y z‖ ^ 2 = 1 := by rw [norm_vec3_sq]; exact h
  have hn := norm_nonneg (vec3 x y z)
  nlinarith

/-- The north-pole vertex of the standard isosceles configuration. -/
noncomputable def isoscelesNorth : UnitSphere :=
  ⟨vec3 0 0 1, unitVec3_of_sq (by norm_num)⟩

/-- One base vertex, at angular distance `R` from the north pole. -/
noncomputable def isoscelesBaseLeft (R : ℝ) : UnitSphere :=
  ⟨vec3 (sin R) 0 (cos R), unitVec3_of_sq (by nlinarith [sin_sq_add_cos_sq R])⟩

/-- The other base vertex, separated from the first by apex angle `t`. -/
noncomputable def isoscelesBaseRight (R t : ℝ) : UnitSphere :=
  ⟨vec3 (sin R * cos t) (sin R * sin t) (cos R), by
    apply unitVec3_of_sq
    have hs := sin_sq_add_cos_sq R
    have ht := sin_sq_add_cos_sq t
    nlinarith [sq_nonneg (sin R), sq_nonneg (cos R)]⟩

theorem inner_isoscelesNorth_baseLeft (R : ℝ) :
    inner ℝ isoscelesNorth.1 (isoscelesBaseLeft R).1 = cos R := by
  simp [isoscelesNorth, isoscelesBaseLeft, inner_vec3]

theorem inner_isoscelesNorth_baseRight (R t : ℝ) :
    inner ℝ isoscelesNorth.1 (isoscelesBaseRight R t).1 = cos R := by
  simp [isoscelesNorth, isoscelesBaseRight, inner_vec3]

theorem inner_isoscelesBaseLeft_baseRight (R t : ℝ) :
    inner ℝ (isoscelesBaseLeft R).1 (isoscelesBaseRight R t).1 =
      cos R ^ 2 + sin R ^ 2 * cos t := by
  simp [isoscelesBaseLeft, isoscelesBaseRight, inner_vec3]
  ring

/-- The oriented cross product of the two base vertices has positive north
component when the apex angle is strictly between zero and π. -/
theorem sphericalCross_isoscelesBaseLeft_baseRight (R t : ℝ) :
    sphericalCross (isoscelesBaseLeft R).1 (isoscelesBaseRight R t).1 =
      vec3 (-cos R * sin R * sin t)
        (sin R * cos R * (cos t - 1)) (sin R ^ 2 * sin t) := by
  ext i
  fin_cases i <;>
    simp [sphericalCross, isoscelesBaseLeft, isoscelesBaseRight,
      cross_apply, vec3] <;> ring

private theorem sphericalCross_north_baseLeft (R : ℝ) :
    sphericalCross isoscelesNorth.1 (isoscelesBaseLeft R).1 =
      vec3 0 (sin R) 0 := by
  ext i
  fin_cases i <;> simp [sphericalCross, isoscelesNorth, isoscelesBaseLeft,
    cross_apply, vec3]

private theorem sphericalCross_baseRight_north (R t : ℝ) :
    sphericalCross (isoscelesBaseRight R t).1 isoscelesNorth.1 =
      vec3 (sin R * sin t) (-sin R * cos t) 0 := by
  ext i
  fin_cases i <;> simp [sphericalCross, isoscelesNorth, isoscelesBaseRight,
    cross_apply, vec3]

/-- The standard coordinate configuration is a positive nondegenerate
spherical triangle for acute circumradius and interior apex angle. -/
theorem isoscelesStandard_isPositive {R t : ℝ}
    (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    IsPositiveSphericalTriangle isoscelesNorth
      (isoscelesBaseLeft R) (isoscelesBaseRight R t) := by
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR0 (by linarith)
  have hh : 0 < cos R := cos_pos_of_mem_Ioo ⟨by linarith, hRhalf⟩
  have ht : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 htπ
  have hcross := sphericalCross_isoscelesBaseLeft_baseRight R t
  have hdet : 0 < inner ℝ isoscelesNorth.1
      (sphericalCross (isoscelesBaseLeft R).1 (isoscelesBaseRight R t).1) := by
    rw [hcross]
    simp [isoscelesNorth, inner_vec3]
    exact mul_pos (sq_pos_of_pos hs) ht
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [sphericalCross_north_baseLeft]
    intro hz
    have hz1 := congrArg (fun x : E3 => x 1) hz
    simp [vec3] at hz1
    exact hs.ne' hz1
  · rw [hcross]
    intro hz
    have hz2 := congrArg (fun x : E3 => x 2) hz
    simp [vec3] at hz2
    rcases hz2 with hz2 | hz2
    · exact hs.ne' hz2
    · exact ht.ne' hz2
  · rw [sphericalCross_baseRight_north]
    intro hz
    have hz0 := congrArg (fun x : E3 => x 0) hz
    simp [vec3] at hz0
    rcases hz0 with hz0 | hz0
    · exact hs.ne' hz0
    · exact ht.ne' hz0

theorem geoDist_isoscelesNorth_baseLeft {R : ℝ}
    (hR0 : 0 ≤ R) (hRπ : R ≤ Real.pi) :
    geoDist isoscelesNorth (isoscelesBaseLeft R) = R := by
  rw [geoDist_eq_arccos_inner, inner_isoscelesNorth_baseLeft,
    Real.arccos_cos hR0 hRπ]

theorem geoDist_isoscelesNorth_baseRight {R t : ℝ}
    (hR0 : 0 ≤ R) (hRπ : R ≤ Real.pi) :
    geoDist isoscelesNorth (isoscelesBaseRight R t) = R := by
  rw [geoDist_eq_arccos_inner, inner_isoscelesNorth_baseRight,
    Real.arccos_cos hR0 hRπ]

theorem sphericalTangent_isosceles_apex_left (R : ℝ) :
    sphericalTangent isoscelesNorth (isoscelesBaseLeft R) =
      vec3 (sin R) 0 0 := by
  rw [sphericalTangent, inner_isoscelesNorth_baseLeft]
  ext i
  fin_cases i <;>
    simp [isoscelesNorth, isoscelesBaseLeft, vec3]

theorem sphericalTangent_isosceles_apex_right (R t : ℝ) :
    sphericalTangent isoscelesNorth (isoscelesBaseRight R t) =
      vec3 (sin R * cos t) (sin R * sin t) 0 := by
  rw [sphericalTangent, inner_isoscelesNorth_baseRight]
  ext i
  fin_cases i <;>
    simp [isoscelesNorth, isoscelesBaseRight, vec3]

theorem sphericalTangent_isosceles_left_to_apex (R : ℝ) :
    sphericalTangent (isoscelesBaseLeft R) isoscelesNorth =
      vec3 (-cos R * sin R) 0 (sin R ^ 2) := by
  rw [sphericalTangent, real_inner_comm, inner_isoscelesNorth_baseLeft]
  ext i
  fin_cases i
  · simp [isoscelesNorth, isoscelesBaseLeft, vec3]
  · simp [isoscelesNorth, isoscelesBaseLeft, vec3]
  · simp [isoscelesNorth, isoscelesBaseLeft, vec3]
    ring_nf
    nlinarith [sin_sq_add_cos_sq R]

theorem sphericalTangent_isosceles_left_to_right (R t : ℝ) :
    sphericalTangent (isoscelesBaseLeft R) (isoscelesBaseRight R t) =
      vec3 (sin R * cos R ^ 2 * (cos t - 1))
        (sin R * sin t) (cos R * sin R ^ 2 * (1 - cos t)) := by
  rw [sphericalTangent, inner_isoscelesBaseLeft_baseRight]
  have hsum := sin_sq_add_cos_sq R
  have hmul₁ := congrArg (fun x : ℝ => sin R * cos t * x) hsum
  have hmul₂ := congrArg (fun x : ℝ => cos R * x) hsum
  ext i
  fin_cases i <;>
    simp [isoscelesBaseLeft, isoscelesBaseRight, vec3] <;>
    ring_nf <;> nlinarith [hmul₁, hmul₂]

theorem isoscelesStandard_apexAngle {R t : ℝ}
    (hR : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    sphericalInteriorAngle isoscelesNorth (isoscelesBaseLeft R)
      (isoscelesBaseRight R t) = t := by
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR (by linarith [Real.pi_pos])
  have hnL : ‖sphericalTangent isoscelesNorth (isoscelesBaseLeft R)‖ = sin R := by
    rw [sphericalTangent_isosceles_apex_left]
    have hsq := norm_vec3_sq (sin R) 0 0
    simp at hsq
    nlinarith [norm_nonneg (vec3 (sin R) 0 0)]
  have hnR : ‖sphericalTangent isoscelesNorth (isoscelesBaseRight R t)‖ = sin R := by
    rw [sphericalTangent_isosceles_apex_right]
    have hn : ‖vec3 (sin R * cos t) (sin R * sin t) 0‖ ^ 2 = (sin R) ^ 2 := by
      rw [norm_vec3_sq]
      have ht := sin_sq_add_cos_sq t
      nlinarith
    nlinarith [norm_nonneg (vec3 (sin R * cos t) (sin R * sin t) 0)]
  have hd : inner ℝ
      (sphericalTangent isoscelesNorth (isoscelesBaseLeft R))
      (sphericalTangent isoscelesNorth (isoscelesBaseRight R t)) =
        (sin R) ^ 2 * cos t := by
    rw [sphericalTangent_isosceles_apex_left,
      sphericalTangent_isosceles_apex_right, inner_vec3]
    ring
  unfold sphericalInteriorAngle InnerProductGeometry.angle
  rw [hd, hnL, hnR]
  have hden : sin R * sin R ≠ 0 := (mul_pos hs hs).ne'
  rw [show (sin R) ^ 2 * cos t / (sin R * sin R) = cos t by
    field_simp [hden]]
  exact Real.arccos_cos (le_of_lt ht0) (le_of_lt htπ)

end Geodesy.Spherical
