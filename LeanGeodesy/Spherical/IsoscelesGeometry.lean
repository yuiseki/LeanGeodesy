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

private theorem inner_sphericalTangent_formula (a b c : UnitSphere) :
    inner ℝ (sphericalTangent a b) (sphericalTangent a c) =
      inner ℝ b.1 c.1 - inner ℝ a.1 b.1 * inner ℝ a.1 c.1 := by
  simp [sphericalTangent, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm b.1 a.1, a.2]
  ring

private theorem norm_sphericalTangent_sq (a b : UnitSphere) :
    ‖sphericalTangent a b‖ ^ 2 =
      1 - (inner ℝ a.1 b.1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sphericalTangent_formula]
  have hb : inner ℝ b.1 b.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, b.2]
    norm_num
  rw [hb]
  ring

theorem isoscelesStandard_leftBaseAngle {R t : ℝ}
    (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    sphericalInteriorAngle (isoscelesBaseLeft R)
      (isoscelesBaseRight R t) isoscelesNorth =
      Real.pi / 2 - Real.arctan
        (Real.cos R * (1 - Real.cos t) / Real.sin t) := by
  let s := Real.sin R
  let h := Real.cos R
  let X := h * (1 - Real.cos t)
  let Y := Real.sin t
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hR0 (by linarith [Real.pi_pos])
  have hh : 0 < h := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRhalf⟩
  have hX : 0 < X := by
    dsimp [X, h]
    have hc : Real.cos t < 1 := by
      simpa using (Real.cos_lt_cos_of_nonneg_of_le_pi
        (x := 0) (y := t) (by positivity) htπ.le (by linarith))
    exact mul_pos hh (sub_pos.mpr hc)
  have hY : 0 < Y := by dsimp [Y]; exact sin_pos_of_pos_of_lt_pi ht0 htπ
  have hsquare : s ^ 2 + h ^ 2 = 1 := by dsimp [s, h]; exact sin_sq_add_cos_sq R
  have hinner : inner ℝ
      (sphericalTangent (isoscelesBaseLeft R) (isoscelesBaseRight R t))
      (sphericalTangent (isoscelesBaseLeft R) isoscelesNorth) = s ^ 2 * X := by
    rw [inner_sphericalTangent_formula]
    have hnr : inner ℝ (isoscelesBaseRight R t).1 isoscelesNorth.1 = cos R := by
      rw [real_inner_comm]
      exact inner_isoscelesNorth_baseRight R t
    have hln : inner ℝ (isoscelesBaseLeft R).1 isoscelesNorth.1 = cos R := by
      rw [real_inner_comm]
      exact inner_isoscelesNorth_baseLeft R
    rw [hnr, inner_isoscelesBaseLeft_baseRight,
      hln]
    dsimp [X, s, h]
    nlinarith [sin_sq_add_cos_sq R]
  have hnormU_sq : ‖sphericalTangent (isoscelesBaseLeft R) isoscelesNorth‖ ^ 2 = s ^ 2 := by
    rw [sphericalTangent_isosceles_left_to_apex, norm_vec3_sq]
    simp [s]
    nlinarith [sin_sq_add_cos_sq R]
  have hnormU : ‖sphericalTangent (isoscelesBaseLeft R) isoscelesNorth‖ = s := by
    have hn := norm_nonneg (sphericalTangent (isoscelesBaseLeft R) isoscelesNorth)
    dsimp [s]
    nlinarith [hnormU_sq]
  have hnormV_sq : ‖sphericalTangent (isoscelesBaseLeft R)
      (isoscelesBaseRight R t)‖ ^ 2 = s ^ 2 * (X ^ 2 + Y ^ 2) := by
    rw [sphericalTangent_isosceles_left_to_right, norm_vec3_sq]
    simp [X, Y, s]
    ring_nf
    nlinarith [sin_sq_add_cos_sq R, sin_sq_add_cos_sq t,
      sq_nonneg (sin R * cos R * (1 - cos t))]
  have hroot : 0 < Real.sqrt (X ^ 2 + Y ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_nonneg X, sq_nonneg Y]
  have hnormV : ‖sphericalTangent (isoscelesBaseLeft R)
      (isoscelesBaseRight R t)‖ = s * Real.sqrt (X ^ 2 + Y ^ 2) := by
    have hn := norm_nonneg (sphericalTangent (isoscelesBaseLeft R)
      (isoscelesBaseRight R t))
    have hr := Real.sqrt_nonneg (X ^ 2 + Y ^ 2)
    have hright : 0 ≤ s * Real.sqrt (X ^ 2 + Y ^ 2) := by positivity
    have heq : ‖sphericalTangent (isoscelesBaseLeft R)
        (isoscelesBaseRight R t)‖ ^ 2 =
        (s * Real.sqrt (X ^ 2 + Y ^ 2)) ^ 2 := by
      calc
        _ = s ^ 2 * (X ^ 2 + Y ^ 2) := hnormV_sq
        _ = s ^ 2 * Real.sqrt (X ^ 2 + Y ^ 2) ^ 2 := by
          rw [sq_sqrt (show 0 ≤ X ^ 2 + Y ^ 2 by positivity)]
        _ = (s * Real.sqrt (X ^ 2 + Y ^ 2)) ^ 2 := by ring
    nlinarith
  have hratio :
      inner ℝ (sphericalTangent (isoscelesBaseLeft R) (isoscelesBaseRight R t))
        (sphericalTangent (isoscelesBaseLeft R) isoscelesNorth) /
      (‖sphericalTangent (isoscelesBaseLeft R) (isoscelesBaseRight R t)‖ *
        ‖sphericalTangent (isoscelesBaseLeft R) isoscelesNorth‖) =
      X / Real.sqrt (X ^ 2 + Y ^ 2) := by
    rw [hinner, hnormV, hnormU]
    field_simp
  have hz : 0 < X / Y := div_pos hX hY
  have hroot_div : Real.sqrt (1 + (X / Y) ^ 2) =
      Real.sqrt (X ^ 2 + Y ^ 2) / Y := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    rw [sq_sqrt (show 0 ≤ X ^ 2 + Y ^ 2 by positivity)]
    ring
  have hsin : Real.sin (Real.arctan (X / Y)) =
      X / Real.sqrt (X ^ 2 + Y ^ 2) := by
    rw [Real.sin_arctan, hroot_div]
    field_simp
  have hcos : X / Real.sqrt (X ^ 2 + Y ^ 2) =
      Real.cos (Real.pi / 2 - Real.arctan (X / Y)) := by
    rw [Real.cos_pi_div_two_sub]
    exact hsin.symm
  unfold sphericalInteriorAngle InnerProductGeometry.angle
  rw [hratio, hcos]
  exact Real.arccos_cos
    (by linarith [Real.arctan_lt_pi_div_two (X / Y)])
    (by linarith [Real.arctan_pos.mpr hz, Real.pi_pos])

private theorem isosceles_right_base_angle_eq_left {R t : ℝ} :
    sphericalInteriorAngle (isoscelesBaseRight R t) isoscelesNorth
      (isoscelesBaseLeft R) =
    sphericalInteriorAngle (isoscelesBaseLeft R)
      (isoscelesBaseRight R t) isoscelesNorth := by
  let a := isoscelesBaseLeft R
  let b := isoscelesBaseRight R t
  let c := isoscelesNorth
  let h := Real.cos R
  let k := h ^ 2 + Real.sin R ^ 2 * Real.cos t
  have hac : inner ℝ a.1 c.1 = h := by
    dsimp [a, c, h]
    rw [real_inner_comm]
    exact inner_isoscelesNorth_baseLeft R
  have hbc : inner ℝ b.1 c.1 = h := by
    dsimp [b, c, h]
    rw [real_inner_comm]
    exact inner_isoscelesNorth_baseRight R t
  have hca : inner ℝ c.1 a.1 = h := by
    rw [real_inner_comm]
    exact hac
  have hab : inner ℝ a.1 b.1 = k := by
    dsimp [a, b, k]
    exact inner_isoscelesBaseLeft_baseRight R t
  have hba : inner ℝ b.1 a.1 = k := by rw [real_inner_comm, hab]
  have hdotL : inner ℝ (sphericalTangent a b) (sphericalTangent a c) = h - k * h := by
    rw [inner_sphericalTangent_formula, hbc, hab, hac]
  have hdotR : inner ℝ (sphericalTangent b c) (sphericalTangent b a) = h - k * h := by
    rw [inner_sphericalTangent_formula, hca, hbc, hba]
    ring
  have hnac : ‖sphericalTangent a c‖ = ‖sphericalTangent b c‖ := by
    have h1 := norm_sphericalTangent_sq a c
    have h2 := norm_sphericalTangent_sq b c
    rw [hac] at h1
    rw [hbc] at h2
    nlinarith [norm_nonneg (sphericalTangent a c), norm_nonneg (sphericalTangent b c)]
  have hnl : ‖sphericalTangent a b‖ = ‖sphericalTangent b a‖ := by
    have h1 := norm_sphericalTangent_sq a b
    have h2 := norm_sphericalTangent_sq b a
    rw [hab] at h1
    rw [hba] at h2
    nlinarith [norm_nonneg (sphericalTangent a b), norm_nonneg (sphericalTangent b a)]
  unfold sphericalInteriorAngle InnerProductGeometry.angle
  change Real.arccos
      (inner ℝ (sphericalTangent b c) (sphericalTangent b a) /
        (‖sphericalTangent b c‖ * ‖sphericalTangent b a‖)) = _
  rw [hdotR, hdotL, hnac, hnl]
  congr 1
  ring_nf

theorem isoscelesStandard_rightBaseAngle {R t : ℝ}
    (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    sphericalInteriorAngle (isoscelesBaseRight R t) isoscelesNorth
      (isoscelesBaseLeft R) =
      Real.pi / 2 - Real.arctan
        (Real.cos R * (1 - Real.cos t) / Real.sin t) := by
  rw [isosceles_right_base_angle_eq_left]
  exact isoscelesStandard_leftBaseAngle hR0 hRhalf ht0 htπ

/-- Girard's theorem gives the area directly from the standard isosceles
configuration's geometric angles. -/
theorem surfaceAreaMeasure_isoscelesStandard_baseAngle
    {R t : ℝ} (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    (surfaceAreaMeasure (vertexSphericalTriangle isoscelesNorth
      (isoscelesBaseLeft R) (isoscelesBaseRight R t)
      (isoscelesStandard_isPositive hR0 hRhalf ht0 htπ))).toReal =
      t - 2 * Real.arctan
        (Real.cos R * (1 - Real.cos t) / Real.sin t) := by
  let hp := isoscelesStandard_isPositive hR0 hRhalf ht0 htπ
  have hA := surfaceAreaMeasure_vertexSphericalTriangle_girard
    isoscelesNorth (isoscelesBaseLeft R) (isoscelesBaseRight R t) hp
  have hA' : (surfaceAreaMeasure (vertexSphericalTriangle isoscelesNorth
      (isoscelesBaseLeft R) (isoscelesBaseRight R t) hp)).toReal =
      t + (Real.pi / 2 - Real.arctan
        (Real.cos R * (1 - Real.cos t) / Real.sin t)) +
      (Real.pi / 2 - Real.arctan
        (Real.cos R * (1 - Real.cos t) / Real.sin t)) - Real.pi := by
    simpa [vertexInteriorAngleA, vertexInteriorAngleB, vertexInteriorAngleC,
      isoscelesStandard_apexAngle hR0 hRhalf ht0 htπ,
      isoscelesStandard_leftBaseAngle hR0 hRhalf ht0 htπ,
      isoscelesStandard_rightBaseAngle hR0 hRhalf ht0 htπ] using hA
  linarith [hA']

private theorem isosceles_half_angle_identity {t : ℝ}
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    (1 - Real.cos t) / Real.sin t = Real.tan (t / 2) := by
  have hu0 : 0 < t / 2 := by linarith
  have huπ : t / 2 < Real.pi / 2 := by linarith
  have hsin : 0 < Real.sin (t / 2) := sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hcos : 0 < Real.cos (t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], huπ⟩
  rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul, Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [ne_of_gt hcos]
  nlinarith [sin_sq_add_cos_sq (t / 2)]

theorem surfaceAreaMeasure_isoscelesStandard_halfAngle
    {R t : ℝ} (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    (surfaceAreaMeasure (vertexSphericalTriangle isoscelesNorth
      (isoscelesBaseLeft R) (isoscelesBaseRight R t)
      (isoscelesStandard_isPositive hR0 hRhalf ht0 htπ))).toReal =
      t - 2 * Real.arctan (Real.cos R * Real.tan (t / 2)) := by
  rw [surfaceAreaMeasure_isoscelesStandard_baseAngle hR0 hRhalf ht0 htπ,
    show Real.cos R * (1 - Real.cos t) / Real.sin t =
      Real.cos R * ((1 - Real.cos t) / Real.sin t) by ring,
    isosceles_half_angle_identity ht0 htπ]

private theorem isosceles_arctan_transform {R t : ℝ}
    (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    Real.arctan (Real.tan (t / 2)) -
      Real.arctan (Real.cos R * Real.tan (t / 2)) =
    Real.arctan (((1 - Real.cos R) / (1 + Real.cos R)) * Real.sin t /
      (1 + ((1 - Real.cos R) / (1 + Real.cos R)) * Real.cos t)) := by
  let h := Real.cos R
  let z := Real.tan (t / 2)
  let q := (1 - h) / (1 + h)
  have hh0 : 0 < h := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hRhalf⟩
  have hh1 : h < 1 := by
    dsimp [h]
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
      (x := 0) (y := R) (by positivity) (by linarith [Real.pi_pos]) hR0
  have hu0 : 0 < t / 2 := by linarith
  have huπ : t / 2 < Real.pi / 2 := by linarith
  have hz : 0 < z := Real.tan_pos_of_pos_of_lt_pi_div_two hu0 huπ
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (by linarith)]; linarith
  have hzprod : z * (-(h * z)) < 1 := by nlinarith [sq_nonneg z]
  have hadd := Real.arctan_add (x := z) (y := -(h * z)) hzprod
  have hleft : Real.arctan z - Real.arctan (h * z) =
      Real.arctan ((z - h * z) / (1 + h * z ^ 2)) := by
    rw [Real.arctan_neg] at hadd
    convert hadd using 1
    ring_nf
  have htan : Real.arctan z = t / 2 := by
    dsimp [z]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrat : (z - h * z) / (1 + h * z ^ 2) =
      q * Real.sin t / (1 + q * Real.cos t) := by
    dsimp [z, q]
    have hc : Real.cos (t / 2) ≠ 0 := ne_of_gt (cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], huπ⟩)
    have hden : 1 + ((1 - h) / (1 + h)) * Real.cos t ≠ 0 := by
      have hqlo : 0 < (1 - h) / (1 + h) := by positivity
      have hqhi : (1 - h) / (1 + h) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have hp : 0 < 1 + ((1 - h) / (1 + h)) * Real.cos t := by
        nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
      exact hp.ne'
    rw [Real.tan_eq_sin_div_cos]
    rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul, Real.cos_two_mul]
    have hD : 0 < 2 * (Real.cos (t / 2) ^ 2 * (1 - h) + h) := by
      have hcpos : 0 < Real.cos (t / 2) ^ 2 := sq_pos_of_pos
        (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], huπ⟩)
      positivity
    have hD' : 2 * Real.cos (t / 2) ^ 2 -
        2 * Real.cos (t / 2) ^ 2 * h + 2 * h ≠ 0 := by
      nlinarith [hD]
    have hD'' : Real.cos (t / 2) ^ 2 * 2 -
        Real.cos (t / 2) ^ 2 * h * 2 + h * 2 ≠ 0 := by
      convert hD' using 1
      ring
    have hdenTrig : 0 < 1 + h + (1 - h) *
        (2 * Real.cos (t / 2) ^ 2 - 1) := by
      nlinarith [hD]
    field_simp [hc, hden, hD'', hdenTrig.ne']
    have hsq : Real.sin (t / 2) ^ 2 = 1 - Real.cos (t / 2) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq (t / 2)]
    rw [hsq]
    ring
  have hleft' := hleft
  rw [htan] at hleft'
  dsimp [h, q] at hleft' ⊢
  rw [hrat] at hleft'
  rw [htan]
  simpa [z] using hleft'

/-- The standard isosceles spherical triangle has the area prescribed by the
analytic area function. -/
theorem surfaceAreaMeasure_isoscelesStandard
    {R t : ℝ} (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    (surfaceAreaMeasure (vertexSphericalTriangle isoscelesNorth
      (isoscelesBaseLeft R) (isoscelesBaseRight R t)
      (isoscelesStandard_isPositive hR0 hRhalf ht0 htπ))).toReal =
      isoscelesAreaFunction ((1 - Real.cos R) / (1 + Real.cos R)) t := by
  rw [surfaceAreaMeasure_isoscelesStandard_halfAngle hR0 hRhalf ht0 htπ]
  unfold isoscelesAreaFunction
  have htrans := isosceles_arctan_transform hR0 hRhalf ht0 htπ
  have htan : Real.arctan (Real.tan (t / 2)) = t / 2 :=
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  calc
    t - 2 * Real.arctan (Real.cos R * Real.tan (t / 2)) =
        2 * (Real.arctan (Real.tan (t / 2)) -
          Real.arctan (Real.cos R * Real.tan (t / 2))) := by rw [htan]; ring
    _ = 2 * Real.arctan (((1 - Real.cos R) / (1 + Real.cos R)) * Real.sin t /
          (1 + ((1 - Real.cos R) / (1 + Real.cos R)) * Real.cos t)) := by
        rw [htrans]

/-- ENNReal version of `surfaceAreaMeasure_isoscelesStandard`. -/
theorem surfaceAreaMeasure_isoscelesStandard_ennreal
    {R t : ℝ} (hR0 : 0 < R) (hRhalf : R < Real.pi / 2)
    (ht0 : 0 < t) (htπ : t < Real.pi) :
    surfaceAreaMeasure (vertexSphericalTriangle isoscelesNorth
      (isoscelesBaseLeft R) (isoscelesBaseRight R t)
      (isoscelesStandard_isPositive hR0 hRhalf ht0 htπ)) =
      ENNReal.ofReal
        (isoscelesAreaFunction ((1 - Real.cos R) / (1 + Real.cos R)) t) := by
  rw [← ENNReal.ofReal_toReal
    (surfaceAreaMeasure_apply_lt_top (vertexSphericalTriangle isoscelesNorth
      (isoscelesBaseLeft R) (isoscelesBaseRight R t)
      (isoscelesStandard_isPositive hR0 hRhalf ht0 htπ))).ne,
    surfaceAreaMeasure_isoscelesStandard hR0 hRhalf ht0 htπ]

end Geodesy.Spherical
