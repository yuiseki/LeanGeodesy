import LeanGeodesy.Geodesic
import LeanGeodesy.Projection.Rhumb
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Bearing and destination on the sphere

The two problems a map library solves on a spherical Earth, with the formulas it evaluates.

* Given two positions, in which direction does the shortest way start (`bearing`)?
* Given a position, a direction and an angle to travel, where does one arrive
  (`destLat`, `destLon`)?

`course φ lam α δ` is the point reached by leaving `(φ, lam)` at bearing `α` (clockwise from north)
and turning through the angle `δ` along a great circle.

* `direction_dest`: the formulas for the destination give that point, from everywhere but a pole.
  `dest_at_pole`: at a pole both arguments of the two-argument arctangent are zero, so the formula
  says nothing about the longitude; `course_north_pole` gives the right one.
* `course_bearing`: **leaving at the computed bearing and going the central angle arrives**, for any
  two positions, and the way there is the great-circle arc (`course_bearing_eq_greatArc`).
* `bearing_course`: the bearing is the only one that does, for angles strictly between zero and half
  a turn.
* `course_half`, `angle_course_half`: half the way is the midpoint, equally far from both ends.
* `hasDerivAt_course_arrival`: on arrival one looks away from where the way back starts, so the
  final bearing is the bearing of the way back plus half a turn.
* `course_backward`: going a negative angle is going the other way.

`atan2 y x` is written `Complex.arg ⟨x, y⟩`.
-/

namespace Geodesy.Geodesic

open Real InnerProductGeometry

/-! ## North, east and headings -/

/-- The unit vector to the north at `(φ, lam)`. -/
noncomputable def north (φ lam : ℝ) : E3 := vec3 (-sin φ * cos lam) (-sin φ * sin lam) (cos φ)

/-- The unit vector to the east at longitude `lam`. -/
noncomputable def east (lam : ℝ) : E3 := vec3 (-sin lam) (cos lam) 0

/-- The unit vector at bearing `α`, clockwise from north. -/
noncomputable def heading (φ lam α : ℝ) : E3 := cos α • north φ lam + sin α • east lam

/-- The point reached from `(φ, lam)` at bearing `α` after the angle `δ`. -/
noncomputable def course (φ lam α δ : ℝ) : E3 :=
  cos δ • direction φ lam + sin δ • heading φ lam α

section Frame

variable (φ lam : ℝ)

theorem inner_direction_north : (inner ℝ (direction φ lam) (north φ lam) : ℝ) = 0 := by
  rw [direction, north, inner_vec3]; linear_combination (-(sin φ * cos φ)) * sin_sq_add_cos_sq lam

theorem inner_direction_east : (inner ℝ (direction φ lam) (east lam) : ℝ) = 0 := by
  rw [direction, east, inner_vec3]; ring

theorem inner_north_east : (inner ℝ (north φ lam) (east lam) : ℝ) = 0 := by
  rw [north, east, inner_vec3]; ring

theorem inner_north_north : (inner ℝ (north φ lam) (north φ lam) : ℝ) = 1 := by
  rw [north, inner_vec3]
  linear_combination sin φ ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq φ

theorem inner_east_east : (inner ℝ (east lam) (east lam) : ℝ) = 1 := by
  rw [east, inner_vec3]; linear_combination sin_sq_add_cos_sq lam

/-- The parts of a vector along the vertical, north and east add up to it. -/
theorem frame_sum (v : E3) :
    v = (inner ℝ v (direction φ lam) : ℝ) • direction φ lam +
      (inner ℝ v (north φ lam) : ℝ) • north φ lam + (inner ℝ v (east lam) : ℝ) • east lam := by
  have h1 := sin_sq_add_cos_sq φ
  have h2 := sin_sq_add_cos_sq lam
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, v = vec3 x y z := ⟨_, _, _, (vec3_eta v).symm⟩
  simp only [direction, north, east, inner_vec3, vec3_smul, vec3_add]
  refine vec3_congr ?_ ?_ ?_
  · linear_combination (-(x * cos lam ^ 2 + y * sin lam * cos lam)) * h1 - x * h2
  · linear_combination (-(x * sin lam * cos lam + y * sin lam ^ 2)) * h1 - y * h2
  · linear_combination (-z) * h1

variable (α : ℝ)

theorem inner_direction_heading : (inner ℝ (direction φ lam) (heading φ lam α) : ℝ) = 0 := by
  rw [heading, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_direction_north, inner_direction_east]; ring

theorem inner_heading_heading : (inner ℝ (heading φ lam α) (heading φ lam α) : ℝ) = 1 := by
  simp only [heading, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_north_north, inner_east_east, inner_north_east, real_inner_comm (north φ lam) (east lam)]
  linear_combination sin_sq_add_cos_sq α

/-- A heading has the bearing it is made from, as `Projection.HasBearing` reads it. -/
theorem heading_hasBearing {R : ℝ} (hR : 0 < R) {φ : ℝ} (hc : 0 < cos φ) :
    Projection.HasBearing R φ lam (heading φ lam α) α := by
  have hn : Projection.meridianTangent R φ lam = R • north φ lam := by
    rw [Projection.meridianTangent, north, vec3_smul]; refine vec3_congr ?_ ?_ ?_ <;> ring
  have he : Projection.parallelTangent R φ lam = (R * cos φ) • east lam := by
    rw [Projection.parallelTangent, east, vec3_smul]; refine vec3_congr ?_ ?_ ?_ <;> ring
  have := hR.ne'
  have := hc.ne'
  refine ⟨1, one_pos, ?_, ?_⟩
  · rw [Projection.eastComponent, he, heading, real_inner_smul_right, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_north_east, inner_east_east]
    field_simp; ring
  · rw [Projection.northComponent, hn, heading, real_inner_smul_right, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, inner_north_north,
      real_inner_comm (north φ lam) (east lam), inner_north_east]
    field_simp; ring

end Frame

/-! ## The course -/

section Course

variable (φ lam α : ℝ)

theorem course_zero : course φ lam α 0 = direction φ lam := by simp [course]

theorem inner_direction_course (δ : ℝ) :
    (inner ℝ (direction φ lam) (course φ lam α δ) : ℝ) = cos δ := by
  rw [course, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_self_of_norm_one (norm_direction φ lam), inner_direction_heading]; ring

theorem inner_course_course (s t : ℝ) :
    (inner ℝ (course φ lam α s) (course φ lam α t) : ℝ) = cos (s - t) := by
  simp only [course, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_of_norm_one (norm_direction φ lam), inner_direction_heading, inner_heading_heading,
    real_inner_comm (direction φ lam) (heading φ lam α)]
  rw [cos_sub]; ring

theorem norm_course (δ : ℝ) : ‖course φ lam α δ‖ = 1 := by
  have h := inner_course_course φ lam α δ δ
  rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (course φ lam α δ)]

/-- After the angle `δ`, up to half a turn, one is `δ` away. -/
theorem angle_course {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π) :
    angle (direction φ lam) (course φ lam α δ) = δ := by
  rw [angle_eq_arccos_inner (norm_direction _ _) (norm_course _ _ _ _), inner_direction_course,
    arccos_cos h0 h1]

/-- **Going a negative angle is going the other way.** -/
theorem course_backward (δ : ℝ) : course φ lam (α - π) (-δ) = course φ lam α δ := by
  simp only [course, heading, cos_neg, sin_neg, cos_sub_pi, sin_sub_pi]
  module

/-- The direction of travel after the angle `δ`. -/
theorem hasDerivAt_course (δ : ℝ) :
    HasDerivAt (course φ lam α) (-sin δ • direction φ lam + cos δ • heading φ lam α) δ :=
  ((hasDerivAt_cos δ).smul_const _).add ((hasDerivAt_sin δ).smul_const _)

theorem hasDerivAt_course_zero : HasDerivAt (course φ lam α) (heading φ lam α) 0 := by
  simpa using hasDerivAt_course φ lam α 0

end Course

/-! ## The destination -/

/-- The latitude of the destination. -/
noncomputable def destLat (φ α δ : ℝ) : ℝ := arcsin (sin φ * cos δ + cos φ * sin δ * cos α)

/-- The longitude of the destination. -/
noncomputable def destLon (φ lam α δ : ℝ) : ℝ :=
  lam + Complex.arg ⟨cos δ - sin φ * sin (destLat φ α δ), sin α * sin δ * cos φ⟩

/-- The height, the part away from the axis and the part to the east make a unit vector. -/
theorem course_parts (φ α δ : ℝ) :
    (sin φ * cos δ + cos φ * sin δ * cos α) ^ 2 + (cos φ * cos δ - sin φ * sin δ * cos α) ^ 2 +
      (sin δ * sin α) ^ 2 = 1 := by
  linear_combination (cos δ ^ 2 + sin δ ^ 2 * cos α ^ 2) * sin_sq_add_cos_sq φ +
    sin δ ^ 2 * sin_sq_add_cos_sq α + sin_sq_add_cos_sq δ

theorem sin_destLat (φ α δ : ℝ) :
    sin (destLat φ α δ) = sin φ * cos δ + cos φ * sin δ * cos α := by
  have h := course_parts φ α δ
  have h1 : (sin φ * cos δ + cos φ * sin δ * cos α) ^ 2 ≤ 1 := by
    linarith [sq_nonneg (cos φ * cos δ - sin φ * sin δ * cos α), sq_nonneg (sin δ * sin α)]
  exact sin_arcsin (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h1)).1
    (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h1)).2

/-- **The formulas for the destination are right**, from everywhere but a pole. -/
theorem direction_dest {φ : ℝ} (hc : 0 < cos φ) (lam α δ : ℝ) :
    direction (destLat φ α δ) (destLon φ lam α δ) = course φ lam α δ := by
  set X := cos φ * cos δ - sin φ * sin δ * cos α with hX
  set Y := sin δ * sin α with hY
  set z : ℂ := ⟨cos δ - sin φ * sin (destLat φ α δ), sin α * sin δ * cos φ⟩ with hz
  have hre : z.re = cos φ * X := by
    simp only [hz, sin_destLat, hX]; linear_combination (-cos δ) * sin_sq_add_cos_sq φ
  have him : z.im = cos φ * Y := by simp only [hz, hY]; ring
  have hC : 0 ≤ cos (destLat φ α δ) := cos_arcsin_nonneg _
  have hC2 : cos (destLat φ α δ) ^ 2 = X ^ 2 + Y ^ 2 := by
    have := sin_sq_add_cos_sq (destLat φ α δ)
    rw [sin_destLat] at this
    linarith [course_parts φ α δ]
  have hn : ‖z‖ = cos φ * cos (destLat φ α δ) := by
    rw [← abs_of_nonneg (norm_nonneg z), ← abs_of_nonneg (mul_nonneg hc.le hC),
      ← sq_eq_sq_iff_abs_eq_abs, Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, hC2]
    ring
  have hcos : cos (destLat φ α δ) * cos z.arg = X := by
    have := Complex.norm_mul_cos_arg z
    rw [hn, hre, mul_assoc] at this
    exact mul_left_cancel₀ hc.ne' this
  have hsin : cos (destLat φ α δ) * sin z.arg = Y := by
    have := Complex.norm_mul_sin_arg z
    rw [hn, him, mul_assoc] at this
    exact mul_left_cancel₀ hc.ne' this
  have hlon : destLon φ lam α δ = lam + z.arg := rfl
  simp only [direction, hlon, course, heading, north, east, vec3_smul, vec3_add, cos_add, sin_add]
  refine vec3_congr ?_ ?_ ?_
  · rw [hX] at hcos; rw [hY] at hsin
    linear_combination cos lam * hcos - sin lam * hsin
  · rw [hX] at hcos; rw [hY] at hsin
    linear_combination sin lam * hcos + cos lam * hsin
  · rw [sin_destLat]; ring

/-- **At a pole the formula for the longitude has nothing to go by**: both arguments of the
two-argument arctangent are zero, whatever the bearing. -/
theorem dest_at_pole {φ : ℝ} (hc : cos φ = 0) (α δ : ℝ) :
    cos δ - sin φ * sin (destLat φ α δ) = 0 ∧ sin α * sin δ * cos φ = 0 := by
  have h := sin_sq_add_cos_sq φ
  rw [sin_destLat, hc] at *
  exact ⟨by linear_combination (-cos δ) * h, by ring⟩

/-- From the north pole, bearing `α` on the meridian `lam` runs down the meridian `lam + π - α`. -/
theorem course_north_pole (lam α δ : ℝ) :
    course (π / 2) lam α δ = direction (π / 2 - δ) (lam + π - α) := by
  simp only [course, heading, direction, north, east, vec3_smul, vec3_add, cos_pi_div_two,
    sin_pi_div_two, cos_pi_div_two_sub, sin_pi_div_two_sub, cos_sub (lam + π), sin_sub (lam + π), cos_add_pi, sin_add_pi]
  refine vec3_congr ?_ ?_ ?_ <;> ring

/-! ## The bearing -/

/-- The bearing at `(φ₁, lam₁)` of the shortest way to `(φ₂, lam₂)`. -/
noncomputable def bearing (φ₁ lam₁ φ₂ lam₂ : ℝ) : ℝ :=
  Complex.arg ⟨cos φ₁ * sin φ₂ - sin φ₁ * cos φ₂ * cos (lam₂ - lam₁), sin (lam₂ - lam₁) * cos φ₂⟩

section Bearing

variable (φ₁ lam₁ φ₂ lam₂ : ℝ)

theorem inner_direction_north' : (inner ℝ (direction φ₂ lam₂) (north φ₁ lam₁) : ℝ) =
    cos φ₁ * sin φ₂ - sin φ₁ * cos φ₂ * cos (lam₂ - lam₁) := by
  rw [direction, north, inner_vec3, cos_sub]; ring

theorem inner_direction_east' : (inner ℝ (direction φ₂ lam₂) (east lam₁) : ℝ) =
    sin (lam₂ - lam₁) * cos φ₂ := by
  rw [direction, east, inner_vec3, sin_sub]; ring

theorem sin_centralAngle_nonneg : 0 ≤ sin (centralAngle φ₁ lam₁ φ₂ lam₂) :=
  sin_nonneg_of_nonneg_of_le_pi (centralAngle_nonneg _ _ _ _) (centralAngle_le_pi _ _ _ _)

/-- The length of the horizontal part of the target is the sine of the central angle. -/
theorem norm_bearing_arg :
    ‖(⟨cos φ₁ * sin φ₂ - sin φ₁ * cos φ₂ * cos (lam₂ - lam₁), sin (lam₂ - lam₁) * cos φ₂⟩ : ℂ)‖ =
      sin (centralAngle φ₁ lam₁ φ₂ lam₂) := by
  have hf := frame_sum φ₁ lam₁ (direction φ₂ lam₂)
  have h1 := inner_self_of_norm_one (norm_direction φ₂ lam₂)
  have hc : cos (centralAngle φ₁ lam₁ φ₂ lam₂) = inner ℝ (direction φ₂ lam₂) (direction φ₁ lam₁) := by
    rw [centralAngle, cos_angle, norm_direction, norm_direction, mul_one, div_one, real_inner_comm]
  have hs := sin_sq_add_cos_sq (centralAngle φ₁ lam₁ φ₂ lam₂)
  have hsum : (inner ℝ (direction φ₂ lam₂) (direction φ₁ lam₁) : ℝ) ^ 2 +
      (inner ℝ (direction φ₂ lam₂) (north φ₁ lam₁) : ℝ) ^ 2 +
      (inner ℝ (direction φ₂ lam₂) (east lam₁) : ℝ) ^ 2 = 1 := by
    conv_rhs => rw [← h1]
    conv_rhs => arg 3; rw [hf]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (sin_centralAngle_nonneg φ₁ lam₁ φ₂ lam₂),
    ← sq_eq_sq_iff_abs_eq_abs, Complex.sq_norm, Complex.normSq_apply, ← inner_direction_north',
    ← inner_direction_east']
  rw [hc] at hs
  linarith

/-- The computed bearing points at the target: scaled by the sine of the central angle, its heading is
the horizontal part of the target. -/
theorem sin_smul_heading_bearing :
    sin (centralAngle φ₁ lam₁ φ₂ lam₂) • heading φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂) =
      direction φ₂ lam₂ - cos (centralAngle φ₁ lam₁ φ₂ lam₂) • direction φ₁ lam₁ := by
  have hc : cos (centralAngle φ₁ lam₁ φ₂ lam₂) = inner ℝ (direction φ₂ lam₂) (direction φ₁ lam₁) := by
    rw [centralAngle, cos_angle, norm_direction, norm_direction, mul_one, div_one, real_inner_comm]
  have h1 := Complex.norm_mul_cos_arg
    ⟨cos φ₁ * sin φ₂ - sin φ₁ * cos φ₂ * cos (lam₂ - lam₁), sin (lam₂ - lam₁) * cos φ₂⟩
  have h2 := Complex.norm_mul_sin_arg
    ⟨cos φ₁ * sin φ₂ - sin φ₁ * cos φ₂ * cos (lam₂ - lam₁), sin (lam₂ - lam₁) * cos φ₂⟩
  rw [norm_bearing_arg] at h1 h2
  rw [heading, smul_add, smul_smul, smul_smul, bearing, h1, h2, ← inner_direction_north',
    ← inner_direction_east', hc]
  conv_rhs => arg 1; rw [frame_sum φ₁ lam₁ (direction φ₂ lam₂)]
  abel

/-- **Leaving at the computed bearing and going the central angle arrives**, for any two positions. -/
theorem course_bearing :
    course φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂) (centralAngle φ₁ lam₁ φ₂ lam₂) = direction φ₂ lam₂ := by
  rw [course, sin_smul_heading_bearing]; abel

variable {φ₁ lam₁ φ₂ lam₂}

/-- The way there is the great-circle arc, for two positions neither equal nor opposite. -/
theorem course_bearing_eq_greatArc (hs : 0 < sin (centralAngle φ₁ lam₁ φ₂ lam₂)) (t : ℝ) :
    course φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂) (t * centralAngle φ₁ lam₁ φ₂ lam₂) =
      greatArc (direction φ₁ lam₁) (direction φ₂ lam₂) t := by
  have h : heading φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂) =
      arcNormal (direction φ₁ lam₁) (direction φ₂ lam₂) := by
    have h0 := sin_smul_heading_bearing φ₁ lam₁ φ₂ lam₂
    have hc : cos (centralAngle φ₁ lam₁ φ₂ lam₂) =
        inner ℝ (direction φ₂ lam₂) (direction φ₁ lam₁) := by
      rw [centralAngle, cos_angle, norm_direction, norm_direction, mul_one, div_one, real_inner_comm]
    rw [arcNormal, ← hc]
    change _ = (sin (centralAngle φ₁ lam₁ φ₂ lam₂))⁻¹ • _
    rw [← h0, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [course, greatArc, h]; rfl

/-- **Half the way is the midpoint of the arc**, -/
theorem course_half (hs : 0 < sin (centralAngle φ₁ lam₁ φ₂ lam₂)) :
    course φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂) (centralAngle φ₁ lam₁ φ₂ lam₂ / 2) =
      greatArc (direction φ₁ lam₁) (direction φ₂ lam₂) (1 / 2) := by
  rw [← course_bearing_eq_greatArc hs]; congr 1; ring

variable (φ₁ lam₁ φ₂ lam₂) in
/-- equally far from both ends. This holds for opposite positions too. -/
theorem angle_course_half :
    angle (direction φ₁ lam₁) (course φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂)
      (centralAngle φ₁ lam₁ φ₂ lam₂ / 2)) = centralAngle φ₁ lam₁ φ₂ lam₂ / 2 ∧
    angle (course φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂) (centralAngle φ₁ lam₁ φ₂ lam₂ / 2))
      (direction φ₂ lam₂) = centralAngle φ₁ lam₁ φ₂ lam₂ / 2 := by
  have h0 := centralAngle_nonneg φ₁ lam₁ φ₂ lam₂
  have h1 := centralAngle_le_pi φ₁ lam₁ φ₂ lam₂
  refine ⟨angle_course _ _ _ (by linarith) (by linarith), ?_⟩
  conv_lhs => arg 2; rw [← course_bearing φ₁ lam₁ φ₂ lam₂]
  rw [angle_eq_arccos_inner (norm_course _ _ _ _) (norm_course _ _ _ _), inner_course_course,
    ← cos_neg, show -(centralAngle φ₁ lam₁ φ₂ lam₂ / 2 - centralAngle φ₁ lam₁ φ₂ lam₂) =
      centralAngle φ₁ lam₁ φ₂ lam₂ / 2 by ring]
  exact arccos_cos (by linarith) (by linarith)

/-- **No other bearing arrives**: the bearing of the place reached at bearing `α` is `α`. -/
theorem bearing_course {α δ : ℝ} (hα : α ∈ Set.Ioc (-π) π) (h0 : 0 < δ) (h1 : δ < π)
    (h : direction φ₂ lam₂ = course φ₁ lam₁ α δ) : bearing φ₁ lam₁ φ₂ lam₂ = α := by
  have hn : (inner ℝ (direction φ₂ lam₂) (north φ₁ lam₁) : ℝ) = sin δ * cos α := by
    rw [h, course, heading]
    simp only [inner_add_left, real_inner_smul_left, inner_direction_north, inner_north_north,
      real_inner_comm (north φ₁ lam₁) (east lam₁), inner_north_east]
    ring
  have he : (inner ℝ (direction φ₂ lam₂) (east lam₁) : ℝ) = sin δ * sin α := by
    rw [h, course, heading]
    simp only [inner_add_left, real_inner_smul_left, inner_direction_east, inner_north_east,
      inner_east_east]
    ring
  rw [bearing, ← inner_direction_north', ← inner_direction_east', hn, he]
  have : (⟨sin δ * cos α, sin δ * sin α⟩ : ℂ) =
      (sin δ : ℝ) * (Complex.cos α + Complex.sin α * Complex.I) := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [this, Complex.arg_mul_cos_add_sin_mul_I (sin_pos_of_pos_of_lt_pi h0 h1) hα]

/-- **On arrival one looks away from where the way back starts**: the final bearing is the bearing of
the way back plus half a turn. -/
theorem hasDerivAt_course_arrival (hs : 0 < sin (centralAngle φ₁ lam₁ φ₂ lam₂)) :
    HasDerivAt (course φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂))
      (heading φ₂ lam₂ (bearing φ₂ lam₂ φ₁ lam₁ + π)) (centralAngle φ₁ lam₁ φ₂ lam₂) := by
  convert hasDerivAt_course φ₁ lam₁ (bearing φ₁ lam₁ φ₂ lam₂) (centralAngle φ₁ lam₁ φ₂ lam₂) using 1
  have h1 := sin_smul_heading_bearing φ₁ lam₁ φ₂ lam₂
  have h2 := sin_smul_heading_bearing φ₂ lam₂ φ₁ lam₁
  rw [centralAngle_comm φ₂ lam₂ φ₁ lam₁] at h2
  have hn : heading φ₂ lam₂ (bearing φ₂ lam₂ φ₁ lam₁ + π) =
      -heading φ₂ lam₂ (bearing φ₂ lam₂ φ₁ lam₁) := by
    simp only [heading, cos_add_pi, sin_add_pi]; module
  have h3 := sin_sq_add_cos_sq (centralAngle φ₁ lam₁ φ₂ lam₂)
  set s := sin (centralAngle φ₁ lam₁ φ₂ lam₂)
  set c := cos (centralAngle φ₁ lam₁ φ₂ lam₂)
  apply smul_right_injective _ hs.ne'
  change s • _ = s • _
  rw [hn, smul_neg, h2, smul_add, smul_smul, smul_comm s c, h1,
    show s * -s = c ^ 2 - 1 by linarith]
  module

end Bearing

end Geodesy.Geodesic
