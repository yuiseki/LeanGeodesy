import LeanGeodesy.Geodesic
import LeanGeodesy.Spherical.TriangleAngle

/-!
# The nearest point of a great-circle arc

How far is a place from a road? On the sphere a piece of the road is a great-circle arc from `u` to
`w`. For unit vectors `u`, `w`, `p` with `u` and `w` neither equal nor opposite, `nearestOnArc u w p`
decides by two numbers, `towardU` and `towardW`, whether the foot of the perpendicular from `p` lies
between the ends. If both are nonnegative it is the foot, and otherwise the end closer to `p`.

* `nearestOnArc_mem`: the answer lies on the arc.
* `angle_nearestOnArc_le`: **no point of the arc is nearer.**
* `cross_test_u`, `cross_test_w`, `cross_foot`: programs reach the same two tests and the same foot
  with cross products.
* `equidistant_of_foot_zero`: when both numbers are zero, `p` is a pole of the great circle, and all
  points of the arc are a quarter turn away.

The statements before the last section hold in every real inner product space.
-/

namespace Geodesy.Geodesic

open Real InnerProductGeometry

section Arc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u w p : V}

/-- Where the foot of `p` lies seen from `w`: nonnegative on the side of `u`. -/
noncomputable def towardU (u w p : V) : ℝ := inner ℝ p u - inner ℝ u w * inner ℝ p w

/-- Where the foot of `p` lies seen from `u`: nonnegative on the side of `w`. -/
noncomputable def towardW (u w p : V) : ℝ := inner ℝ p w - inner ℝ u w * inner ℝ p u

/-- The part of `p` in the plane of `u` and `w`, times `1 - (inner u w) ^ 2`. -/
noncomputable def foot (u w p : V) : V := towardU u w p • u + towardW u w p • w

open Classical in
/-- The point of the arc from `u` to `w` nearest to `p`. -/
noncomputable def nearestOnArc (u w p : V) : V :=
  if foot u w p = 0 then w
  else if 0 ≤ towardU u w p ∧ 0 ≤ towardW u w p then ‖foot u w p‖⁻¹ • foot u w p
  else if inner ℝ p w < inner ℝ p u then u else w

section

variable (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
include hu hw

theorem cos_angle_unit : cos (angle u w) = inner ℝ u w := by
  rw [cos_angle, hu, hw, mul_one, div_one]

/-- A point of the arc as a combination of the ends. -/
theorem greatArc_eq_comb (hs : 0 < sin (angle u w)) (t : ℝ) :
    greatArc u w t = (sin (angle u w - t * angle u w) / sin (angle u w)) • u +
      (sin (t * angle u w) / sin (angle u w)) • w := by
  have hc := cos_angle_unit hu hw
  have h1 := hs.ne'
  rw [greatArc, arcNormal, real_inner_comm, ← hc, smul_smul, smul_sub, smul_smul, sin_sub]
  have : (sin (angle u w) * cos (t * angle u w) - cos (angle u w) * sin (t * angle u w)) /
      sin (angle u w) = cos (t * angle u w) -
        sin (t * angle u w) * (sin (angle u w))⁻¹ * cos (angle u w) := by field_simp
  rw [this, div_eq_mul_inv]
  module

/-- Both weights are nonnegative between the ends. -/
theorem greatArc_comb (hs : 0 < sin (angle u w)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ greatArc u w t = a • u + b • w := by
  have h0 := angle_nonneg u w
  have h1 := angle_le_pi u w
  refine ⟨_, _, div_nonneg (sin_nonneg_of_nonneg_of_le_pi ?_ ?_) hs.le,
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi ?_ ?_) hs.le, greatArc_eq_comb hu hw hs t⟩
  · nlinarith [ht.2]
  · nlinarith [ht.1]
  · nlinarith [ht.1]
  · nlinarith [ht.2]

/-- Conversely a unit vector with nonnegative weights lies on the arc. -/
theorem mem_arc_of_comb (hs : 0 < sin (angle u w)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ‖a • u + b • w‖ = 1) : ∃ t ∈ Set.Icc (0 : ℝ) 1, a • u + b • w = greatArc u w t := by
  have hc := cos_angle_unit hu hw
  have huu := inner_self_of_norm_one hu
  have hww := inner_self_of_norm_one hw
  have h0 := angle_nonneg u w
  have h1 := angle_le_pi u w
  have hsq := sin_sq_add_cos_sq (angle u w)
  have hpos : 0 < angle u w := by
    rcases h0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', sin_zero] at hs; exact absurd hs (lt_irrefl _)
  have hnorm : a ^ 2 + b ^ 2 + 2 * (a * b * cos (angle u w)) = 1 := by
    have := inner_self_of_norm_one h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hww,
      real_inner_comm u w, ← hc] at this
    linarith
  set c := cos (angle u w)
  set s := sin (angle u w)
  have hle : (a + b * c) ^ 2 + (b * s) ^ 2 = 1 := by linear_combination hnorm + b ^ 2 * hsq
  have hl : |a + b * c| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (b * s)])
  set ψ := arccos (a + b * c) with hψ
  have hcψ : cos ψ = a + b * c := cos_arccos (abs_le.mp hl).1 (abs_le.mp hl).2
  have hsψ : sin ψ = b * s := by
    rw [hψ, sin_arccos, show 1 - (a + b * c) ^ 2 = (b * s) ^ 2 by linarith,
      sqrt_sq (mul_nonneg hb hs.le)]
  have hψ0 : 0 ≤ ψ := arccos_nonneg _
  have hψπ : ψ ≤ π := arccos_le_pi _
  have hψθ : ψ ≤ angle u w := by
    by_contra hlt
    push Not at hlt
    have h2 : sin (ψ - angle u w) = -(a * s) := by
      rw [sin_sub, hcψ, hsψ]; ring
    have h3 : 0 < sin (ψ - angle u w) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith [mul_nonneg ha hs.le]
  refine ⟨ψ / angle u w, ⟨div_nonneg hψ0 h0, (div_le_one hpos).mpr hψθ⟩, ?_⟩
  rw [greatArc_eq_comb hu hw hs, div_mul_cancel₀ _ hpos.ne', sin_sub, hcψ, hsψ]
  change _ = ((s * (a + b * c) - c * (b * s)) / s) • u + (b * s / s) • w
  rw [mul_div_cancel_right₀ _ hs.ne', show (s * (a + b * c) - c * (b * s)) / s = a by
    field_simp; ring]

/-- The foot sees every combination of the ends as `p` does, up to a positive factor. -/
theorem inner_foot (a b : ℝ) : (inner ℝ (foot u w p) (a • u + b • w) : ℝ) =
    (1 - (inner ℝ u w : ℝ) ^ 2) * inner ℝ p (a • u + b • w) := by
  have huu := inner_self_of_norm_one hu
  have hww := inner_self_of_norm_one hw
  simp only [foot, towardU, towardW, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, huu, hww, real_inner_comm u w]
  ring

/-- When the foot is zero, `p` is a quarter turn from every point of the arc. -/
theorem equidistant_of_foot_zero (hs : 0 < sin (angle u w)) (h : foot u w p = 0) (t : ℝ) :
    (inner ℝ p (greatArc u w t) : ℝ) = 0 := by
  have h1 := inner_foot (p := p) hu hw (sin (angle u w - t * angle u w) / sin (angle u w))
    (sin (t * angle u w) / sin (angle u w))
  rw [h, inner_zero_left, ← greatArc_eq_comb hu hw hs, ← cos_angle_unit hu hw, ← sin_sq] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (pow_pos hs 2).ne'

/-- **The answer lies on the arc.** -/
theorem nearestOnArc_mem (hs : 0 < sin (angle u w)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, nearestOnArc u w p = greatArc u w t := by
  have hU : ∃ t ∈ Set.Icc (0 : ℝ) 1, u = greatArc u w t :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, greatArc_zero.symm⟩
  have hW : ∃ t ∈ Set.Icc (0 : ℝ) 1, w = greatArc u w t :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, (greatArc_one hu hw hs).symm⟩
  unfold nearestOnArc
  split_ifs with h0 h1 h2
  · exact hW
  · have hn := norm_pos_iff.mpr h0
    have he : ‖foot u w p‖⁻¹ • foot u w p =
        (‖foot u w p‖⁻¹ * towardU u w p) • u + (‖foot u w p‖⁻¹ * towardW u w p) • w := by
      conv_lhs => arg 2; rw [foot]
      rw [smul_add, smul_smul, smul_smul]
    rw [he]
    refine mem_arc_of_comb hu hw hs (mul_nonneg (inv_nonneg.mpr hn.le) h1.1)
      (mul_nonneg (inv_nonneg.mpr hn.le) h1.2) ?_
    rw [← he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · exact hU
  · exact hW

/-- Outside the ends, one of the ends is seen best. -/
theorem inner_comb_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ‖a • u + b • w‖ = 1)
    (hn : ¬(0 ≤ towardU u w p ∧ 0 ≤ towardW u w p)) :
    (inner ℝ p (a • u + b • w) : ℝ) ≤ max (inner ℝ p u) (inner ℝ p w) := by
  have huu := inner_self_of_norm_one hu
  have hww := inner_self_of_norm_one hw
  have hv := inner_self_of_norm_one h
  have hc1 : (inner ℝ u w : ℝ) ≤ 1 := by
    have := real_inner_le_norm u w; rwa [hu, hw, one_mul] at this
  have hvw : (inner ℝ (a • u + b • w) w : ℝ) ≤ 1 := by
    have := real_inner_le_norm (a • u + b • w) w; rwa [h, hw, one_mul] at this
  have hvu : (inner ℝ (a • u + b • w) u : ℝ) ≤ 1 := by
    have := real_inner_le_norm (a • u + b • w) u; rwa [h, hu, one_mul] at this
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hww,
    real_inner_comm u w] at hv hvw hvu ⊢
  simp only [towardU, towardW] at hn
  set c := (inner ℝ u w : ℝ)
  set x := (inner ℝ p u : ℝ)
  set z := (inner ℝ p w : ℝ)
  have hab : 1 ≤ a + b := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hc1)]
  -- both ends below the horizon
  by_cases hneg : x ≤ 0 ∧ z ≤ 0
  · rcases le_total x z with hxz | hxz
    · rw [max_eq_right hxz]; nlinarith [hneg.2]
    · rw [max_eq_left hxz]; nlinarith [hneg.1]
  rcases not_and_or.mp hn with h1 | h1 <;> push Not at h1
  · by_cases hz : 0 ≤ z
    · refine le_trans ?_ (le_max_right _ _); nlinarith [mul_nonneg ha (sub_pos.mpr h1).le]
    · push Not at hz
      have hx : 0 < x := by by_contra hx; exact hneg ⟨not_lt.mp hx, hz.le⟩
      refine le_trans ?_ (le_max_left _ _)
      have hzc : z ≤ c * x := by
        by_contra hlt
        push Not at hlt
        have hc0 : c < 0 := by by_contra h0; push Not at h0; nlinarith
        have hcm : -1 ≤ c := by
          have := neg_le_of_abs_le (abs_real_inner_le_norm u w); rwa [hu, hw, one_mul] at this
        nlinarith [mul_pos_of_neg_of_neg hc0 hz, mul_nonneg (sub_nonneg.mpr hc1) hx.le,
          mul_nonneg_of_nonpos_of_nonpos hc0.le (sub_nonpos.mpr hlt.le),
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (by linarith : 0 ≤ 1 + c)) hx.le]
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hzc)]
  · by_cases hx : 0 ≤ x
    · refine le_trans ?_ (le_max_left _ _); nlinarith [mul_nonneg hb (sub_pos.mpr h1).le]
    · push Not at hx
      have hz : 0 < z := by by_contra hz; exact hneg ⟨hx.le, not_lt.mp hz⟩
      refine le_trans ?_ (le_max_right _ _)
      have hxc : x ≤ c * z := by
        by_contra hlt
        push Not at hlt
        have hc0 : c < 0 := by by_contra h0; push Not at h0; nlinarith
        have hcm : -1 ≤ c := by
          have := neg_le_of_abs_le (abs_real_inner_le_norm u w); rwa [hu, hw, one_mul] at this
        nlinarith [mul_pos_of_neg_of_neg hc0 hx, mul_nonneg (sub_nonneg.mpr hc1) hz.le,
          mul_nonneg_of_nonpos_of_nonpos hc0.le (sub_nonpos.mpr hlt.le),
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (by linarith : 0 ≤ 1 + c)) hz.le]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hxc)]

/-- Seen from `p`, no point of the arc is closer to the line of sight. -/
theorem inner_le_nearestOnArc (hs : 0 < sin (angle u w)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (inner ℝ p (greatArc u w t) : ℝ) ≤ inner ℝ p (nearestOnArc u w p) := by
  obtain ⟨a, b, ha, hb, he⟩ := greatArc_comb hu hw hs ht
  have hnorm := norm_greatArc hu hw hs t
  have hcs := sin_sq_add_cos_sq (angle u w)
  rw [cos_angle_unit hu hw] at hcs
  have hk : 0 < 1 - (inner ℝ u w : ℝ) ^ 2 := by nlinarith [pow_pos hs 2]
  unfold nearestOnArc
  split_ifs with h0 h1 h2
  · rw [equidistant_of_foot_zero hu hw hs h0]
    have := equidistant_of_foot_zero hu hw hs h0 1
    rw [greatArc_one hu hw hs] at this
    exact this.ge
  · have hn := norm_pos_iff.mpr h0
    have h3 := inner_foot (p := p) hu hw (towardU u w p) (towardW u w p)
    change inner ℝ (foot u w p) (foot u w p) = _ * inner ℝ p (foot u w p) at h3
    have h4 := inner_foot (p := p) hu hw a b
    rw [← he] at h4
    have h5 := real_inner_le_norm (foot u w p) (greatArc u w t)
    rw [hnorm, mul_one, h4] at h5
    rw [real_inner_self_eq_norm_sq] at h3
    rw [real_inner_smul_right]
    refine le_of_mul_le_mul_left (h5.trans (le_of_eq ?_)) hk
    rw [mul_left_comm, ← h3]; field_simp
  · rw [he] at hnorm ⊢
    exact (inner_comb_le_max hu hw ha hb hnorm h1).trans (max_le le_rfl h2.le)
  · rw [he] at hnorm ⊢
    exact (inner_comb_le_max hu hw ha hb hnorm h1).trans (max_le (not_lt.mp h2) le_rfl)

/-- **No point of the arc is nearer.** -/
theorem angle_nearestOnArc_le (hs : 0 < sin (angle u w)) (hp : ‖p‖ = 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : angle p (nearestOnArc u w p) ≤ angle p (greatArc u w t) := by
  obtain ⟨s, _, hs'⟩ := nearestOnArc_mem (p := p) hu hw hs
  have hn : ‖nearestOnArc u w p‖ = 1 := by rw [hs']; exact norm_greatArc hu hw hs s
  rw [angle_eq_arccos_inner hp hn, angle_eq_arccos_inner hp (norm_greatArc hu hw hs t)]
  exact arccos_le_arccos_of_le (inner_le_nearestOnArc hu hw hs ht)

end

end Arc

/-! ## With cross products -/

section Cross

open Spherical

theorem sphericalCross_vec3 (a b c x y z : ℝ) : sphericalCross (vec3 a b c) (vec3 x y z) =
    vec3 (b * z - c * y) (c * x - a * z) (a * y - b * x) := by
  ext i; fin_cases i <;> simp [sphericalCross, vec3, crossProduct]

variable {u w p : E3}

/-- `|n|² p - (p · n) n` for the normal `n = u × w`, which programs compute as `(n × p) × n`, is the
foot. -/
theorem cross_foot (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    sphericalCross (sphericalCross (sphericalCross u w) p) (sphericalCross u w) = foot u w p := by
  have huu := inner_self_of_norm_one hu
  have hww := inner_self_of_norm_one hw
  obtain ⟨a, b, c, rfl⟩ : ∃ x y z, u = vec3 x y z := ⟨_, _, _, (vec3_eta u).symm⟩
  obtain ⟨d, e, f, rfl⟩ : ∃ x y z, w = vec3 x y z := ⟨_, _, _, (vec3_eta w).symm⟩
  obtain ⟨x, y, z, rfl⟩ : ∃ x' y z, p = vec3 x' y z := ⟨_, _, _, (vec3_eta p).symm⟩
  rw [inner_vec3] at huu hww
  simp only [sphericalCross_vec3, foot, towardU, towardW, inner_vec3, vec3_smul, vec3_add]
  refine vec3_congr ?_ ?_ ?_
  · linear_combination (a * (a * x + b * y + c * z)) * hww + (d * (d * x + e * y + f * z)) * huu
  · linear_combination (b * (a * x + b * y + c * z)) * hww + (e * (d * x + e * y + f * z)) * huu
  · linear_combination (c * (a * x + b * y + c * z)) * hww + (f * (d * x + e * y + f * z)) * huu

/-- The test at `u`: the turn from `u` to the foot runs the way of the arc. -/
theorem cross_test_u (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (inner ℝ (sphericalCross u (foot u w p)) (sphericalCross u w) : ℝ) =
      (1 - (inner ℝ u w : ℝ) ^ 2) * towardW u w p := by
  have huu := inner_self_of_norm_one hu
  have hww := inner_self_of_norm_one hw
  rw [foot]
  generalize towardU u w p = r
  generalize towardW u w p = s
  obtain ⟨a, b, c, rfl⟩ : ∃ x y z, u = vec3 x y z := ⟨_, _, _, (vec3_eta u).symm⟩
  obtain ⟨d, e, f, rfl⟩ : ∃ x y z, w = vec3 x y z := ⟨_, _, _, (vec3_eta w).symm⟩
  rw [inner_vec3] at huu hww
  simp only [sphericalCross_vec3, inner_vec3, vec3_smul, vec3_add]
  linear_combination s * (d * d + e * e + f * f) * huu + s * hww

/-- The test at `w`: the turn from the foot to `w` runs the way of the arc. -/
theorem cross_test_w (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    (inner ℝ (sphericalCross (foot u w p) w) (sphericalCross u w) : ℝ) =
      (1 - (inner ℝ u w : ℝ) ^ 2) * towardU u w p := by
  have huu := inner_self_of_norm_one hu
  have hww := inner_self_of_norm_one hw
  rw [foot]
  generalize towardU u w p = r
  generalize towardW u w p = s
  obtain ⟨a, b, c, rfl⟩ : ∃ x y z, u = vec3 x y z := ⟨_, _, _, (vec3_eta u).symm⟩
  obtain ⟨d, e, f, rfl⟩ : ∃ x y z, w = vec3 x y z := ⟨_, _, _, (vec3_eta w).symm⟩
  rw [inner_vec3] at huu hww
  simp only [sphericalCross_vec3, inner_vec3, vec3_smul, vec3_add]
  linear_combination r * (d * d + e * e + f * f) * huu + r * hww

end Cross

end Geodesy.Geodesic
