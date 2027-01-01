import LeanGeodesy.Spherical.ConvexPolygon

/-!
# Directions with whole coordinates

Programs that want exact arithmetic on the sphere multiply a unit vector by a large number `S` and round its
coordinates to integers. The result is another direction.

* `norm_rounded_sub_le`: the vector moves by at most `√3 / 2`.
* `sin_angle_rounded_le`: **the direction turns by an angle whose sine is at most `√3 / (2 S)`**, and
  `angle_rounded_le` bounds the angle itself.
* `tri_rounded_pos`: **a point stays on the same side of the great circle through two points**, all three rounded, if
  the determinant of the three unit vectors is more than `3 / S`.

With `S = 10⁹` and the radius of the Earth the first is less than 6 mm.
-/

namespace Geodesy.Spherical

open Real InnerProductGeometry

/-- The nearest vector with whole coordinates to `S` times `v`. -/
noncomputable def rounded (S : ℝ) (v : E3) : E3 :=
  vec3 (round (S * v 0)) (round (S * v 1)) (round (S * v 2))

theorem norm_rounded_sub_le (S : ℝ) (v : E3) : ‖rounded S v - S • v‖ ≤ √3 / 2 := by
  have h : ∀ x : ℝ, ((round x : ℝ) - x) ^ 2 ≤ 1 / 4 := fun x => by
    have h1 := abs_sub_round x
    rw [abs_sub_comm] at h1
    rw [← sq_abs]
    nlinarith [abs_nonneg ((round x : ℝ) - x)]
  rw [EuclideanSpace.norm_eq, sqrt_le_left (by positivity), div_pow, sq_sqrt (by norm_num), Fin.sum_univ_three]
  simp only [rounded, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec3_0, vec3_1, vec3_2, norm_eq_abs, sq_abs]
  linarith [h (S * v 0), h (S * v 1), h (S * v 2)]

/-- A vector near `S v` has nearly the direction of `v`. -/
theorem mul_sin_angle_le {v : E3} (hv : ‖v‖ = 1) (w : E3) (S : ℝ) : S * sin (angle v w) ≤ ‖w - S • v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := cos_angle_mul_norm_mul_norm v w
  rw [hv, one_mul] at h1
  have h2 := sin_sq_add_cos_sq (angle v w)
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, hv, mul_one, norm_eq_abs, sq_abs, ← h1]
  have h3 : sin (angle v w) ^ 2 = 1 - cos (angle v w) ^ 2 := by linarith
  rw [mul_pow, h3]
  nlinarith [sq_nonneg (‖w‖ - S * cos (angle v w))]

/-- **The direction turns by an angle whose sine is at most `√3 / (2 S)`.** -/
theorem sin_angle_rounded_le {v : E3} (hv : ‖v‖ = 1) {S : ℝ} (hS : 0 < S) :
    sin (angle v (rounded S v)) ≤ √3 / (2 * S) := by
  rw [le_div_iff₀ (by positivity)]
  have := (mul_sin_angle_le hv (rounded S v) S).trans (norm_rounded_sub_le S v)
  linarith

/-- The angle itself. -/
theorem angle_rounded_le {v : E3} (hv : ‖v‖ = 1) {S : ℝ} (hS : 1 ≤ S) :
    angle v (rounded S v) ≤ π / 2 * (√3 / (2 * S)) := by
  have h3 : √3 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h0 := norm_rounded_sub_le S v
  have hpos : 0 ≤ inner ℝ v (rounded S v) := by
    have e : inner ℝ v (rounded S v) = S + inner ℝ v (rounded S v - S • v) := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
    have h1 := abs_le.mp (abs_real_inner_le_norm v (rounded S v - S • v))
    rw [hv, one_mul] at h1
    rw [e]; linarith [h1.1]
  have h2 : angle v (rounded S v) ≤ π / 2 := by
    by_contra hc
    exact absurd ((inner_neg_iff_pi_div_two_lt_angle).mpr (not_le.mp hc)) (not_lt.mpr hpos)
  have h4 := mul_le_sin (angle_nonneg v (rounded S v)) h2
  have h5 := h4.trans (sin_angle_rounded_le hv (by linarith))
  calc angle v (rounded S v) = π / 2 * (2 / π * angle v (rounded S v)) := by field_simp
    _ ≤ _ := by gcongr

theorem abs_tri_le (a b c : E3) : |tri a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : ∀ x : E3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  rw [mul_pow, e, e, e]
  simp only [sphericalCross, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

/-- **A point that is not too near the great circle stays on its side.** -/
theorem tri_rounded_pos {a b p : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) {S : ℝ} (hS : 10 ≤ S)
    (h : 3 / S < tri a b p) : 0 < tri (rounded S a) (rounded S b) (rounded S p) := by
  have hS0 : 0 < S := by linarith
  have h3 : √3 / 2 ≤ 867 / 1000 := by
    rw [div_le_iff₀ (by norm_num), sqrt_le_left (by norm_num)]; norm_num
  have hd : ∀ v : E3, ‖rounded S v - S • v‖ ≤ 867 / 1000 := fun v => (norm_rounded_sub_le S v).trans h3
  have hn : ∀ v : E3, ‖v‖ = 1 → ‖S • v‖ = S := fun v hv => by
    rw [norm_smul, hv, mul_one, norm_eq_abs, abs_of_pos hS0]
  have hr : ∀ v : E3, ‖v‖ = 1 → ‖rounded S v‖ ≤ S + 867 / 1000 := fun v hv => by
    have := norm_add_le (S • v) (rounded S v - S • v)
    rw [add_sub_cancel, hn v hv] at this
    linarith [hd v]
  have e : tri (rounded S a) (rounded S b) (rounded S p) = S ^ 3 * tri a b p +
      (tri (rounded S a - S • a) (rounded S b) (rounded S p) + tri (S • a) (rounded S b - S • b) (rounded S p) +
        tri (S • a) (S • b) (rounded S p - S • p)) := by
    simp only [tri_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : |tri (rounded S a - S • a) (rounded S b) (rounded S p)| ≤
      867 / 1000 * (S + 867 / 1000) * (S + 867 / 1000) := by
    refine (abs_tri_le _ _ _).trans ?_
    have := hd a; have := hr b hb; have := hr p hp
    gcongr
  have h2 : |tri (S • a) (rounded S b - S • b) (rounded S p)| ≤ S * (867 / 1000) * (S + 867 / 1000) := by
    refine (abs_tri_le _ _ _).trans ?_
    rw [hn a ha]
    have := hd b; have := hr p hp
    gcongr
  have h4 : |tri (S • a) (S • b) (rounded S p - S • p)| ≤ S * S * (867 / 1000) := by
    refine (abs_tri_le _ _ _).trans ?_
    rw [hn a ha, hn b hb]
    have := hd p
    gcongr
  have h5 : 3 * S ^ 2 < S ^ 3 * tri a b p := by
    rw [div_lt_iff₀ hS0] at h
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < S ^ 2 by positivity)]
  rw [e]
  nlinarith [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h4).1]

end Geodesy.Spherical
