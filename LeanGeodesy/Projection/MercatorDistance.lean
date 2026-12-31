import LeanGeodesy.Geodesic
import LeanGeodesy.Projection.Mercator

/-!
# Distances measured on the Mercator map

Measure a distance on the map and multiply by the cosine of the latitude: how good is that? With `Δy` and `Δλ`
the differences on the map in units of the radius, and `σ` the central angle, there is an exact relation:

  `sin² (σ / 2) = cos φ₁ cos φ₂ (sinh² (Δy / 2) + sin² (Δλ / 2))`   (`sin_half_sq_eq_mercator`).

So the right factor is the geometric mean of the two cosines, and what is left is of second order.

* `mercatorDist_bounds`: **the chord `2 sin (σ / 2)` lies between `√(cos φ₁ cos φ₂) D √(1 - Δλ² / 12)` and
  `√(cos φ₁ cos φ₂) D cosh (Δy / 2)`**, with `D` the distance on the map.
* `centralAngle_bounds_mercatorDist`: the same for the central angle itself.
* `cos_mul_cos_eq_mid`: the cosine of the middle latitude is a little larger than the geometric mean:
  `cos φ₁ cos φ₂ = cos² φₘ - sin² (Δφ / 2)`.
* `mercator_buffer_bounds`: **a circle of radius `ρ` on the map around a place of latitude `φ₀` is on the ground
  between `cos φ₀ ρ e^(-ρ/2) √(1 - ρ² / 12)` and `cos φ₀ ρ (1 + e^ρ) / 2` from it** (chords): a buffer of
  `r` metres on the map is one of about `r cos φ₀` metres.

Everything is on the sphere. Longitudes are unwrapped; the upper bounds hold for any difference.
-/

namespace Geodesy.Projection

open Real Geodesic

theorem cos_pos_of_lat {φ : ℝ} (h : φ ∈ Set.Ioo (-(π / 2)) (π / 2)) : 0 < cos φ := cos_pos_of_mem_Ioo h

theorem sinh_mercatorY (φ : ℝ) : sinh (mercatorY φ) = tan φ := by rw [mercatorY, sinh_arsinh]

theorem cosh_mercatorY {φ : ℝ} (h : φ ∈ Set.Ioo (-(π / 2)) (π / 2)) : cosh (mercatorY φ) = 1 / cos φ := by
  rw [mercatorY, cosh_arsinh, sqrt_one_add_tan_sq (cos_pos_of_lat h)]

/-- **The exact relation between the central angle and the differences on the map.** -/
theorem sin_half_sq_eq_mercator {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (lam₁ lam₂ : ℝ) :
    sin (centralAngle φ₁ lam₁ φ₂ lam₂ / 2) ^ 2 = cos φ₁ * cos φ₂ *
      (sinh ((mercatorY φ₂ - mercatorY φ₁) / 2) ^ 2 + sin ((lam₂ - lam₁) / 2) ^ 2) := by
  have c1 := cos_pos_of_lat h₁
  have c2 := cos_pos_of_lat h₂
  have hsh : sinh ((mercatorY φ₂ - mercatorY φ₁) / 2) ^ 2 = (cosh (mercatorY φ₂ - mercatorY φ₁) - 1) / 2 := by
    have h1 := cosh_two_mul ((mercatorY φ₂ - mercatorY φ₁) / 2)
    have h2 := cosh_sq ((mercatorY φ₂ - mercatorY φ₁) / 2)
    rw [show 2 * ((mercatorY φ₂ - mercatorY φ₁) / 2) = mercatorY φ₂ - mercatorY φ₁ by ring] at h1
    linarith
  rw [hsh, sin_half_sq, sin_half_sq, cos_centralAngle, cosh_sub, cosh_mercatorY h₁, cosh_mercatorY h₂,
    sinh_mercatorY, sinh_mercatorY, tan_eq_sin_div_cos, tan_eq_sin_div_cos,
    show cos (lam₂ - lam₁) = cos (lam₁ - lam₂) by rw [← cos_neg]; ring_nf]
  field_simp
  ring

/-- The distance on the map, in units of the radius. -/
noncomputable def mercatorDist (φ₁ lam₁ φ₂ lam₂ : ℝ) : ℝ :=
  √((mercatorY φ₂ - mercatorY φ₁) ^ 2 + (lam₂ - lam₁) ^ 2)

theorem dist_mercator {R : ℝ} (hR : 0 ≤ R) (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    dist (mercator R φ₁ lam₁) (mercator R φ₂ lam₂) = R * mercatorDist φ₁ lam₁ φ₂ lam₂ := by
  rw [mercatorDist, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  change √((R * lam₁ - R * lam₂) ^ 2 + (R * mercatorY φ₁ - R * mercatorY φ₂) ^ 2) = _
  rw [show (R * lam₁ - R * lam₂) ^ 2 + (R * mercatorY φ₁ - R * mercatorY φ₂) ^ 2 =
      R ^ 2 * ((mercatorY φ₂ - mercatorY φ₁) ^ 2 + (lam₂ - lam₁) ^ 2) by ring,
    sqrt_mul (sq_nonneg R), sqrt_sq hR]

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have hm : MonotoneOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Ici, Set.mem_Ioi] at hy
    have hd : HasDerivAt (fun x => x * cosh x - sinh x) (1 * cosh y + y * sinh y - cosh y) y :=
      ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
    rw [hd.deriv]
    have := sinh_pos_iff.mpr hy
    nlinarith
  have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [zero_mul, sinh_zero, sub_zero] at this
  linarith

theorem sq_le_sinh_sq (x : ℝ) : x ^ 2 ≤ sinh x ^ 2 := by
  rw [← sq_abs x, ← sq_abs (sinh x), abs_sinh]
  exact pow_le_pow_left₀ (abs_nonneg x) (self_le_sinh_iff.mpr (abs_nonneg x)) 2

theorem sinh_sq_le (x : ℝ) : sinh x ^ 2 ≤ x ^ 2 * cosh x ^ 2 := by
  rw [← sq_abs (sinh x), abs_sinh, ← sq_abs x, ← cosh_abs x, ← mul_pow]
  exact pow_le_pow_left₀ (sinh_nonneg_iff.mpr (abs_nonneg x)) (sinh_le_mul_cosh (abs_nonneg x)) 2

theorem le_sin_sq (x : ℝ) : x ^ 2 * (1 - x ^ 2 / 3) ≤ sin x ^ 2 := by
  rw [← sq_abs (sin x), ← sq_abs x]
  have key : ∀ y : ℝ, 0 ≤ y → y ^ 2 * (1 - y ^ 2 / 3) ≤ sin y ^ 2 := by
    intro y hy
    rcases hy.eq_or_lt with rfl | hy
    · simp
    by_cases h6 : y ^ 2 ≤ 6
    · have h := (Real.sin_gt_sub_cube hy).le
      have h0 : 0 ≤ y - y ^ 3 / 6 := by nlinarith
      have := pow_le_pow_left₀ h0 h 2
      nlinarith [sq_nonneg (y ^ 3)]
    · nlinarith [sq_nonneg (sin y), sq_nonneg y]
  have h := key |x| (abs_nonneg x)
  rcases abs_choice x with hx | hx <;> rw [hx] at h ⊢ <;> simpa [sin_neg] using h

/-- **The chord between two places from the distance on the map.** -/
theorem mercatorDist_bounds {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (lam₁ lam₂ : ℝ) :
    √(cos φ₁ * cos φ₂) * mercatorDist φ₁ lam₁ φ₂ lam₂ * √(1 - (lam₂ - lam₁) ^ 2 / 12) ≤
        2 * sin (centralAngle φ₁ lam₁ φ₂ lam₂ / 2) ∧
      2 * sin (centralAngle φ₁ lam₁ φ₂ lam₂ / 2) ≤
        √(cos φ₁ * cos φ₂) * mercatorDist φ₁ lam₁ φ₂ lam₂ *
          cosh ((mercatorY φ₂ - mercatorY φ₁) / 2) := by
  have hc : 0 < cos φ₁ * cos φ₂ := mul_pos (cos_pos_of_lat h₁) (cos_pos_of_lat h₂)
  have hs : 0 ≤ sin (centralAngle φ₁ lam₁ φ₂ lam₂ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [centralAngle_nonneg φ₁ lam₁ φ₂ lam₂])
      (by linarith [centralAngle_le_pi φ₁ lam₁ φ₂ lam₂, pi_pos])
  have hid := sin_half_sq_eq_mercator h₁ h₂ lam₁ lam₂
  have hD : mercatorDist φ₁ lam₁ φ₂ lam₂ ^ 2 =
      (mercatorY φ₂ - mercatorY φ₁) ^ 2 + (lam₂ - lam₁) ^ 2 := sq_sqrt (by positivity)
  have hD0 : 0 ≤ mercatorDist φ₁ lam₁ φ₂ lam₂ := sqrt_nonneg _
  set D := mercatorDist φ₁ lam₁ φ₂ lam₂
  set y := mercatorY φ₂ - mercatorY φ₁
  set l := lam₂ - lam₁
  set C := cos φ₁ * cos φ₂
  have hC : √C ^ 2 = C := sq_sqrt hc.le
  constructor
  · by_cases hl : l ^ 2 ≤ 12
    · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, mul_pow, mul_pow, hC, hD, sq_sqrt (by linarith), hid]
      have e1 := sq_le_sinh_sq (y / 2)
      have e2 := le_sin_sq (l / 2)
      have e3 : (y ^ 2 + l ^ 2) * (1 - l ^ 2 / 12) ≤ 4 * (sinh (y / 2) ^ 2 + sin (l / 2) ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg l)]
      calc C * (y ^ 2 + l ^ 2) * (1 - l ^ 2 / 12) = C * ((y ^ 2 + l ^ 2) * (1 - l ^ 2 / 12)) := by ring
        _ ≤ C * (4 * (sinh (y / 2) ^ 2 + sin (l / 2) ^ 2)) := mul_le_mul_of_nonneg_left e3 hc.le
        _ = _ := by ring
    · have h0 : √(1 - l ^ 2 / 12) = 0 := sqrt_eq_zero_of_nonpos (by linarith [not_le.mp hl])
      rw [h0, mul_zero]; positivity
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, mul_pow, hC, hD, hid]
    have e1 := sinh_sq_le (y / 2)
    have e2 : sin (l / 2) ^ 2 ≤ (l / 2) ^ 2 := sin_sq_le_sq
    have e4 : 1 ≤ cosh (y / 2) ^ 2 := one_le_pow₀ (one_le_cosh _)
    have e3 : 4 * (sinh (y / 2) ^ 2 + sin (l / 2) ^ 2) ≤ (y ^ 2 + l ^ 2) * cosh (y / 2) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left e4 (sq_nonneg l)]
    calc _ = C * (4 * (sinh (y / 2) ^ 2 + sin (l / 2) ^ 2)) := by ring
      _ ≤ C * ((y ^ 2 + l ^ 2) * cosh (y / 2) ^ 2) := mul_le_mul_of_nonneg_left e3 hc.le
      _ = _ := by ring

/-- **The central angle from the distance on the map**; for `σ ≤ 0.1` the factor on the right is above
`0.9995`. -/
theorem centralAngle_bounds_mercatorDist {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (lam₁ lam₂ : ℝ) :
    √(cos φ₁ * cos φ₂) * mercatorDist φ₁ lam₁ φ₂ lam₂ * √(1 - (lam₂ - lam₁) ^ 2 / 12) ≤
        centralAngle φ₁ lam₁ φ₂ lam₂ ∧
      centralAngle φ₁ lam₁ φ₂ lam₂ * (1 - centralAngle φ₁ lam₁ φ₂ lam₂ ^ 2 / 24) ≤
        √(cos φ₁ * cos φ₂) * mercatorDist φ₁ lam₁ φ₂ lam₂ *
          cosh ((mercatorY φ₂ - mercatorY φ₁) / 2) := by
  obtain ⟨hl, hu⟩ := mercatorDist_bounds h₁ h₂ lam₁ lam₂
  have h0 := centralAngle_nonneg φ₁ lam₁ φ₂ lam₂
  set σ := centralAngle φ₁ lam₁ φ₂ lam₂
  refine ⟨hl.trans ?_, le_trans ?_ hu⟩
  · linarith [sin_le (show 0 ≤ σ / 2 by linarith)]
  · rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.sin_gt_sub_cube (show 0 < σ / 2 by linarith)
      nlinarith

/-- **The middle latitude**: its cosine squared is larger than the product of the cosines by
`sin² (Δφ / 2)`. -/
theorem cos_mul_cos_eq_mid (φ₁ φ₂ : ℝ) :
    cos φ₁ * cos φ₂ = cos ((φ₁ + φ₂) / 2) ^ 2 - sin ((φ₂ - φ₁) / 2) ^ 2 := by
  have h1 : φ₁ = (φ₁ + φ₂) / 2 - (φ₂ - φ₁) / 2 := by ring
  have h2 : φ₂ = (φ₁ + φ₂) / 2 + (φ₂ - φ₁) / 2 := by ring
  set m := (φ₁ + φ₂) / 2
  set d := (φ₂ - φ₁) / 2
  rw [h1, h2, cos_sub, cos_add]
  nlinarith [sin_sq_add_cos_sq m, sin_sq_add_cos_sq d]

/-- The cosine of the latitude changes at most `e^|Δy|` times. -/
theorem cos_le_exp_mul_cos {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) {ρ : ℝ} (h : |mercatorY φ₂ - mercatorY φ₁| ≤ ρ) :
    cos φ₂ ≤ exp ρ * cos φ₁ := by
  have c1 := cos_pos_of_lat h₁
  have c2 := cos_pos_of_lat h₂
  have key : cosh (mercatorY φ₁) ≤ exp ρ * cosh (mercatorY φ₂) := by
    obtain ⟨ha, hb⟩ := abs_le.mp h
    have e1 : exp (mercatorY φ₁) ≤ exp ρ * exp (mercatorY φ₂) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have e2 : exp (-mercatorY φ₁) ≤ exp ρ * exp (-mercatorY φ₂) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    rw [cosh_eq, cosh_eq]; linarith
  rw [cosh_mercatorY h₁, cosh_mercatorY h₂] at key
  rw [div_le_iff₀ c1] at key
  calc cos φ₂ = 1 * cos φ₂ := (one_mul _).symm
    _ ≤ (exp ρ * (1 / cos φ₂) * cos φ₁) * cos φ₂ := mul_le_mul_of_nonneg_right key c2.le
    _ = _ := by field_simp

/-- **A circle on the map**: the chords from the centre to its points. -/
theorem mercator_buffer_bounds {φ₀ φ : ℝ} (h₀ : φ₀ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h : φ ∈ Set.Ioo (-(π / 2)) (π / 2)) (lam₀ lam : ℝ) {ρ : ℝ} (hρ : mercatorDist φ₀ lam₀ φ lam = ρ) :
    cos φ₀ * ρ * exp (-ρ / 2) * √(1 - ρ ^ 2 / 12) ≤ 2 * sin (centralAngle φ₀ lam₀ φ lam / 2) ∧
      2 * sin (centralAngle φ₀ lam₀ φ lam / 2) ≤ cos φ₀ * ρ * ((1 + exp ρ) / 2) := by
  have c0 := cos_pos_of_lat h₀
  have c1 := cos_pos_of_lat h
  obtain ⟨hl, hu⟩ := mercatorDist_bounds h₀ h lam₀ lam
  have hρ0 : 0 ≤ ρ := hρ ▸ sqrt_nonneg _
  have hsq : (mercatorY φ - mercatorY φ₀) ^ 2 + (lam - lam₀) ^ 2 = ρ ^ 2 := by
    rw [← hρ, mercatorDist, sq_sqrt (by positivity)]
  have hy : |mercatorY φ - mercatorY φ₀| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (lam - lam₀)]) hρ0
  have hE : exp (ρ / 2) ^ 2 = exp ρ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hE' : exp (-ρ / 2) ^ 2 * exp ρ = 1 := by
    rw [← exp_nat_mul, ← exp_add, ← exp_zero]; congr 1; push_cast; ring
  have r1 : √(cos φ₀ * cos φ) ≤ cos φ₀ * exp (ρ / 2) := by
    rw [sqrt_le_left (by positivity), mul_pow, hE]
    nlinarith [cos_le_exp_mul_cos h₀ h hy]
  have r2 : cos φ₀ * exp (-ρ / 2) ≤ √(cos φ₀ * cos φ) := by
    refine le_sqrt_of_sq_le ?_
    have := cos_le_exp_mul_cos h h₀ (by rw [abs_sub_comm]; exact hy : |mercatorY φ₀ - mercatorY φ| ≤ ρ)
    calc (cos φ₀ * exp (-ρ / 2)) ^ 2 = cos φ₀ * exp (-ρ / 2) ^ 2 * cos φ₀ := by ring
      _ ≤ cos φ₀ * exp (-ρ / 2) ^ 2 * (exp ρ * cos φ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = cos φ₀ * cos φ * (exp (-ρ / 2) ^ 2 * exp ρ) := by ring
      _ = _ := by rw [hE', mul_one]
  rw [hρ] at hl hu
  constructor
  · refine le_trans ?_ hl
    have r3 : √(1 - ρ ^ 2 / 12) ≤ √(1 - (lam - lam₀) ^ 2 / 12) :=
      sqrt_le_sqrt (by nlinarith [sq_nonneg (mercatorY φ - mercatorY φ₀)])
    calc _ = (cos φ₀ * exp (-ρ / 2)) * ρ * √(1 - ρ ^ 2 / 12) := by ring
      _ ≤ _ := by gcongr
  · refine hu.trans ?_
    have r4 : cosh ((mercatorY φ - mercatorY φ₀) / 2) ≤ cosh (ρ / 2) := by
      rw [cosh_le_cosh, abs_of_nonneg (show 0 ≤ ρ / 2 by linarith), abs_div, abs_two]; linarith
    calc _ ≤ cos φ₀ * exp (ρ / 2) * ρ * cosh (ρ / 2) := by gcongr
      _ = cos φ₀ * ρ * ((1 + exp ρ) / 2) := by
        have : exp (ρ / 2) * cosh (ρ / 2) = (1 + exp ρ) / 2 := by
          rw [cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, add_halves]
          ring
        rw [← this]; ring

end Geodesy.Projection
