import LeanGeodesy.Geodesic.Andoyer
import LeanGeodesy.Geodesic.Vincenty

/-!
# The distance formula of Thomas

`thomas` is the formula as Boost.Geometry computes it, over the semi-major axis, for the parametric latitudes of the
two places and their difference of longitude.

`thomas_second_order`: **for a fixed geodesic, shorter than half a great circle on the auxiliary sphere, and a
varying flattening `f`, the formula differs from the length by `o (f²)`.**

There is no bound for a given `f`, and none that is uniform near antipodal points.
-/

namespace Geodesy.Thomas

open Real Set Filter Topology Asymptotics Geodesy.AuxiliarySphere Geodesy.Andoyer Geodesy.Vincenty

/-- The formula. -/
noncomputable def thomas (f β₁ β₂ L : ℝ) : ℝ :=
  let P := (β₁ + β₂) / 2
  let Q := (β₂ - β₁) / 2
  let Λ := sin Q ^ 2 + (cos P ^ 2 - sin Q ^ 2) * sin (L / 2) ^ 2
  let d := arccos (1 - 2 * Λ)
  let U := 2 * sin P ^ 2 * cos Q ^ 2 / (1 - Λ)
  let V := 2 * sin Q ^ 2 * cos P ^ 2 / Λ
  let X := U + V
  let Y := U - V
  let T := d / sin d
  let D := 4 * T ^ 2
  let E := 2 * (1 - 2 * Λ)
  let A := D * E
  let B := 2 * D
  let C := T - (A - E) / 2
  sin d * (T - f * (T * X - Y) / 4 + f ^ 2 / 64 * (X * (A + C * X) - Y * (B + E * Y) + D * X * Y))

/-- The coefficient of `-f / 4`, for the squares `p₁`, `p₂` of the sum and the difference of the sines. -/
noncomputable def firstTerm (p₁ p₂ x : ℝ) : ℝ :=
  x * (p₁ / (1 + cos x) + p₂ / (1 - cos x)) - sin x * (p₁ / (1 + cos x) - p₂ / (1 - cos x))

/-- The coefficient of `f² / 64`. -/
noncomputable def secondTerm (p₁ p₂ x : ℝ) : ℝ :=
  sin x * ((p₁ / (1 + cos x) + p₂ / (1 - cos x)) * (4 * (x / sin x) ^ 2 * (2 * cos x) +
      (x / sin x - (4 * (x / sin x) ^ 2 * (2 * cos x) - 2 * cos x) / 2) * (p₁ / (1 + cos x) + p₂ / (1 - cos x))) -
    (p₁ / (1 + cos x) - p₂ / (1 - cos x)) * (2 * (4 * (x / sin x) ^ 2) +
      2 * cos x * (p₁ / (1 + cos x) - p₂ / (1 - cos x))) +
    4 * (x / sin x) ^ 2 * (p₁ / (1 + cos x) + p₂ / (1 - cos x)) * (p₁ / (1 + cos x) - p₂ / (1 - cos x)))

/-- The formula depends on the longitude through the central angle only. -/
theorem thomas_eq {f β₁ β₂ L : ℝ} (h : 0 < sin (arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) L)) :
    thomas f β₁ β₂ L = arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) L -
      f / 4 * firstTerm ((sin β₁ + sin β₂) ^ 2) ((sin β₁ - sin β₂) ^ 2) (arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) L) +
      f ^ 2 / 64 * secondTerm ((sin β₁ + sin β₂) ^ 2) ((sin β₁ - sin β₂) ^ 2)
        (arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) L) := by
  set P := (β₁ + β₂) / 2 with hP
  set Q := (β₂ - β₁) / 2 with hQ
  have b1 : β₁ = P - Q := by rw [hP, hQ]; ring
  have b2 : β₂ = P + Q := by rw [hP, hQ]; ring
  have hp := sin_sq_add_cos_sq P
  have hq := sin_sq_add_cos_sq Q
  have hl : cos L = 1 - 2 * sin (L / 2) ^ 2 := by
    have h1 := cos_two_mul (L / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
    linarith [sin_sq_add_cos_sq (L / 2)]
  have hΛ : 1 - 2 * (sin Q ^ 2 + (cos P ^ 2 - sin Q ^ 2) * sin (L / 2) ^ 2) =
      sin β₁ * sin β₂ + cos β₁ * cos β₂ * cos L := by
    rw [b1, b2, hl, sin_sub, sin_add, cos_sub, cos_add]
    have e1 : cos P ^ 2 = 1 - sin P ^ 2 := by linarith
    have e2 : cos Q ^ 2 = 1 - sin Q ^ 2 := by linarith
    ring_nf
    simp only [e1, e2]
    ring
  have hc := cos_arc h
  have hd : arccos (1 - 2 * (sin Q ^ 2 + (cos P ^ 2 - sin Q ^ 2) * sin (L / 2) ^ 2)) =
      arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) L := by rw [hΛ, arc]
  have hsum : (sin β₁ + sin β₂) ^ 2 = 4 * (sin P ^ 2 * cos Q ^ 2) := by rw [b1, b2, sin_sub, sin_add]; ring
  have hdiff : (sin β₁ - sin β₂) ^ 2 = 4 * (sin Q ^ 2 * cos P ^ 2) := by rw [b1, b2, sin_sub, sin_add]; ring
  simp only [thomas, ← hP, ← hQ]
  rw [hd, hΛ, ← hc, hsum, hdiff]
  rw [← hc] at hΛ
  generalize sin Q ^ 2 + (cos P ^ 2 - sin Q ^ 2) * sin (L / 2) ^ 2 = Λ at *
  generalize arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) L = d at *
  have u1 : 2 * sin P ^ 2 * cos Q ^ 2 / (1 - Λ) = 4 * (sin P ^ 2 * cos Q ^ 2) / (1 + cos d) := by
    rw [← hΛ, show 1 + (1 - 2 * Λ) = 2 * (1 - Λ) by ring, show 4 * (sin P ^ 2 * cos Q ^ 2) =
      2 * (2 * sin P ^ 2 * cos Q ^ 2) by ring, mul_div_mul_left _ _ two_ne_zero]
  have u2 : 2 * sin Q ^ 2 * cos P ^ 2 / Λ = 4 * (sin Q ^ 2 * cos P ^ 2) / (1 - cos d) := by
    rw [← hΛ, show 1 - (1 - 2 * Λ) = 2 * Λ by ring, show 4 * (sin Q ^ 2 * cos P ^ 2) =
      2 * (2 * sin Q ^ 2 * cos P ^ 2) by ring, mul_div_mul_left _ _ two_ne_zero]
  rw [u1, u2, firstTerm, secondTerm]
  generalize 4 * (sin P ^ 2 * cos Q ^ 2) / (1 + cos d) = U
  generalize 4 * (sin Q ^ 2 * cos P ^ 2) / (1 - cos d) = V
  have hT : sin d * (d / sin d) = d := mul_div_cancel₀ _ h.ne'
  linear_combination (1 - f / 4 * (U + V)) * hT

/-! ## Expansions of the second order -/

/-- `g f = a + b f + c f² + o (f²)`. -/
def Exp2 (g : ℝ → ℝ) (a b c : ℝ) : Prop := (fun f => g f - (a + b * f + c * f ^ 2)) =o[𝓝 0] fun f : ℝ => f ^ 2

theorem Exp2.add {g h : ℝ → ℝ} {a b c a' b' c' : ℝ} (hg : Exp2 g a b c) (hh : Exp2 h a' b' c') :
    Exp2 (fun f => g f + h f) (a + a') (b + b') (c + c') :=
  (IsLittleO.add hg hh).congr_left fun f => by ring

theorem Exp2.const_mul {g : ℝ → ℝ} {a b c : ℝ} (k : ℝ) (hg : Exp2 g a b c) :
    Exp2 (fun f => k * g f) (k * a) (k * b) (k * c) :=
  (IsLittleO.const_mul_left hg k).congr_left fun f => by ring

/-- A function with a derivative, times `f`. -/
theorem exp2_id_mul {g : ℝ → ℝ} {b : ℝ} (hg : HasDerivAt g b 0) : Exp2 (fun f => f * g f) 0 (g 0) b := by
  have h := (isBigO_refl (fun f : ℝ => f) (𝓝 0)).mul_isLittleO (hasDerivAt_iff_isLittleO.mp hg)
  refine (h.congr_left fun f => ?_).congr_right fun f => ?_
  · simp only [smul_eq_mul, sub_zero]; ring
  · simp only [sub_zero]; ring

/-- A continuous function, times `f²`. -/
theorem exp2_sq_mul {g : ℝ → ℝ} (hg : ContinuousAt g 0) : Exp2 (fun f => f ^ 2 * g f) 0 0 (g 0) := by
  have h1 : (fun f => g f - g 0) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
    rw [isLittleO_one_iff]
    simpa using hg.tendsto.sub_const (g 0)
  have h := (isBigO_refl (fun f : ℝ => f ^ 2) (𝓝 0)).mul_isLittleO h1
  exact (h.congr_left fun f => by ring).congr_right fun f => by ring

/-- Taylor's theorem of the second order. -/
theorem taylor_two {F F' : ℝ → ℝ} {x₀ F₂ : ℝ} (h1 : ∀ᶠ x in 𝓝 x₀, HasDerivAt F (F' x) x) (h2 : HasDerivAt F' F₂ x₀) :
    (fun y => F (x₀ + y) - (F x₀ + F' x₀ * y + F₂ / 2 * y ^ 2)) =o[𝓝 0] fun y : ℝ => y ^ 2 := by
  rw [isLittleO_iff]
  intro ε hε
  have hsh : Tendsto (fun y => x₀ + y) (𝓝 0) (𝓝 x₀) := by
    have : ContinuousAt (fun y => x₀ + y) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have h3 := (isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp h2)) hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hsh.eventually (h1.and h3))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
  have hsub : ∀ t ∈ uIcc 0 y, |t| ≤ |y| ∧ t ∈ Metric.ball (0 : ℝ) δ := fun t ht => by
    have h4 : |t| ≤ |y| := by simpa using abs_sub_left_of_mem_uIcc ht
    exact ⟨h4, by rw [mem_ball_zero_iff] at hy ⊢; exact h4.trans_lt hy⟩
  have hd : ∀ t ∈ uIcc 0 y, HasDerivWithinAt (fun y => F (x₀ + y) - (F x₀ + F' x₀ * y + F₂ / 2 * y ^ 2))
      (F' (x₀ + t) - F' x₀ - F₂ * t) (uIcc 0 y) t := fun t ht => by
    have a := (hb t (hsub t ht).2).1
    have b : HasDerivAt (fun y => F (x₀ + y)) (F' (x₀ + t)) t := by
      simpa using a.comp_const_add x₀ t
    have e : HasDerivAt (fun y : ℝ => F x₀ + F' x₀ * y + F₂ / 2 * y ^ 2) (F' x₀ + F₂ * t) t := by
      refine ((((hasDerivAt_id t).const_mul (F' x₀)).const_add (F x₀)).add
        ((hasDerivAt_pow 2 t).const_mul (F₂ / 2))).congr_deriv ?_
      norm_num; ring
    exact ((b.sub e).congr_deriv (by ring)).hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc 0 y, ‖F' (x₀ + t) - F' x₀ - F₂ * t‖ ≤ ε * |y| := fun t ht => by
    have a := (hb t (hsub t ht).2).2
    simp only [add_sub_cancel_left, smul_eq_mul, norm_eq_abs] at a
    rw [norm_eq_abs, mul_comm F₂]
    exact a.trans (mul_le_mul_of_nonneg_left (hsub t ht).1 hε.le)
  have h5 := (convex_uIcc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd left_mem_uIcc right_mem_uIcc
  simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, sub_zero] at h5
  refine h5.trans (le_of_eq ?_)
  rw [norm_eq_abs, norm_eq_abs, abs_pow]; ring

/-- Composition. -/
theorem Exp2.comp {F F' g : ℝ → ℝ} {x₀ F₂ b c : ℝ} (hg : Exp2 g x₀ b c)
    (h1 : ∀ᶠ x in 𝓝 x₀, HasDerivAt F (F' x) x) (h2 : HasDerivAt F' F₂ x₀) :
    Exp2 (fun f => F (g f)) (F x₀) (F' x₀ * b) (F' x₀ * c + F₂ / 2 * b ^ 2) := by
  have hsq : (fun f : ℝ => f ^ 2) =o[𝓝 0] fun f : ℝ => f := by
    simpa using isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)
  have hlin : (fun f => g f - x₀ - b * f) =o[𝓝 0] fun f : ℝ => f := by
    have h3 := (IsLittleO.trans hg hsq).add (hsq.const_mul_left c)
    exact h3.congr_left fun f => by ring
  have hO : (fun f => g f - x₀) =O[𝓝 0] fun f : ℝ => f := by
    have h3 := hlin.isBigO.add ((isBigO_refl (fun f : ℝ => f) (𝓝 0)).const_mul_left b)
    exact h3.congr_left fun f => by ring
  have ht : Tendsto (fun f => g f - x₀) (𝓝 0) (𝓝 0) := hO.trans_tendsto tendsto_id
  have a1 : (fun f => F (x₀ + (g f - x₀)) - (F x₀ + F' x₀ * (g f - x₀) + F₂ / 2 * (g f - x₀) ^ 2)) =o[𝓝 0]
      fun f : ℝ => f ^ 2 := ((taylor_two h1 h2).comp_tendsto ht).trans_isBigO (hO.pow 2)
  have a2 : (fun f => (g f - x₀ - b * f) * (g f - x₀ + b * f)) =o[𝓝 0] fun f : ℝ => f ^ 2 :=
    (hlin.mul_isBigO (hO.add ((isBigO_refl (fun f : ℝ => f) (𝓝 0)).const_mul_left b))).congr_right fun f => by ring
  refine ((a1.add (IsLittleO.const_mul_left hg (F' x₀))).add (a2.const_mul_left (F₂ / 2))).congr_left fun f => ?_
  rw [add_sub_cancel]; ring

/-! ## The length and the longitude -/

theorem sqrt_one_sub_bound {u : ℝ} (hu : |u| ≤ 1 / 2) : |√(1 - u) - (1 - u / 2 - u ^ 2 / 8)| ≤ |u| ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  have h3 := sq_sqrt (show 0 ≤ 1 - u by linarith)
  have h4 := sqrt_nonneg (1 - u)
  set r := √(1 - u)
  have h5 : 1 / 2 ≤ r + (1 - u / 2 - u ^ 2 / 8) := by nlinarith
  have h6 : (r - (1 - u / 2 - u ^ 2 / 8)) * (r + (1 - u / 2 - u ^ 2 / 8)) = -(u ^ 3 * (1 / 8 + u / 64)) := by
    linear_combination h3
  have h7 : |r - (1 - u / 2 - u ^ 2 / 8)| * (r + (1 - u / 2 - u ^ 2 / 8)) = |u| ^ 3 * (1 / 8 + u / 64) := by
    rw [← abs_of_pos (show 0 < r + (1 - u / 2 - u ^ 2 / 8) by linarith), ← abs_mul, h6, abs_neg, abs_mul, abs_pow,
      abs_of_pos (show 0 < 1 / 8 + u / 64 by linarith)]
  have h8 := pow_nonneg (abs_nonneg u) 3
  nlinarith [abs_nonneg (r - (1 - u / 2 - u ^ 2 / 8))]

variable {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
include hcs hs

theorem speedF_bound (σ : ℝ) {f : ℝ} (hf : |f| ≤ 1 / 6) :
    |speedF c f σ - (1 - f * auxCos c σ ^ 2 + f ^ 2 / 2 * (auxCos c σ ^ 2 - auxCos c σ ^ 4))| ≤ 28 * |f| ^ 3 := by
  have hC := auxCos_sq_le hcs hs σ
  have hC0 := sq_nonneg (auxCos c σ)
  have hC4 : auxCos c σ ^ 4 = (auxCos c σ ^ 2) ^ 2 := by ring
  rw [speedF, hC4]
  generalize auxCos c σ ^ 2 = C at *
  have hu : |(2 * f - f ^ 2) * C| ≤ 3 * |f| := by
    rw [show (2 * f - f ^ 2) * C = f * ((2 - f) * C) by ring, abs_mul, mul_comm 3]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg f)
    obtain ⟨h1, h2⟩ := abs_le.mp hf
    rw [abs_le]; constructor <;> nlinarith
  have h1 := sqrt_one_sub_bound (hu.trans (by linarith))
  have h2 : |(2 * f - f ^ 2) * C| ^ 3 ≤ 27 * |f| ^ 3 := by
    calc _ ≤ (3 * |f|) ^ 3 := by gcongr
      _ = _ := by ring
  have h3 : |(-4 * f ^ 3 + f ^ 4) * C ^ 2 / 8| ≤ |f| ^ 3 := by
    rw [show (-4 * f ^ 3 + f ^ 4) * C ^ 2 / 8 = f ^ 3 * ((f - 4) * C ^ 2 / 8) by ring, abs_mul, abs_pow]
    refine mul_le_of_le_one_right (by positivity) ?_
    obtain ⟨h1, h2⟩ := abs_le.mp hf
    have : C ^ 2 ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg C]
  have e : √(1 - (2 * f - f ^ 2) * C) - (1 - f * C + f ^ 2 / 2 * (C - C ^ 2)) =
      (√(1 - (2 * f - f ^ 2) * C) - (1 - (2 * f - f ^ 2) * C / 2 - ((2 * f - f ^ 2) * C) ^ 2 / 8)) -
        (-4 * f ^ 3 + f ^ 4) * C ^ 2 / 8 := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- An integral of the speed with a weight, to the second order. -/
theorem exp2_weighted {g : ℝ → ℝ} (hg : Continuous g) (m : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Exp2 (fun f => ∫ σ in (m - h)..(m + h), g σ * speedF c f σ) (∫ σ in (m - h)..(m + h), g σ)
      (-∫ σ in (m - h)..(m + h), g σ * auxCos c σ ^ 2)
      ((∫ σ in (m - h)..(m + h), g σ * (auxCos c σ ^ 2 - auxCos c σ ^ 4)) / 2) := by
  have hC := continuous_auxCos hcs hs
  have hle : m - h ≤ m + h := by linarith
  have hO : (fun f => (∫ σ in (m - h)..(m + h), g σ * speedF c f σ) - ((∫ σ in (m - h)..(m + h), g σ) +
      (-∫ σ in (m - h)..(m + h), g σ * auxCos c σ ^ 2) * f +
      ((∫ σ in (m - h)..(m + h), g σ * (auxCos c σ ^ 2 - auxCos c σ ^ 4)) / 2) * f ^ 2)) =O[𝓝 0] fun f : ℝ => f ^ 3 := by
    refine IsBigO.of_bound (28 * ∫ σ in (m - h)..(m + h), |g σ|) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 6 by norm_num)] with f hf
    rw [mem_ball_zero_iff, norm_eq_abs] at hf
    have hsp : Continuous fun σ => speedF c f σ := by unfold speedF; fun_prop
    have e : (∫ σ in (m - h)..(m + h), g σ * speedF c f σ) - ((∫ σ in (m - h)..(m + h), g σ) +
        (-∫ σ in (m - h)..(m + h), g σ * auxCos c σ ^ 2) * f +
        ((∫ σ in (m - h)..(m + h), g σ * (auxCos c σ ^ 2 - auxCos c σ ^ 4)) / 2) * f ^ 2) =
        ∫ σ in (m - h)..(m + h), g σ * (speedF c f σ -
          (1 - f * auxCos c σ ^ 2 + f ^ 2 / 2 * (auxCos c σ ^ 2 - auxCos c σ ^ 4))) := by
      have i : ∀ φ : ℝ → ℝ, Continuous φ → IntervalIntegrable φ MeasureTheory.volume (m - h) (m + h) := fun φ hφ =>
        hφ.intervalIntegrable _ _
      rw [show (fun σ => g σ * (speedF c f σ -
          (1 - f * auxCos c σ ^ 2 + f ^ 2 / 2 * (auxCos c σ ^ 2 - auxCos c σ ^ 4)))) = fun σ =>
          ((g σ * speedF c f σ - g σ) + f * (g σ * auxCos c σ ^ 2)) -
            f ^ 2 / 2 * (g σ * (auxCos c σ ^ 2 - auxCos c σ ^ 4)) from funext fun σ => by ring,
        intervalIntegral.integral_sub (i _ (by fun_prop)) (i _ (by fun_prop)),
        intervalIntegral.integral_add (i _ (by fun_prop)) (i _ (by fun_prop)),
        intervalIntegral.integral_sub (i _ (by fun_prop)) (i _ hg), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le hle (g := fun σ => 28 * |f| ^ 3 * |g σ|)
      (Eventually.of_forall fun σ _ => ?_) ((hg.abs.const_mul _).intervalIntegrable _ _)).trans (le_of_eq ?_)
    · rw [norm_mul, norm_eq_abs, norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (speedF_bound hcs hs σ hf.le) (abs_nonneg _)
    · rw [intervalIntegral.integral_const_mul, norm_eq_abs, abs_pow]; ring
  exact hO.trans_isLittleO (isLittleO_pow_pow (by norm_num))

/-- The integral of the fourth power. -/
theorem integral_auxCos_four (m h : ℝ) : ∫ σ in (m - h)..(m + h), auxCos c σ ^ 4 =
    2 * h - 2 * c ^ 2 * (h - sin h * cos h * (cos m ^ 2 - sin m ^ 2)) +
      c ^ 4 * (3 / 4 * h - 3 / 4 * ((cos m ^ 2 - sin m ^ 2) * (sin h * cos h)) -
        ((cos m ^ 2 - sin m ^ 2) * (sin h * cos h) -
          (2 * (cos m ^ 2 - sin m ^ 2) ^ 2 - 1) * (sin h * cos h) * (cos h ^ 2 - sin h ^ 2)) / 4) := by
  have hd : ∀ σ ∈ uIcc (m - h) (m + h), HasDerivAt (fun t => t - c ^ 2 * (t - sin t * cos t) +
      c ^ 4 * (3 / 8 * t - 3 / 8 * (sin t * cos t) - sin t ^ 3 * cos t / 4)) (auxCos c σ ^ 4) σ := fun σ _ => by
    have a := (hasDerivAt_sin σ).mul (hasDerivAt_cos σ)
    have b := ((hasDerivAt_sin σ).pow 3).mul (hasDerivAt_cos σ)
    refine (((hasDerivAt_id σ).sub (((hasDerivAt_id σ).sub a).const_mul (c ^ 2))).add
      (((((hasDerivAt_id σ).const_mul (3 / 8)).sub (a.const_mul (3 / 8))).sub (b.div_const 4)).const_mul
        (c ^ 4))).congr_deriv ?_
    have e : auxCos c σ ^ 4 = (1 - c ^ 2 * sin σ ^ 2) ^ 2 := by
      rw [show auxCos c σ ^ 4 = (auxCos c σ ^ 2) ^ 2 by ring, (auxCos_sq hcs hs σ).1, auxSin]; ring
    have e2 : cos σ ^ 2 = 1 - sin σ ^ 2 := by linarith [sin_sq_add_cos_sq σ]
    rw [e]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply]
    ring_nf
    simp only [e2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((continuous_auxCos hcs hs).pow 4).intervalIntegrable _ _)]
  simp only [sin_add, sin_sub, cos_add, cos_sub]
  have e1 : cos m ^ 2 = 1 - sin m ^ 2 := by linarith [sin_sq_add_cos_sq m]
  have e2 : cos h ^ 2 = 1 - sin h ^ 2 := by linarith [sin_sq_add_cos_sq h]
  have e3 : cos m ^ 4 = (1 - sin m ^ 2) ^ 2 := by rw [← e1]; ring
  have e5 : cos h ^ 3 = (1 - sin h ^ 2) * cos h := by rw [← e2]; ring
  ring_nf
  simp only [e1, e3, e5]
  ring

omit hcs hs in
theorem hasDerivAt_firstTerm (p₁ p₂ : ℝ) {x : ℝ} (h1 : 1 + cos x ≠ 0) (h2 : 1 - cos x ≠ 0) :
    HasDerivAt (firstTerm p₁ p₂) ((p₁ / (1 + cos x) + p₂ / (1 - cos x)) +
      x * (p₁ * sin x / (1 + cos x) ^ 2 - p₂ * sin x / (1 - cos x) ^ 2) -
      cos x * (p₁ / (1 + cos x) - p₂ / (1 - cos x)) -
      sin x * (p₁ * sin x / (1 + cos x) ^ 2 + p₂ * sin x / (1 - cos x) ^ 2)) x := by
  have a := (hasDerivAt_const x p₁).div ((hasDerivAt_cos x).const_add 1) h1
  have b := (hasDerivAt_const x p₂).div ((hasDerivAt_cos x).const_sub 1) h2
  refine (((hasDerivAt_id x).mul (a.add b)).sub ((hasDerivAt_sin x).mul (a.sub b))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, id]
  ring

/-- **Thomas's formula is right to the second order in the flattening.** -/
theorem thomas_second_order (m : ℝ) {h : ℝ} (hh : h ∈ Ioo 0 (π / 2)) :
    (fun f => lengthF c m h f - thomas f (arcsin (auxSin c (m - h))) (arcsin (auxSin c (m + h)))
      (lonF c s m h f)) =o[𝓝 0] fun f : ℝ => f ^ 2 := by
  obtain ⟨h0, h1⟩ := hh
  have hD : 2 * h ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have hsh : 0 < sin h := sin_pos_of_mem_Ioo ⟨h0, by linarith⟩
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hg : 0 < sin h * cos h := mul_pos hsh hch
  have hm1 : ∀ σ, auxSin c σ ∈ Icc (-1 : ℝ) 1 := fun σ => by
    have := (auxCos_sq hcs hs σ)
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (auxCos c σ)]))
  have hsin : ∀ σ, sin (arcsin (auxSin c σ)) = auxSin c σ := fun σ => sin_arcsin (hm1 σ).1 (hm1 σ).2
  have hcos : ∀ σ, cos (arcsin (auxSin c σ)) = auxCos c σ := fun σ => cos_arcsin _
  obtain ⟨e1, e2⟩ := sphere_ends hcs hs m h
  have hC := continuous_auxCos hcs hs
  have hC0 : ∀ σ, auxCos c σ ^ 2 ≠ 0 := fun σ => pow_ne_zero 2 (auxCos_sq hcs hs σ).2.ne'
  -- trigonometry of the half arc
  have hm := sin_sq_add_cos_sq m
  have hh2 := sin_sq_add_cos_sq h
  have s2 : sin (2 * h) = 2 * (sin h * cos h) := by rw [sin_two_mul]; ring
  have c2 : cos (2 * h) = cos h ^ 2 - sin h ^ 2 := cos_two_mul' h
  have d1 : 1 + cos (2 * h) = 2 * cos h ^ 2 := by rw [c2]; linarith
  have d2 : 1 - cos (2 * h) = 2 * sin h ^ 2 := by rw [c2]; linarith
  have hS : auxSin c (m - h) * auxSin c (m + h) =
      c ^ 2 * ((cos h ^ 2 - sin h ^ 2) - (cos m ^ 2 - sin m ^ 2)) / 2 := by
    rw [auxSin, auxSin, sin_sub, sin_add]
    have a1 : cos m ^ 2 = 1 - sin m ^ 2 := by linarith
    have a2 : cos h ^ 2 = 1 - sin h ^ 2 := by linarith
    ring_nf
    simp only [a1, a2]
    ring
  have hp1 : (auxSin c (m - h) + auxSin c (m + h)) ^ 2 = 4 * c ^ 2 * sin m ^ 2 * cos h ^ 2 := by
    rw [auxSin, auxSin, sin_sub, sin_add]; ring
  have hp2 : (auxSin c (m - h) - auxSin c (m + h)) ^ 2 = 4 * c ^ 2 * cos m ^ 2 * sin h ^ 2 := by
    rw [auxSin, auxSin, sin_sub, sin_add]; ring
  set p := auxSin c (m - h) * auxSin c (m + h) with hp
  set k := auxCos c (m - h) * auxCos c (m + h) with hk
  set L := lonF c s m h with hL
  -- the central angle
  have harc : arc p k (L 0) = 2 * h := by
    rw [arc, e1, show p + (cos (2 * h) - p) = cos (2 * h) by ring, arccos_cos hD.1.le hD.2.le]
  have hsarc : 0 < sin (arc p k (L 0)) := by rw [harc]; exact sin_pos_of_mem_Ioo hD
  have haz : sinAz p k (L 0) = s := by
    rw [sinAz, harc, e2, mul_div_cancel_right₀ _ (sin_pos_of_mem_Ioo hD).ne']
  have hcarc : Continuous (arc p k) := by unfold arc; fun_prop
  have hnear : ∀ᶠ l in 𝓝 (L 0), 0 < sin (arc p k l) :=
    (continuous_sin.comp hcarc).continuousAt.eventually (lt_mem_nhds hsarc)
  have dL : HasDerivAt L (-(s * (2 * h))) 0 := hasDerivAt_lonF hcs hs m h0.le
  have dθ : HasDerivAt (fun f => arc p k (L f)) (-(s ^ 2 * (2 * h))) 0 := by
    refine ((hasDerivAt_arc hsarc).comp (0 : ℝ) dL).congr_deriv ?_
    rw [haz]; ring
  -- expansions
  have i2 := integral_auxCos_sq hcs hs m h
  have i4 := integral_auxCos_four hcs hs m h
  have ic : ∀ n : ℕ, IntervalIntegrable (fun σ => auxCos c σ ^ n) MeasureTheory.volume (m - h) (m + h) := fun n =>
    (hC.pow n).intervalIntegrable _ _
  have xl : Exp2 (lengthF c m h) (2 * h) (-∫ σ in (m - h)..(m + h), auxCos c σ ^ 2)
      (((∫ σ in (m - h)..(m + h), auxCos c σ ^ 2) - ∫ σ in (m - h)..(m + h), auxCos c σ ^ 4) / 2) := by
    have a := exp2_weighted hcs hs (g := fun _ => 1) continuous_const m h0.le
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at a
    rw [intervalIntegral.integral_sub (ic 2) (ic 4), show m + h - (m - h) = 2 * h by ring] at a
    exact a
  have xL : Exp2 L (L 0) (-(s * (2 * h))) (s * (2 * h - ∫ σ in (m - h)..(m + h), auxCos c σ ^ 2) / 2) := by
    have a := exp2_weighted hcs hs (g := fun σ => s / auxCos c σ ^ 2) (continuous_const.div (hC.pow 2) hC0) m h0.le
    have b0 : ∫ σ in (m - h)..(m + h), s / auxCos c σ ^ 2 = L 0 := by
      simp only [hL, lonF, speedF_zero, mul_one]
    have b1 : ∫ σ in (m - h)..(m + h), s / auxCos c σ ^ 2 * auxCos c σ ^ 2 = s * (2 * h) := by
      rw [intervalIntegral.integral_congr (g := fun _ => s) fun σ _ => div_mul_cancel₀ _ (hC0 σ),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have b2 : ∫ σ in (m - h)..(m + h), s / auxCos c σ ^ 2 * (auxCos c σ ^ 2 - auxCos c σ ^ 4) =
        s * (2 * h - ∫ σ in (m - h)..(m + h), auxCos c σ ^ 2) := by
      rw [intervalIntegral.integral_congr (g := fun σ => s * (1 - auxCos c σ ^ 2)) fun σ _ => by
        have := (auxCos_sq hcs hs σ).2.ne'
        simp only
        field_simp, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (ic 2), intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [b0, b1, b2] at a
    refine a.congr_left fun f => ?_
    simp only [hL, lonF]
    congr 1
    exact intervalIntegral.integral_congr fun σ _ => by ring
  have xθ := xL.comp (hnear.mono fun l hl => hasDerivAt_arc hl) (hasDerivAt_sinAz hsarc)
  rw [haz, harc] at xθ
  -- the terms of the formula
  set P₁ := 4 * c ^ 2 * sin m ^ 2 * cos h ^ 2 with hP1
  set P₂ := 4 * c ^ 2 * cos m ^ 2 * sin h ^ 2 with hP2
  have n1 : 1 + cos (2 * h) ≠ 0 := by rw [d1]; positivity
  have n2 : 1 - cos (2 * h) ≠ 0 := by rw [d2]; positivity
  have n3 : sin (2 * h) ≠ 0 := (sin_pos_of_mem_Ioo hD).ne'
  have dK := hasDerivAt_firstTerm P₁ P₂ n1 n2
  have dKθ := HasDerivAt.comp (0 : ℝ) (by rw [harc]; exact dK) dθ
  have cN : ContinuousAt (secondTerm P₁ P₂) (2 * h) := by
    unfold secondTerm
    fun_prop (disch := assumption)
  have cNθ : ContinuousAt (fun f => secondTerm P₁ P₂ (arc p k (L f))) 0 :=
    ContinuousAt.comp (g := secondTerm P₁ P₂) (f := fun f => arc p k (L f)) (x := 0) (by rw [harc]; exact cN)
      dθ.continuousAt
  have total := ((xl.add (xθ.const_mul (-1))).add ((exp2_id_mul dKθ).const_mul (1 / 4))).add
    ((exp2_sq_mul cNθ).const_mul (-1 / 64))
  -- the values
  have u1 : P₁ / (1 + cos (2 * h)) = 2 * c ^ 2 * sin m ^ 2 := by rw [d1, hP1]; field_simp; ring
  have u2 : P₂ / (1 - cos (2 * h)) = 2 * c ^ 2 * cos m ^ 2 := by rw [d2, hP2]; field_simp; ring
  set G := (sin h * cos h)⁻¹ with hG
  have rG : sin h * cos h * G = 1 := mul_inv_cancel₀ hg.ne'
  have v1 : P₁ * sin (2 * h) / (1 + cos (2 * h)) ^ 2 = 2 * c ^ 2 * sin m ^ 2 * (sin h ^ 2 * G) := by
    rw [d1, hP1, s2, hG]; field_simp; ring
  have v2 : P₂ * sin (2 * h) / (1 - cos (2 * h)) ^ 2 = 2 * c ^ 2 * cos m ^ 2 * (cos h ^ 2 * G) := by
    rw [d2, hP2, s2, hG]; field_simp; ring
  have t1 : 2 * h / sin (2 * h) = h * G := by rw [s2, hG]; field_simp
  have f2 : (k * cos (L 0) - s ^ 2 * cos (2 * h)) / sin (2 * h) =
      ((cos (2 * h) - p) - s ^ 2 * cos (2 * h)) * G / 2 := by rw [e1, s2, hG]; field_simp
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hzero : Exp2 (fun f => lengthF c m h f + -1 * arc p k (L f) + 1 / 4 * (f * firstTerm P₁ P₂ (arc p k (L f))) +
      -1 / 64 * (f ^ 2 * secondTerm P₁ P₂ (arc p k (L f)))) 0 0 0 := by
    obtain ⟨q, hq⟩ : ∃ q, q = cos m ^ 2 - sin m ^ 2 := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = cos h ^ 2 - sin h ^ 2 := ⟨_, rfl⟩
    have q1 : sin m ^ 2 = (1 - q) / 2 := by linarith
    have q2 : cos m ^ 2 = (1 + q) / 2 := by linarith
    have q3 : sin h ^ 2 = (1 - κ) / 2 := by linarith
    have q4 : cos h ^ 2 = (1 + κ) / 2 := by linarith
    refine (show ∀ {a b c a' b' c' : ℝ} {g : ℝ → ℝ}, Exp2 g a b c → a' = a → b' = b → c' = c → Exp2 g a' b' c' by
      rintro _ _ _ _ _ _ _ h rfl rfl rfl; exact h) total ?_ ?_ ?_
    · ring
    · simp only [Function.comp_apply, harc, firstTerm, u1, u2, i2, s2, q1, q2]
      generalize sin h * cos h = g at *
      linear_combination -(2 * h) * hs2
    · simp only [harc, secondTerm]
      simp only [u1, u2, v1, v2, t1, f2, i2, i4, hS]
      rw [s2, c2, q1, q2, q3, q4]
      generalize sin h * cos h = g at *
      linear_combination -(c ^ 4 * G * h ^ 2 * κ / 2 + c ^ 4 * G * h ^ 2 * q / 2 -
        c ^ 4 * h / 8 - c ^ 2 * G * h ^ 2 * κ / 2 - c ^ 2 * G * h ^ 2 * q / 2 +
        c ^ 2 * h * κ * q * s ^ 2 + c ^ 2 * h * s ^ 2) * rG -
        (c ^ 2 * G * h ^ 2 * κ / 2 + c ^ 2 * G * h ^ 2 * q / 2 + c ^ 2 * g * q / 2 -
          c ^ 2 * h / 2 + G * h ^ 2 * κ * s ^ 2) * hs2
  have hfin : (fun f => lengthF c m h f - thomas f (arcsin (auxSin c (m - h))) (arcsin (auxSin c (m + h))) (L f))
      =ᶠ[𝓝 0] fun f => lengthF c m h f + -1 * arc p k (L f) + 1 / 4 * (f * firstTerm P₁ P₂ (arc p k (L f))) +
        -1 / 64 * (f ^ 2 * secondTerm P₁ P₂ (arc p k (L f))) := by
    filter_upwards [dL.continuousAt.eventually hnear] with f hf
    rw [thomas_eq (by rw [hsin, hsin, hcos, hcos]; exact hf), hsin, hsin, hcos, hcos, hp1, hp2]
    ring
  refine IsLittleO.congr' ?_ hfin.symm EventuallyEq.rfl
  exact hzero.congr_left fun f => by ring

end Geodesy.Thomas
