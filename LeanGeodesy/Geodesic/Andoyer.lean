import LeanGeodesy.Geodesic.PolygonArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The formulas of Lambert and Andoyer are right to the first order in the flattening

For short computing times programs take the distance on the sphere and add one term with the flattening `f`. This
file keeps a geodesic fixed by its azimuth at the equator and its arc on the auxiliary sphere, from `m - h` to
`m + h`, and lets the flattening vary from `0`.

* `lengthF`, `lonF`, `latF`: its length divided by `a`, its difference of longitude and its geodetic latitudes, as
  functions of `f`; `length_eq_lengthF` and the lemmas after it connect them to an ellipsoid.
* `lambert_first_order`: **the formula with parametric latitudes (Lambert) differs from the length by `o (f)`.**
* `andoyer_first_order`: **the formula with geodetic latitudes (Andoyer, in the form of Boost.Geometry and Meeus)
  differs from the length by `o (f)`.**

The statements are about one geodesic shorter than half a great circle. They do not bound the error for a given
`f`, and the error is not uniform near antipodal points.
-/

namespace Geodesy.Andoyer

open Real Set Filter Topology AuxiliarySphere

/-! ## Two lemmas on derivatives at zero -/

theorem hasDerivAt_zero_of_quadratic {F : ℝ → ℝ} {d K : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), |F t - F 0 - t * d| ≤ K * t ^ 2) : HasDerivAt F d 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun t : ℝ => F t - F 0 - (t - 0) • d) =O[𝓝 0] fun t : ℝ => t ^ 2 :=
    Asymptotics.IsBigO.of_bound K (h.mono fun t ht => by
      rw [sub_zero, smul_eq_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg t)]; exact ht)
  refine h1.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two

theorem hasDerivAt_id_mul {K : ℝ → ℝ} (h : ContinuousAt K 0) : HasDerivAt (fun f => f * K f) (K 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t ≠ 0 := ht
  simp [this]

theorem abs_sqrt_one_sub {u : ℝ} (hu : u ≤ 1) : |√(1 - u) - (1 - u / 2)| ≤ u ^ 2 / 2 := by
  have h0 := sqrt_nonneg (1 - u)
  have h1 := sq_sqrt (show 0 ≤ 1 - u by linarith)
  set r := √(1 - u)
  have e : r - (1 - u / 2) = -((1 - r) ^ 2 / 2) := by nlinarith
  have e2 : u = (1 - r) * (1 + r) := by nlinarith
  rw [e, abs_neg, abs_of_nonneg (by positivity), e2, mul_pow]
  nlinarith [mul_nonneg (sq_nonneg (1 - r)) (show 0 ≤ (1 + r) ^ 2 - 1 by nlinarith)]

variable {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)

/-- The speed on the ellipsoid of flattening `f` and semi-major axis `1`. -/
noncomputable def speedF (c f σ : ℝ) : ℝ := √(1 - (2 * f - f ^ 2) * auxCos c σ ^ 2)

/-- The length of the geodesic over `a`. -/
noncomputable def lengthF (c m h f : ℝ) : ℝ := ∫ σ in (m - h)..(m + h), speedF c f σ

/-- Its difference of longitude. -/
noncomputable def lonF (c s m h f : ℝ) : ℝ := ∫ σ in (m - h)..(m + h), s * speedF c f σ / auxCos c σ ^ 2

/-- The geodetic latitude at the arc `σ`. -/
noncomputable def latF (c σ f : ℝ) : ℝ := arcsin (auxSin c σ / speedF c f σ)

include hcs hs

theorem auxCos_sq_le (σ : ℝ) : auxCos c σ ^ 2 ≤ 1 := by
  rw [(auxCos_sq hcs hs σ).1]; nlinarith [sq_nonneg (auxSin c σ)]

theorem continuous_auxCos : Continuous (auxCos c) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_auxCos hcs hs t).continuousAt

theorem continuous_speedF (f : ℝ) : Continuous (speedF c f) :=
  (continuous_const.sub (continuous_const.mul ((continuous_auxCos hcs hs).pow 2))).sqrt

/-! ## Connection with an ellipsoid -/

theorem auxSpeed_eq_speedF (E : ReferenceEllipsoid) (σ : ℝ) : auxSpeed E c σ = E.a * speedF c E.f σ := by
  have ha := E.a_pos
  rw [auxSpeed, speedF, ← sqrt_sq ha.le, ← sqrt_mul (sq_nonneg _), sqrt_sq ha.le]
  congr 1
  have : auxSin c σ ^ 2 = 1 - auxCos c σ ^ 2 := by rw [(auxCos_sq hcs hs σ).1]; ring
  rw [this, show E.b = E.a * (1 - E.f) from rfl]; ring

theorem length_eq_lengthF (E : ReferenceEllipsoid) (m h : ℝ) :
    ∫ σ in (m - h)..(m + h), auxSpeed E c σ = E.a * lengthF c m h E.f := by
  rw [lengthF, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun σ _ => auxSpeed_eq_speedF hcs hs E σ

theorem auxLon_sub_eq_lonF (E : ReferenceEllipsoid) (m h : ℝ) :
    auxLon E c s (m + h) - auxLon E c s (m - h) = lonF c s m h E.f := by
  have ha := E.a_pos
  have hi : ∀ x y, IntervalIntegrable (fun t => s * auxSpeed E c t / (E.a * auxCos c t ^ 2)) MeasureTheory.volume x y :=
    fun x y => Continuous.intervalIntegrable (by
      have h1 : Continuous (auxSpeed E c) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_auxSpeed E hcs hs t).continuousAt
      exact (continuous_const.mul h1).div (continuous_const.mul ((continuous_auxCos hcs hs).pow 2)) fun t =>
        mul_ne_zero ha.ne' (pow_ne_zero 2 (auxCos_sq hcs hs t).2.ne')) _ _
  rw [auxLon, auxLon, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _), lonF]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  have := (auxCos_sq hcs hs σ).2
  simp only [auxSpeed_eq_speedF hcs hs E]
  field_simp

theorem auxLat_eq_latF (E : ReferenceEllipsoid) (σ : ℝ) : PolygonArea.auxLat E c σ = latF c σ E.f := by
  have ha := E.a_pos
  rw [PolygonArea.auxLat, PolygonArea.auxGeodeticSin, auxSpeed_eq_speedF hcs hs E, latF,
    mul_div_mul_left _ _ ha.ne']

/-! ## Derivatives at flattening zero -/

omit hcs hs in
theorem speedF_zero (σ : ℝ) : speedF c 0 σ = 1 := by simp [speedF]

/-- An integral of the speed with a weight. -/
theorem hasDerivAt_weighted {g : ℝ → ℝ} (hg : Continuous g) (m : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt (fun f => ∫ σ in (m - h)..(m + h), g σ * speedF c f σ)
      (-∫ σ in (m - h)..(m + h), g σ * auxCos c σ ^ 2) 0 := by
  have hC := continuous_auxCos hcs hs
  have hab : m - h ≤ m + h := by linarith
  have hi : ∀ f, IntervalIntegrable (fun σ => g σ * speedF c f σ) MeasureTheory.volume (m - h) (m + h) := fun f =>
    (hg.mul (continuous_speedF hcs hs f)).intervalIntegrable _ _
  have hi2 : ∀ t : ℝ, IntervalIntegrable (fun σ => t * (g σ * auxCos c σ ^ 2)) MeasureTheory.volume (m - h) (m + h) :=
    fun t => (continuous_const.mul (hg.mul (hC.pow 2))).intervalIntegrable _ _
  refine hasDerivAt_zero_of_quadratic (K := (∫ σ in (m - h)..(m + h), |g σ|) * 5) ?_
  have hev : ∀ᶠ f : ℝ in 𝓝 0, |f| < 1 / 4 := by
    have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 / 4 by norm_num))
    exact this
  filter_upwards [hev] with f hf
  have hf' := abs_lt.mp hf
  rw [mul_neg, sub_neg_eq_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi f) (hi 0),
    ← intervalIntegral.integral_add ((hi f).sub (hi 0)) (hi2 f), mul_assoc, ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans (intervalIntegral.integral_mono_on hab ?_ ?_ ?_)
  · exact (((hi f).sub (hi 0)).add (hi2 f)).abs
  · exact (hg.abs.mul continuous_const).intervalIntegrable _ _
  intro σ _
  have hC1 := auxCos_sq_le hcs hs σ
  have hC0 := sq_nonneg (auxCos c σ)
  set C := auxCos c σ ^ 2
  have hu : (2 * f - f ^ 2) * C ≤ 1 := by nlinarith [sq_nonneg f]
  have h1 := abs_sqrt_one_sub hu
  have e : g σ * speedF c f σ - g σ * speedF c 0 σ + f * (g σ * C) =
      g σ * ((√(1 - (2 * f - f ^ 2) * C) - (1 - (2 * f - f ^ 2) * C / 2)) + f ^ 2 * C / 2) := by
    rw [speedF_zero, speedF]; ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_of_nonneg (show 0 ≤ f ^ 2 * C / 2 by positivity)]
  have h2 : ((2 * f - f ^ 2) * C) ^ 2 ≤ 9 * f ^ 2 := by
    have a1 : (2 - f) ^ 2 ≤ 9 := by nlinarith
    have a2 : C ^ 2 ≤ 1 := by nlinarith
    calc ((2 * f - f ^ 2) * C) ^ 2 = f ^ 2 * ((2 - f) ^ 2 * C ^ 2) := by ring
      _ ≤ f ^ 2 * (9 * 1) := by gcongr
      _ = 9 * f ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_left hC1 (sq_nonneg f)]

/-- `∫ cos² β`. -/
theorem integral_auxCos_sq (m h : ℝ) : ∫ σ in (m - h)..(m + h), auxCos c σ ^ 2 =
    2 * h - c ^ 2 * (h - sin h * cos h * (cos m ^ 2 - sin m ^ 2)) := by
  have e : ∀ σ, auxCos c σ ^ 2 = 1 - c ^ 2 * sin σ ^ 2 := fun σ => by
    rw [(auxCos_sq hcs hs σ).1, auxSin]; ring
  simp only [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_sin_sq, sin_add, cos_add, sin_sub, cos_sub, smul_eq_mul]
  ring

theorem hasDerivAt_lengthF (m : ℝ) {h : ℝ} (hh : 0 ≤ h) : HasDerivAt (lengthF c m h)
    (-(2 * h - c ^ 2 * (h - sin h * cos h * (cos m ^ 2 - sin m ^ 2)))) 0 := by
  have := hasDerivAt_weighted hcs hs (g := fun _ => 1) continuous_const m hh
  simp only [one_mul] at this
  rw [integral_auxCos_sq hcs hs] at this
  exact this

theorem hasDerivAt_lonF (m : ℝ) {h : ℝ} (hh : 0 ≤ h) : HasDerivAt (lonF c s m h) (-(s * (2 * h))) 0 := by
  have hC := continuous_auxCos hcs hs
  have := hasDerivAt_weighted hcs hs (g := fun σ => s / auxCos c σ ^ 2)
    (continuous_const.div (hC.pow 2) fun t => pow_ne_zero 2 (auxCos_sq hcs hs t).2.ne') m hh
  have e : ∫ σ in (m - h)..(m + h), s / auxCos c σ ^ 2 * auxCos c σ ^ 2 = s * (2 * h) := by
    rw [intervalIntegral.integral_congr (g := fun _ => s) fun σ _ =>
      div_mul_cancel₀ _ (pow_ne_zero 2 (auxCos_sq hcs hs σ).2.ne'), intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun f => ?_)
  exact intervalIntegral.integral_congr fun σ _ => by ring

/-! ## The great circle -/

/-- The longitude on the sphere. -/
theorem sphere_longitude (σ : ℝ) :
    auxCos c σ * cos (∫ t in (0 : ℝ)..σ, s / auxCos c t ^ 2) = cos σ ∧
      auxCos c σ * sin (∫ t in (0 : ℝ)..σ, s / auxCos c t ^ 2) = s * sin σ := by
  set L : ℝ → ℝ := fun σ => ∫ t in (0 : ℝ)..σ, s / auxCos c t ^ 2 with hL
  have hC := continuous_auxCos hcs hs
  have dL : ∀ σ, HasDerivAt L (s / auxCos c σ ^ 2) σ := fun σ =>
    ((continuous_const.div (hC.pow 2) fun t => pow_ne_zero 2 (auxCos_sq hcs hs t).2.ne').integral_hasStrictDerivAt
      0 σ).hasDerivAt
  have e : ∀ σ, auxCos c σ ^ 2 = cos σ ^ 2 + s ^ 2 * sin σ ^ 2 := fun σ => by
    rw [(auxCos_sq hcs hs σ).1, auxSin]; linear_combination -(sin_sq_add_cos_sq σ) - sin σ ^ 2 * hcs
  have dC := fun σ => hasDerivAt_auxCos hcs hs σ
  have du : ∀ σ, HasDerivAt (fun σ => (cos σ * cos (L σ) + s * sin σ * sin (L σ)) / auxCos c σ) 0 σ := fun σ => by
    have h0 := (auxCos_sq hcs hs σ).2
    refine ((((hasDerivAt_cos σ).mul (dL σ).cos).add (((hasDerivAt_sin σ).const_mul s).mul (dL σ).sin)).div
      (dC σ) h0.ne').congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, auxSin]
    rw [div_eq_zero_iff]; left
    field_simp
    have e1 := e σ
    have e2 := sin_sq_add_cos_sq σ
    have e3 : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [e1, e3]
    linear_combination (s * cos σ * sin (L σ) - s ^ 2 * sin σ * cos (L σ)) * e2
  have dv : ∀ σ, HasDerivAt (fun σ => (s * sin σ * cos (L σ) - cos σ * sin (L σ)) / auxCos c σ) 0 σ := fun σ => by
    have h0 := (auxCos_sq hcs hs σ).2
    refine ((((((hasDerivAt_sin σ).const_mul s).mul (dL σ).cos).sub ((hasDerivAt_cos σ).mul (dL σ).sin))).div
      (dC σ) h0.ne').congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, auxSin]
    rw [div_eq_zero_iff]; left
    field_simp
    have e1 := e σ
    have e2 := sin_sq_add_cos_sq σ
    have e3 : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [e1, e3]
    linear_combination (s * cos σ * cos (L σ) + s ^ 2 * sin σ * sin (L σ)) * e2
  have hL0 : L 0 = 0 := intervalIntegral.integral_same
  have hC0 : auxCos c 0 = 1 := by simp [auxCos, auxSin]
  have hu := is_const_of_deriv_eq_zero (fun σ => (du σ).differentiableAt) (fun σ => (du σ).deriv) σ 0
  have hv := is_const_of_deriv_eq_zero (fun σ => (dv σ).differentiableAt) (fun σ => (dv σ).deriv) σ 0
  have h0 := (auxCos_sq hcs hs σ).2
  simp only [hL0, hC0, cos_zero, sin_zero, mul_zero, mul_one, add_zero, sub_zero, div_one] at hu hv
  rw [div_eq_one_iff_eq h0.ne'] at hu
  rw [div_eq_zero_iff, or_iff_left h0.ne'] at hv
  have h2 := sin_sq_add_cos_sq (L σ)
  constructor
  · rw [← hu]; linear_combination cos σ * h2 + sin (L σ) * hv
  · rw [← hu]; linear_combination s * sin σ * h2 - cos (L σ) * hv

/-- The law of cosines and the law of sines for the ends of the arc. -/
theorem sphere_ends (m h : ℝ) :
    auxCos c (m - h) * auxCos c (m + h) * cos (lonF c s m h 0) =
        cos (2 * h) - auxSin c (m - h) * auxSin c (m + h) ∧
      auxCos c (m - h) * auxCos c (m + h) * sin (lonF c s m h 0) = s * sin (2 * h) := by
  have hC := continuous_auxCos hcs hs
  have hi : ∀ x y, IntervalIntegrable (fun t => s / auxCos c t ^ 2) MeasureTheory.volume x y := fun x y =>
    (continuous_const.div (hC.pow 2) fun t => pow_ne_zero 2 (auxCos_sq hcs hs t).2.ne').intervalIntegrable _ _
  have e : lonF c s m h 0 = (∫ t in (0 : ℝ)..(m + h), s / auxCos c t ^ 2) - ∫ t in (0 : ℝ)..(m - h), s / auxCos c t ^ 2 := by
    rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _), lonF]
    simp only [speedF_zero, mul_one]
  obtain ⟨a1, a2⟩ := sphere_longitude hcs hs (m + h)
  obtain ⟨b1, b2⟩ := sphere_longitude hcs hs (m - h)
  rw [e]
  have hd : 2 * h = (m + h) - (m - h) := by ring
  generalize (∫ t in (0 : ℝ)..(m + h), s / auxCos c t ^ 2) = A at *
  generalize (∫ t in (0 : ℝ)..(m - h), s / auxCos c t ^ 2) = B at *
  rw [hd, cos_sub A B, sin_sub A B, cos_sub (m + h), sin_sub (m + h), auxSin, auxSin]
  constructor
  · rw [show auxCos c (m - h) * auxCos c (m + h) * (cos A * cos B + sin A * sin B) =
      (auxCos c (m + h) * cos A) * (auxCos c (m - h) * cos B) +
        (auxCos c (m + h) * sin A) * (auxCos c (m - h) * sin B) by ring, a1, a2, b1, b2]
    linear_combination sin (m + h) * sin (m - h) * hcs
  · rw [show auxCos c (m - h) * auxCos c (m + h) * (sin A * cos B - cos A * sin B) =
      (auxCos c (m + h) * sin A) * (auxCos c (m - h) * cos B) -
        (auxCos c (m + h) * cos A) * (auxCos c (m - h) * sin B) by ring, a1, a2, b1, b2]
    ring

/-! ## The two formulas -/

omit hcs hs in
/-- The central angle on the sphere. -/
noncomputable def sphereArc (φ₁ φ₂ L : ℝ) : ℝ := arccos (sin φ₁ * sin φ₂ + cos φ₁ * cos φ₂ * cos L)

omit hcs hs in
/-- Lambert's formula, over `a`, for parametric latitudes. -/
noncomputable def lambert (f β₁ β₂ L : ℝ) : ℝ :=
  sphereArc β₁ β₂ L - f / 2 * ((sphereArc β₁ β₂ L - sin (sphereArc β₁ β₂ L)) *
      (sin ((β₁ + β₂) / 2) * cos ((β₁ - β₂) / 2) / cos (sphereArc β₁ β₂ L / 2)) ^ 2 +
    (sphereArc β₁ β₂ L + sin (sphereArc β₁ β₂ L)) *
      (cos ((β₁ + β₂) / 2) * sin ((β₁ - β₂) / 2) / sin (sphereArc β₁ β₂ L / 2)) ^ 2)

omit hcs hs in
/-- Andoyer's formula, over `a`, for geodetic latitudes, as programs write it: `ω` is half of the central
angle. -/
noncomputable def andoyer (f φ₁ φ₂ L : ℝ) : ℝ :=
  let ω := sphereArc φ₁ φ₂ L / 2
  let r := 3 * (sin ω * cos ω) / ω
  2 * ω * (1 + f * ((r - 1) / (2 * cos ω ^ 2)) * (sin ((φ₁ + φ₂) / 2) ^ 2 * cos ((φ₁ - φ₂) / 2) ^ 2) -
    f * ((r + 1) / (2 * sin ω ^ 2)) * (cos ((φ₁ + φ₂) / 2) ^ 2 * sin ((φ₁ - φ₂) / 2) ^ 2))

omit hcs hs in
theorem half_sum (x y : ℝ) : sin ((x + y) / 2) * cos ((x - y) / 2) = (sin x + sin y) / 2 ∧
    cos ((x + y) / 2) * sin ((x - y) / 2) = (sin x - sin y) / 2 := by
  have hx : sin x = sin ((x + y) / 2 + (x - y) / 2) := by ring_nf
  have hy : sin y = sin ((x + y) / 2 - (x - y) / 2) := by ring_nf
  rw [hx, hy, sin_add, sin_sub]
  constructor <;> ring

omit hcs hs in
theorem lambert_eq (f β₁ β₂ L : ℝ) : lambert f β₁ β₂ L = sphereArc β₁ β₂ L - f *
    (((sphereArc β₁ β₂ L - sin (sphereArc β₁ β₂ L)) * ((sin β₁ + sin β₂) / 2 / cos (sphereArc β₁ β₂ L / 2)) ^ 2 +
      (sphereArc β₁ β₂ L + sin (sphereArc β₁ β₂ L)) * ((sin β₁ - sin β₂) / 2 / sin (sphereArc β₁ β₂ L / 2)) ^ 2) / 2) := by
  rw [lambert, (half_sum β₁ β₂).1, (half_sum β₁ β₂).2]; ring

omit hcs hs in
theorem andoyer_eq {f φ₁ φ₂ L : ℝ} (h : sphereArc φ₁ φ₂ L ≠ 0) :
    andoyer f φ₁ φ₂ L = sphereArc φ₁ φ₂ L + f *
    (((3 * sin (sphereArc φ₁ φ₂ L) - sphereArc φ₁ φ₂ L) *
        ((sin φ₁ + sin φ₂) / 2 / cos (sphereArc φ₁ φ₂ L / 2)) ^ 2 -
      (3 * sin (sphereArc φ₁ φ₂ L) + sphereArc φ₁ φ₂ L) *
        ((sin φ₁ - sin φ₂) / 2 / sin (sphereArc φ₁ φ₂ L / 2)) ^ 2) / 2) := by
  have h2 : sin (sphereArc φ₁ φ₂ L) = 2 * sin (sphereArc φ₁ φ₂ L / 2) * cos (sphereArc φ₁ φ₂ L / 2) := by
    rw [← sin_two_mul]; ring_nf
  rw [andoyer, h2, ← (half_sum φ₁ φ₂).1, ← (half_sum φ₁ φ₂).2]
  generalize sphereArc φ₁ φ₂ L = σ at *
  simp only [div_pow, mul_pow]
  field_simp
  ring

/-! ## First order -/

omit hcs hs in
/-- The derivative of the central angle from that of its cosine. -/
theorem hasDerivAt_arccos_of {U : ℝ → ℝ} {U' D : ℝ} (hD : D ∈ Ioo 0 π) (h0 : U 0 = cos D) (hU : HasDerivAt U U' 0) :
    HasDerivAt (fun f => arccos (U f)) (-(U' / sin D)) 0 := by
  have hs := sin_pos_of_mem_Ioo hD
  have h2 := sin_sq_add_cos_sq D
  have hn1 : U 0 ≠ -1 := by rw [h0]; nlinarith
  have h1 : U 0 ≠ 1 := by rw [h0]; intro h; rw [h] at h2; nlinarith
  refine ((hasDerivAt_arccos hn1 h1).comp (0 : ℝ) hU).congr_deriv ?_
  rw [h0, show 1 - cos D ^ 2 = sin D ^ 2 by linarith, sqrt_sq hs.le]
  ring

include hcs hs

omit hcs hs in
theorem lengthF_zero (m h : ℝ) : lengthF c m h 0 = 2 * h := by
  simp only [lengthF, speedF_zero]
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Lambert's formula is right to the first order in the flattening.** -/
theorem lambert_first_order (m : ℝ) {h : ℝ} (hh : h ∈ Ioo 0 (π / 2)) :
    (fun f => lengthF c m h f - lambert f (arcsin (auxSin c (m - h))) (arcsin (auxSin c (m + h)))
      (lonF c s m h f)) =o[𝓝 0] fun f : ℝ => f := by
  obtain ⟨h0, h1⟩ := hh
  have hD : 2 * h ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have hsD := sin_pos_of_mem_Ioo hD
  have hsh : 0 < sin h := sin_pos_of_mem_Ioo ⟨h0, by linarith⟩
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hm : ∀ σ, auxSin c σ ∈ Icc (-1 : ℝ) 1 := fun σ => by
    have := (auxCos_sq hcs hs σ)
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (auxCos c σ)]))
  have hsin : ∀ σ, sin (arcsin (auxSin c σ)) = auxSin c σ := fun σ => sin_arcsin (hm σ).1 (hm σ).2
  have hcos : ∀ σ, cos (arcsin (auxSin c σ)) = auxCos c σ := fun σ => cos_arcsin _
  obtain ⟨e1, e2⟩ := sphere_ends hcs hs m h
  have dL := hasDerivAt_lonF hcs hs m h0.le
  set G : ℝ → ℝ := fun f => sphereArc (arcsin (auxSin c (m - h))) (arcsin (auxSin c (m + h))) (lonF c s m h f) with hG
  have hU0 : auxSin c (m - h) * auxSin c (m + h) + auxCos c (m - h) * auxCos c (m + h) * cos (lonF c s m h 0) =
      cos (2 * h) := by rw [e1]; ring
  have hG0 : G 0 = 2 * h := by
    simp only [hG, sphereArc, hsin, hcos]; rw [hU0, arccos_cos hD.1.le hD.2.le]
  have dG : HasDerivAt G (-(s ^ 2 * (2 * h))) 0 := by
    have := hasDerivAt_arccos_of (U := fun f => auxSin c (m - h) * auxSin c (m + h) +
      auxCos c (m - h) * auxCos c (m + h) * cos (lonF c s m h f)) hD hU0
      ((dL.cos.const_mul (auxCos c (m - h) * auxCos c (m + h))).const_add _)
    simp only [hG, sphereArc, hsin, hcos]
    refine this.congr_deriv ?_
    rw [show auxCos c (m - h) * auxCos c (m + h) * (-sin (lonF c s m h 0) * -(s * (2 * h))) =
      (auxCos c (m - h) * auxCos c (m + h) * sin (lonF c s m h 0)) * (s * (2 * h)) by ring, e2]
    field_simp
  have hGc : ContinuousAt G 0 := dG.continuousAt
  have hc2 : cos (G 0 / 2) ≠ 0 := by rw [hG0, mul_div_cancel_left₀ _ two_ne_zero]; exact hch.ne'
  have hs2 : sin (G 0 / 2) ≠ 0 := by rw [hG0, mul_div_cancel_left₀ _ two_ne_zero]; exact hsh.ne'
  set K : ℝ → ℝ := fun f => ((G f - sin (G f)) * ((auxSin c (m - h) + auxSin c (m + h)) / 2 / cos (G f / 2)) ^ 2 +
      (G f + sin (G f)) * ((auxSin c (m - h) - auxSin c (m + h)) / 2 / sin (G f / 2)) ^ 2) / 2 with hK
  have hKc : ContinuousAt K 0 := by
    have a1 : ContinuousAt (fun f => sin (G f)) 0 := continuous_sin.continuousAt.comp hGc
    have a2 : ContinuousAt (fun f => cos (G f / 2)) 0 := continuous_cos.continuousAt.comp (hGc.div_const 2)
    have a3 : ContinuousAt (fun f => sin (G f / 2)) 0 := continuous_sin.continuousAt.comp (hGc.div_const 2)
    exact (((hGc.sub a1).mul ((continuousAt_const.div a2 hc2).pow 2)).add
      ((hGc.add a1).mul ((continuousAt_const.div a3 hs2).pow 2))).div_const 2
  have hfun : (fun f => lengthF c m h f - lambert f (arcsin (auxSin c (m - h))) (arcsin (auxSin c (m + h)))
      (lonF c s m h f)) = fun f => lengthF c m h f - (G f - f * K f) := by
    funext f; rw [lambert_eq, hsin, hsin]
  have hd := (hasDerivAt_lengthF hcs hs m h0.le).sub (dG.sub (hasDerivAt_id_mul hKc))
  have hK0 : K 0 = c ^ 2 * (h * (sin m ^ 2 + cos m ^ 2) + sin h * cos h * (cos m ^ 2 - sin m ^ 2)) := by
    simp only [hK, hG0, mul_div_cancel_left₀ h (two_ne_zero' ℝ), auxSin, sin_add, sin_sub, sin_two_mul]
    field_simp
    ring
  rw [hK0, sin_sq_add_cos_sq, mul_one] at hd
  have hz := hasDerivAt_iff_isLittleO.mp hd
  rw [hfun]
  refine hz.congr_left (fun f => ?_) |>.congr_right fun f => sub_zero f
  simp only [Pi.sub_apply, lengthF_zero, hG0, zero_mul, smul_eq_mul, sub_zero]
  linear_combination (-(2 * h * f)) * hcs

/-- **Andoyer's formula is right to the first order in the flattening.** -/
theorem andoyer_first_order (m : ℝ) {h : ℝ} (hh : h ∈ Ioo 0 (π / 2)) :
    (fun f => lengthF c m h f - andoyer f (latF c (m - h) f) (latF c (m + h) f) (lonF c s m h f)) =o[𝓝 0]
      fun f : ℝ => f := by
  obtain ⟨h0, h1⟩ := hh
  have hD : 2 * h ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have hsD := sin_pos_of_mem_Ioo hD
  have hsh : 0 < sin h := sin_pos_of_mem_Ioo ⟨h0, by linarith⟩
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hS2 : ∀ σ, auxSin c σ ^ 2 = 1 - auxCos c σ ^ 2 := fun σ => by rw [(auxCos_sq hcs hs σ).1]; ring
  -- the speed at one arc
  have dR : ∀ σ, HasDerivAt (fun f => speedF c f σ) (-auxCos c σ ^ 2) 0 := fun σ => by
    have hp : HasDerivAt (fun f : ℝ => 1 - (2 * f - f ^ 2) * auxCos c σ ^ 2) (-(2 * auxCos c σ ^ 2)) 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (0 : ℝ))).mul_const
        (auxCos c σ ^ 2)).const_sub 1).congr_deriv ?_
      norm_num
    refine (hp.sqrt (by norm_num)).congr_deriv ?_
    norm_num
    ring
  have hRpos : ∀ σ, ∀ f ∈ Ioo (-1 / 4 : ℝ) (1 / 4), 0 < speedF c f σ ∧
      speedF c f σ ^ 2 = auxSin c σ ^ 2 + (1 - f) ^ 2 * auxCos c σ ^ 2 := fun σ f hf => by
    have hC := (auxCos_sq hcs hs σ).2
    have hp : 0 < auxSin c σ ^ 2 + (1 - f) ^ 2 * auxCos c σ ^ 2 := by
      have : 0 < 1 - f := by linarith [hf.2]
      positivity
    have e : 1 - (2 * f - f ^ 2) * auxCos c σ ^ 2 = auxSin c σ ^ 2 + (1 - f) ^ 2 * auxCos c σ ^ 2 := by
      rw [hS2]; ring
    rw [speedF, e]
    exact ⟨sqrt_pos.mpr hp, sq_sqrt hp.le⟩
  have hsin : ∀ σ, ∀ f ∈ Ioo (-1 / 4 : ℝ) (1 / 4), sin (latF c σ f) = auxSin c σ / speedF c f σ := fun σ f hf => by
    obtain ⟨r1, r2⟩ := hRpos σ f hf
    have : |auxSin c σ / speedF c f σ| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, div_pow, div_le_one (by positivity), r2]
      have := mul_nonneg (sq_nonneg (1 - f)) (sq_nonneg (auxCos c σ)); linarith
    exact sin_arcsin (abs_le.mp this).1 (abs_le.mp this).2
  have hcos : ∀ σ, ∀ f ∈ Ioo (-1 / 4 : ℝ) (1 / 4), cos (latF c σ f) = (1 - f) * auxCos c σ / speedF c f σ :=
    fun σ f hf => by
      obtain ⟨r1, r2⟩ := hRpos σ f hf
      have hC := (auxCos_sq hcs hs σ).2
      have hf1 : 0 < 1 - f := by linarith [hf.2]
      rw [latF, cos_arcsin, show 1 - (auxSin c σ / speedF c f σ) ^ 2 = ((1 - f) * auxCos c σ / speedF c f σ) ^ 2 by
        rw [div_pow, div_pow]; field_simp; rw [r2]; ring, sqrt_sq (by positivity)]
  have hnear : ∀ᶠ f : ℝ in 𝓝 0, f ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hmem0 : (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
  obtain ⟨e1, e2⟩ := sphere_ends hcs hs m h
  have dL := hasDerivAt_lonF hcs hs m h0.le
  -- the central angle of the geodetic latitudes
  set U : ℝ → ℝ := fun f => auxSin c (m - h) / speedF c f (m - h) * (auxSin c (m + h) / speedF c f (m + h)) +
    (1 - f) * auxCos c (m - h) / speedF c f (m - h) * ((1 - f) * auxCos c (m + h) / speedF c f (m + h)) *
      cos (lonF c s m h f) with hU
  have hU0 : U 0 = cos (2 * h) := by
    simp only [hU, speedF_zero, div_one, sub_zero, one_mul]; rw [e1]; ring
  have dU : HasDerivAt U (-(4 * c ^ 2 * (sin h * cos h) ^ 2 * (cos m ^ 2 - sin m ^ 2)) +
      s ^ 2 * (2 * h) * sin (2 * h)) 0 := by
    have hr : ∀ σ, speedF c 0 σ ≠ 0 := fun σ => by rw [speedF_zero]; exact one_ne_zero
    have a := fun σ => (hasDerivAt_const (0 : ℝ) (auxSin c σ)).div (dR σ) (hr σ)
    have b := fun σ => (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (auxCos c σ)).div (dR σ) (hr σ)
    refine (((a (m - h)).mul (a (m + h))).add (((b (m - h)).mul (b (m + h))).mul dL.cos)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply, speedF_zero, id, sub_zero, one_mul, div_one, one_pow, mul_one,
      zero_sub]
    have t1 : sin (2 * h) = 2 * sin h * cos h := sin_two_mul h
    have t2 : cos (2 * h) = 2 * cos h ^ 2 - 1 := cos_two_mul h
    have t3 := sin_sq_add_cos_sq h
    have hA := hS2 (m - h)
    have hB := hS2 (m + h)
    have g : ∀ P Q : ℝ, auxSin c (m - h) * auxSin c (m + h) * (auxCos c (m - h) ^ 2 + auxCos c (m + h) ^ 2) +
        auxCos c (m - h) * auxCos c (m + h) * cos (lonF c s m h 0) *
          (auxCos c (m - h) ^ 2 + auxCos c (m + h) ^ 2 - 2) +
        (auxCos c (m - h) * auxCos c (m + h) * sin (lonF c s m h 0)) * (s * (2 * h)) =
        -(4 * c ^ 2 * (sin h * cos h) ^ 2 * (cos m ^ 2 - sin m ^ 2)) + s ^ 2 * (2 * h) * sin (2 * h) := fun _ _ => by
      rw [e1, e2, show auxCos c (m - h) ^ 2 = 1 - auxSin c (m - h) ^ 2 by linarith,
        show auxCos c (m + h) ^ 2 = 1 - auxSin c (m + h) ^ 2 by linarith]
      have hk : ∀ A B : ℝ, A * B * (1 - A ^ 2 + (1 - B ^ 2)) + (cos (2 * h) - A * B) * (1 - A ^ 2 + (1 - B ^ 2) - 2) =
        2 * (A * B) - cos (2 * h) * (A ^ 2 + B ^ 2) := fun A B => by ring
      rw [hk, t2, auxSin, auxSin, sin_sub, sin_add]
      have t4 : sin h ^ 2 = 1 - cos h ^ 2 := by linarith
      ring_nf
      simp only [t4]
      ring
    rw [← g 0 0]; ring
  set G : ℝ → ℝ := fun f => arccos (U f) with hG
  have hG0 : G 0 = 2 * h := by simp only [hG, hU0]; exact arccos_cos hD.1.le hD.2.le
  have dG : HasDerivAt G (2 * c ^ 2 * (sin h * cos h) * (cos m ^ 2 - sin m ^ 2) - s ^ 2 * (2 * h)) 0 := by
    refine (hasDerivAt_arccos_of hD hU0 dU).congr_deriv ?_
    rw [sin_two_mul]; field_simp; ring
  have hGc : ContinuousAt G 0 := dG.continuousAt
  have hc2 : cos (G 0 / 2) ≠ 0 := by rw [hG0, mul_div_cancel_left₀ _ two_ne_zero]; exact hch.ne'
  have hs2 : sin (G 0 / 2) ≠ 0 := by rw [hG0, mul_div_cancel_left₀ _ two_ne_zero]; exact hsh.ne'
  set K : ℝ → ℝ := fun f => ((3 * sin (G f) - G f) *
      ((auxSin c (m - h) / speedF c f (m - h) + auxSin c (m + h) / speedF c f (m + h)) / 2 / cos (G f / 2)) ^ 2 -
      (3 * sin (G f) + G f) *
      ((auxSin c (m - h) / speedF c f (m - h) - auxSin c (m + h) / speedF c f (m + h)) / 2 / sin (G f / 2)) ^ 2) / 2
    with hK
  have hKc : ContinuousAt K 0 := by
    have a0 : ContinuousAt (fun f => 3 * sin (G f)) 0 :=
      continuousAt_const.mul (continuous_sin.continuousAt.comp hGc)
    have a2 : ContinuousAt (fun f => cos (G f / 2)) 0 := continuous_cos.continuousAt.comp (hGc.div_const 2)
    have a3 : ContinuousAt (fun f => sin (G f / 2)) 0 := continuous_sin.continuousAt.comp (hGc.div_const 2)
    have q : ∀ σ, ContinuousAt (fun f => auxSin c σ / speedF c f σ) 0 := fun σ =>
      continuousAt_const.div (dR σ).continuousAt (by rw [speedF_zero]; exact one_ne_zero)
    exact (((a0.sub hGc).mul (((((q _).add (q _)).div_const 2).div a2 hc2).pow 2)).sub
      ((a0.add hGc).mul (((((q _).sub (q _)).div_const 2).div a3 hs2).pow 2))).div_const 2
  have hfun : (fun f => lengthF c m h f - andoyer f (latF c (m - h) f) (latF c (m + h) f) (lonF c s m h f)) =ᶠ[𝓝 0]
      fun f => lengthF c m h f - (G f + f * K f) := by
    have hpos : ∀ᶠ f in 𝓝 0, G f ≠ 0 := hGc.eventually_ne (by rw [hG0]; linarith)
    filter_upwards [hnear, hpos] with f hf hp
    have e : sphereArc (latF c (m - h) f) (latF c (m + h) f) (lonF c s m h f) = G f := by
      simp only [sphereArc, hsin _ f hf, hcos _ f hf, hG, hU]
    rw [andoyer_eq (by rw [e]; exact hp), e, hsin _ f hf, hsin _ f hf]
  have hd := (hasDerivAt_lengthF hcs hs m h0.le).sub (dG.add (hasDerivAt_id_mul hKc))
  have hK0 : K 0 = -(c ^ 2 * (h * (sin m ^ 2 + cos m ^ 2) + 3 * (sin h * cos h) * (cos m ^ 2 - sin m ^ 2))) := by
    simp only [hK, hG0, mul_div_cancel_left₀ h (two_ne_zero' ℝ), auxSin, sin_add, sin_sub, sin_two_mul, speedF_zero,
      div_one]
    field_simp
    ring
  rw [hK0, sin_sq_add_cos_sq, mul_one] at hd
  have hz := hasDerivAt_iff_isLittleO.mp hd
  refine Asymptotics.IsLittleO.congr' ?_ hfun.symm (EventuallyEq.refl _ _)
  refine hz.congr_left (fun f => ?_) |>.congr_right fun f => sub_zero f
  simp only [Pi.sub_apply, Pi.add_apply, lengthF_zero, hG0, zero_mul, smul_eq_mul, sub_zero, add_zero]
  linear_combination (-(2 * h * f)) * hcs

end Geodesy.Andoyer
