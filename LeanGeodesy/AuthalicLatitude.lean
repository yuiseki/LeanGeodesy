import LeanGeodesy.FirstFundamentalForm
import LeanGeodesy.HEALPix.Pixel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The authalic latitude

Tiles of equal area on an ellipsoid are cut by the *authalic* latitude `β`: the latitude on the
sphere of the same total area at which as much of the surface lies between it and the equator.
With

  `q(s) = (1 - e²) (s / (1 - e² s²) + artanh (e s) / e)`,

`sin β = q (sin φ) / q 1`, and the sphere has the radius `a √(q 1 / 2)` (Snyder, *Map
Projections: A Working Manual*, 3-11 to 3-13).

* `hasDerivAt_authalicQ`: `q' = 2 (1 - e²) / (1 - e² s²)²`, which is where the formula comes from.
* `integral_areaElement`: **a zone of the ellipsoid has the area of the zone between the authalic
  latitudes on the authalic sphere.**
* `authalicLat_bijOn`, `authalicLat_strictMonoOn`: the latitude can be converted back.
* `ellipsoidArea_preimage`, `ellipsoidArea_pixel`: **HEALPix pixels cut by the authalic latitude
  have equal areas on the ellipsoid.**
* `authalic_newton_step`: the step used to convert back is Newton's method.
-/

open Real Set MeasureTheory

namespace Geodesy

namespace ReferenceEllipsoid

variable (E : ReferenceEllipsoid)

/-- Snyder's `q` as a function of `s = sin φ`; on a sphere its limit `2 s`. -/
noncomputable def authalicQ (s : ℝ) : ℝ :=
  if E.e2 = 0 then 2 * s
  else (1 - E.e2) * (s / (1 - E.e2 * s ^ 2) + artanh (√E.e2 * s) / √E.e2)

theorem one_sub_e2_sq_pos {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : 0 < 1 - E.e2 * s ^ 2 := by
  have h1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  nlinarith [E.e2_nonneg, E.e2_lt_one, sq_nonneg s]

/-- The derivative of `artanh`. -/
theorem _root_.Geodesy.hasDerivAt_artanh' {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have h : HasDerivAt (fun y => 1 / 2 * (log (1 + y) - log (1 - y))) (1 / (1 - x ^ 2)) x := by
    have a := ((hasDerivAt_id x).const_add 1).log h1.ne'
    have b := ((hasDerivAt_id x).const_sub 1).log h2.ne'
    refine ((a.sub b).const_mul (1 / 2)).congr_deriv ?_
    have : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [this]
    simp only [id]
    field_simp
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have h3 : 0 < 1 + y := by linarith [hy.1]
  have h4 : 0 < 1 - y := by linarith [hy.2]
  rw [artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩, log_div h3.ne' h4.ne']

/-- **The derivative of `q`.** -/
theorem hasDerivAt_authalicQ {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt E.authalicQ (2 * (1 - E.e2) / (1 - E.e2 * s ^ 2) ^ 2) s := by
  by_cases h0 : E.e2 = 0
  · have : E.authalicQ = fun s => 2 * s := by funext s; simp [authalicQ, h0]
    rw [this, h0]
    simpa using (hasDerivAt_id s).const_mul 2
  have hw := E.one_sub_e2_sq_pos hs
  have he : 0 < √E.e2 := sqrt_pos.2 (lt_of_le_of_ne E.e2_nonneg (Ne.symm h0))
  have hsq : √E.e2 ^ 2 = E.e2 := sq_sqrt E.e2_nonneg
  have : E.authalicQ = fun s =>
      (1 - E.e2) * (s / (1 - E.e2 * s ^ 2) + artanh (√E.e2 * s) / √E.e2) := by
    funext s; simp [authalicQ, h0]
  rw [this]
  have hx : √E.e2 * s ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one, mul_pow, hsq]
    linarith
  have d1 : HasDerivAt (fun s => 1 - E.e2 * s ^ 2) (-(E.e2 * (2 * s))) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul E.e2).const_sub 1
  have d2 := (hasDerivAt_id s).div d1 hw.ne'
  have d3 := ((hasDerivAt_artanh' hx).comp s ((hasDerivAt_id s).const_mul √E.e2)).div_const √E.e2
  refine ((d2.add d3).const_mul (1 - E.e2)).congr_deriv ?_
  rw [mul_pow, hsq]
  simp only [id]
  field_simp
  ring

theorem authalicQ_zero : E.authalicQ 0 = 0 := by simp [authalicQ]

theorem authalicQ_neg (s : ℝ) : E.authalicQ (-s) = -E.authalicQ s := by
  have h : ∀ x : ℝ, artanh (-x) = -artanh x := fun x => by
    rw [artanh, artanh, ← log_inv, ← sqrt_inv, inv_div]
    congr 2
    ring
  unfold authalicQ
  split_ifs
  · ring
  · rw [mul_neg, h]
    ring

theorem authalicQ_strictMonoOn : StrictMonoOn E.authalicQ (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (E.hasDerivAt_authalicQ hs).continuousAt.continuousWithinAt) fun s hs => ?_
  have hs' : s ∈ Icc (-1 : ℝ) 1 := interior_subset hs
  rw [(E.hasDerivAt_authalicQ hs').deriv]
  exact div_pos (mul_pos two_pos E.one_sub_e2_pos) (pow_pos (E.one_sub_e2_sq_pos hs') 2)

theorem authalicQ_one_pos : 0 < E.authalicQ 1 := by
  rw [← E.authalicQ_zero]
  exact E.authalicQ_strictMonoOn (by norm_num) (by norm_num) one_pos

/-- `z = q(s) / q(1)`, the sine of the authalic latitude, from the sine of the latitude. -/
noncomputable def authalicSin (s : ℝ) : ℝ := E.authalicQ s / E.authalicQ 1

theorem authalicSin_one : E.authalicSin 1 = 1 := div_self E.authalicQ_one_pos.ne'

theorem authalicSin_neg_one : E.authalicSin (-1) = -1 := by
  rw [authalicSin, authalicQ_neg, neg_div, div_self E.authalicQ_one_pos.ne']

theorem authalicSin_strictMonoOn : StrictMonoOn E.authalicSin (Icc (-1) 1) := fun _ hs _ ht h =>
  div_lt_div_of_pos_right (E.authalicQ_strictMonoOn hs ht h) E.authalicQ_one_pos

theorem authalicSin_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : E.authalicSin s ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rw [← E.authalicSin_neg_one]
    exact E.authalicSin_strictMonoOn.monotoneOn (by norm_num) hs hs.1
  · rw [← E.authalicSin_one]
    exact E.authalicSin_strictMonoOn.monotoneOn hs (by norm_num) hs.2

theorem hasDerivAt_authalicSin {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt E.authalicSin
      (2 * (1 - E.e2) / (1 - E.e2 * s ^ 2) ^ 2 / E.authalicQ 1) s :=
  (E.hasDerivAt_authalicQ hs).div_const _

theorem authalicSin_bijOn : BijOn E.authalicSin (Icc (-1) 1) (Icc (-1) 1) := by
  refine ⟨fun s hs => E.authalicSin_mem hs, E.authalicSin_strictMonoOn.injOn, ?_⟩
  have := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) (f := E.authalicSin)
    fun s hs => (E.hasDerivAt_authalicSin hs).continuousAt.continuousWithinAt
  rwa [E.authalicSin_neg_one, E.authalicSin_one] at this

/-- **The authalic latitude** of the geodetic latitude `φ`. -/
noncomputable def authalicLat (φ : ℝ) : ℝ := arcsin (E.authalicSin (sin φ))

theorem sin_mem (φ : ℝ) : sin φ ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_sin φ, sin_le_one φ⟩

theorem sin_authalicLat (φ : ℝ) : sin (E.authalicLat φ) = E.authalicSin (sin φ) :=
  sin_arcsin (E.authalicSin_mem (sin_mem φ)).1 (E.authalicSin_mem (sin_mem φ)).2

theorem authalicLat_equator : E.authalicLat 0 = 0 := by
  simp [authalicLat, authalicSin, authalicQ_zero]

theorem authalicLat_pole : E.authalicLat (π / 2) = π / 2 := by
  simp [authalicLat, authalicSin_one]

theorem authalicLat_neg (φ : ℝ) : E.authalicLat (-φ) = -E.authalicLat φ := by
  rw [authalicLat, sin_neg, authalicSin, authalicQ_neg, neg_div, arcsin_neg]
  rfl

/-- On a sphere the authalic latitude is the latitude. -/
theorem authalicLat_of_sphere (h : E.e2 = 0) {φ : ℝ} (hφ : φ ∈ Icc (-(π / 2)) (π / 2)) :
    E.authalicLat φ = φ := by
  rw [authalicLat, authalicSin, authalicQ, authalicQ, ite_eq_left h, ite_eq_left h, mul_one,
    mul_div_cancel_left₀ _ two_ne_zero, arcsin_sin hφ.1 hφ.2]

theorem authalicLat_bijOn :
    BijOn E.authalicLat (Icc (-(π / 2)) (π / 2)) (Icc (-(π / 2)) (π / 2)) :=
  (show BijOn arcsin (Icc (-1) 1) (Icc (-(π / 2)) (π / 2)) from
    ⟨fun x _ => arcsin_mem_Icc x, injOn_arcsin, fun y hy => ⟨sin y, sin_mem y,
      arcsin_sin hy.1 hy.2⟩⟩).comp (E.authalicSin_bijOn.comp bijOn_sin)

theorem authalicLat_strictMonoOn : StrictMonoOn E.authalicLat (Icc (-(π / 2)) (π / 2)) :=
  fun _ hs _ ht h => strictMonoOn_arcsin (E.authalicSin_mem (sin_mem _))
    (E.authalicSin_mem (sin_mem _))
    (E.authalicSin_strictMonoOn (sin_mem _) (sin_mem _) (strictMonoOn_sin hs ht h))

/-- The radius of the sphere of the same area. -/
noncomputable def authalicRadius : ℝ := E.a * √(E.authalicQ 1 / 2)

theorem authalicRadius_sq : E.authalicRadius ^ 2 = E.a ^ 2 * (E.authalicQ 1 / 2) := by
  rw [authalicRadius, mul_pow, sq_sqrt (by linarith [E.authalicQ_one_pos])]

theorem authalicRadius_of_sphere (h : E.e2 = 0) : E.authalicRadius = E.a := by
  simp [authalicRadius, authalicQ, h]

/-- `M N = a² (1 - e²) / (1 - e² sin² φ)²`. -/
theorem meridianRadius_mul_primeVertical (φ : ℝ) :
    E.meridianRadius φ * E.primeVerticalRadius φ =
      E.a ^ 2 * (1 - E.e2) / (1 - E.e2 * sin φ ^ 2) ^ 2 := by
  have hw := E.one_sub_e2_sin_sq_pos φ
  have hs := sq_sqrt hw.le
  have h0 := (sqrt_pos.2 hw).ne'
  rw [meridianRadius, primeVerticalRadius, W2, div_mul_div_comm,
    show ∀ w r : ℝ, w * r * r = w * r ^ 2 from fun w r => by ring, hs]
  ring

/-- The area element is the derivative of `R² sin β`. -/
theorem hasDerivAt_authalic_height (φ : ℝ) :
    HasDerivAt (fun φ => E.authalicRadius ^ 2 * E.authalicSin (sin φ))
      (E.meridianRadius φ * E.primeVerticalRadius φ * cos φ) φ := by
  refine (((E.hasDerivAt_authalicSin (sin_mem φ)).comp φ (hasDerivAt_sin φ)).const_mul
    (E.authalicRadius ^ 2)).congr_deriv ?_
  rw [authalicRadius_sq, meridianRadius_mul_primeVertical]
  have := E.authalicQ_one_pos.ne'
  field_simp

/-- **Equal areas of zones**, per radian of longitude: the ellipsoid between two latitudes has the
area of the authalic sphere between their authalic latitudes. -/
theorem integral_areaElement {φ₁ φ₂ : ℝ} :
    ∫ φ in φ₁..φ₂, E.meridianRadius φ * E.primeVerticalRadius φ * cos φ =
      E.authalicRadius ^ 2 * (sin (E.authalicLat φ₂) - sin (E.authalicLat φ₁)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ => E.hasDerivAt_authalic_height φ), sin_authalicLat, sin_authalicLat]
  · ring
  · refine Continuous.intervalIntegrable ?_ _ _
    simp only [meridianRadius_mul_primeVertical]
    exact (continuous_const.div (by fun_prop)
      fun φ => (pow_pos (E.one_sub_e2_sin_sq_pos φ) 2).ne').mul continuous_cos

/-- **The area of the whole ellipsoid** is that of the authalic sphere. -/
theorem two_pi_mul_integral_areaElement :
    2 * π * ∫ φ in (-(π / 2))..(π / 2), E.meridianRadius φ * E.primeVerticalRadius φ * cos φ =
      4 * π * E.authalicRadius ^ 2 := by
  rw [integral_areaElement, authalicLat_neg, authalicLat_pole, sin_neg, sin_pi_div_two]
  ring

/-- **Converting back is Newton's method.**  With `w = 1 - e² sin² φ`, this is the step taken
towards the latitude whose `q` is `Q`. -/
theorem authalic_newton_step (h0 : E.e2 ≠ 0) (Q φ : ℝ) :
    (1 - E.e2 * sin φ ^ 2) ^ 2 / (2 * cos φ) *
        (Q / (1 - E.e2) - sin φ / (1 - E.e2 * sin φ ^ 2) - artanh (√E.e2 * sin φ) / √E.e2) =
      (Q - E.authalicQ (sin φ)) / deriv (fun φ => E.authalicQ (sin φ)) φ := by
  have hd : HasDerivAt (fun φ => E.authalicQ (sin φ))
      (2 * (1 - E.e2) / (1 - E.e2 * sin φ ^ 2) ^ 2 * cos φ) φ :=
    (E.hasDerivAt_authalicQ (sin_mem φ)).comp φ (hasDerivAt_sin φ)
  rw [hd.deriv, authalicQ, ite_eq_right h0]
  have h1 := E.one_sub_e2_pos.ne'
  have h2 := (E.one_sub_e2_sin_sq_pos φ).ne'
  generalize artanh (√E.e2 * sin φ) / √E.e2 = A
  rcases eq_or_ne (cos φ) 0 with hc | hc
  · simp [hc]
  field_simp
  ring

/-! ## Pixels of equal area on the ellipsoid -/

open HEALPix

/-- The area on the ellipsoid of a set of longitudes and latitudes. -/
noncomputable def ellipsoidArea (s : Set R2) : ENNReal :=
  ∫⁻ p in s, ENNReal.ofReal (E.meridianRadius (p 1) * E.primeVerticalRadius (p 1) * cos (p 1))

/-- From longitude and geodetic latitude to longitude and `z = sin β`. -/
noncomputable def authalicArch (p : R2) : R2 := ![p 0, E.authalicSin (sin (p 1))]

/-- It is Archimedes' map after the conversion of the latitude. -/
theorem authalicArch_eq (p : R2) : E.authalicArch p = arch ![p 0, E.authalicLat (p 1)] := by
  simp [authalicArch, arch, sin_authalicLat]

/-- The authalic conversion of the latitude alone. -/
noncomputable def toAuthalic (p : R2) : R2 := ![p 0, E.authalicLat (p 1)]

theorem injOn_authalicArch : InjOn E.authalicArch Strip := by
  intro p hp q hq h
  have hp' : |p 1| < π / 2 := hp
  have hq' : |q 1| < π / 2 := hq
  rw [abs_lt] at hp' hq'
  have h0 : p 0 = q 0 := congrFun h 0
  have h1 : E.authalicSin (sin (p 1)) = E.authalicSin (sin (q 1)) := congrFun h 1
  have h2 := injOn_sin ⟨hp'.1.le, hp'.2.le⟩ ⟨hq'.1.le, hq'.2.le⟩
    (E.authalicSin_strictMonoOn.injOn (sin_mem _) (sin_mem _) h1)
  funext i
  fin_cases i
  · exact h0
  · exact h2

theorem image_authalicArch : E.authalicArch '' Strip = Cyl := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hz : arch p ∈ Cyl := image_arch ▸ mem_image_of_mem arch hp
    have hz' : |sin (p 1)| < 1 := hz
    rw [abs_lt] at hz'
    show |E.authalicSin (sin (p 1))| < 1
    rw [abs_lt]
    constructor
    · rw [← E.authalicSin_neg_one]
      exact E.authalicSin_strictMonoOn (by norm_num) (sin_mem _) hz'.1
    · rw [← E.authalicSin_one]
      exact E.authalicSin_strictMonoOn (sin_mem _) (by norm_num) hz'.2
  · intro hq
    have hq' : |q 1| < 1 := hq
    rw [abs_lt] at hq'
    obtain ⟨s, hs, e⟩ := E.authalicSin_bijOn.surjOn ⟨hq'.1.le, hq'.2.le⟩
    have h1 : s ≠ -1 := fun h => by rw [h, authalicSin_neg_one] at e; linarith
    have h2 : s ≠ 1 := fun h => by rw [h, authalicSin_one] at e; linarith
    refine ⟨![q 0, arcsin s], ?_, ?_⟩
    · show |arcsin s| < π / 2
      rw [abs_lt]
      exact ⟨neg_pi_div_two_lt_arcsin.2 (lt_of_le_of_ne hs.1 h1.symm),
        arcsin_lt_pi_div_two.2 (lt_of_le_of_ne hs.2 h2)⟩
    · funext i
      fin_cases i
      · rfl
      · show E.authalicSin (sin (arcsin s)) = q 1
        rw [sin_arcsin hs.1 hs.2, e]

theorem measurable_authalicArch : Measurable E.authalicArch := by
  have h : Continuous fun φ => E.authalicSin (sin φ) := continuous_iff_continuousAt.2 fun φ =>
    ((E.hasDerivAt_authalicSin (sin_mem φ)).comp φ (hasDerivAt_sin φ)).continuousAt
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_pi_apply 0
  · exact h.measurable.comp (measurable_pi_apply 1)

/-- **The hat-box theorem of the ellipsoid**: areas are `R²` times areas of the image. -/
theorem ellipsoidArea_eq_volume_image {s : Set R2} (hs : MeasurableSet s) (hS : s ⊆ Strip) :
    E.ellipsoidArea s = ENNReal.ofReal (E.authalicRadius ^ 2) * volume (E.authalicArch '' s) := by
  have hR : 0 < E.authalicRadius ^ 2 := by
    rw [authalicRadius_sq]
    exact mul_pos (pow_pos E.a_pos 2) (by linarith [E.authalicQ_one_pos])
  set g : ℝ → ℝ := fun φ =>
    E.meridianRadius φ * E.primeVerticalRadius φ * cos φ / E.authalicRadius ^ 2 with hg
  have hd : ∀ p : R2, HasFDerivAt E.authalicArch (mat2 1 0 0 (g (p 1))) p := fun p => by
    have h1 : HasDerivAt (fun φ => E.authalicSin (sin φ)) (g (p 1)) (p 1) := by
      refine ((E.hasDerivAt_authalic_height (p 1)).div_const (E.authalicRadius ^ 2))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ => ?_)
      exact (mul_div_cancel_left₀ _ hR.ne').symm
    refine hasFDerivAt_vec2 (F := fun q => q 0) (G := fun q => E.authalicSin (sin (q 1)))
      (a := 1) (b := 0) (c := 0) (d := g (p 1)) ?_ ?_
    · exact (hasFDerivAt_coord 0 p).congr_fderiv (by ext v; simp)
    · refine (h1.comp_hasFDerivAt p (hasFDerivAt_coord 1 p)).congr_fderiv ?_
      ext v
      simp [mul_comm]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun p _ => (hd p).hasFDerivWithinAt) (E.injOn_authalicArch.mono hS),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ellipsoidArea]
  refine setLIntegral_congr_fun hs fun p hp => ?_
  have hp' : |p 1| < π / 2 := hS hp
  rw [abs_lt] at hp'
  have hpos : 0 ≤ g (p 1) := div_nonneg (mul_nonneg (mul_pos (E.meridianRadius_pos _)
    (E.primeVerticalRadius_pos _)).le (cos_pos_of_mem_Ioo hp').le) hR.le
  simp only [det_mat2]
  rw [one_mul, mul_zero, sub_zero, abs_of_nonneg hpos, ← ENNReal.ofReal_mul hR.le, hg]
  exact congrArg _ (mul_div_cancel₀ _ hR.ne').symm

/-- A region cut by the authalic latitude has `R²` times its area in `(λ, z)`. -/
theorem ellipsoidArea_preimage {P : Set R2} (hP : MeasurableSet P) (hPC : P ⊆ Cyl) :
    E.ellipsoidArea (Strip ∩ E.authalicArch ⁻¹' P) =
      ENNReal.ofReal (E.authalicRadius ^ 2) * volume P := by
  have hS : MeasurableSet Strip := measurableSet_lt measurable_abs_z measurable_const
  rw [E.ellipsoidArea_eq_volume_image (hS.inter (E.measurable_authalicArch hP)) inter_subset_left,
    Set.image_inter_preimage, image_authalicArch, Set.inter_eq_right.2 hPC]

/-- **Tiles of equal area on the ellipsoid.**  Every HEALPix pixel of resolution `N`, cut by the
authalic latitude, has the `12 N²`-th part of the area of the ellipsoid. -/
theorem ellipsoidArea_pixel {N : ℕ} (hN : 0 < N) (x : PixelId N) :
    E.ellipsoidArea (Strip ∩ E.authalicArch ⁻¹' SPix N x) =
      ENNReal.ofReal (4 * π * E.authalicRadius ^ 2 / (12 * N ^ 2)) := by
  rw [E.ellipsoidArea_preimage (measurableSet_spix N x)
    (inter_subset_left.trans dom_subset_cyl), volume_spix hN,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

end ReferenceEllipsoid

end Geodesy
