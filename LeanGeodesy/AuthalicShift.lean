import LeanGeodesy.AuthalicLatitude
import LeanGeodesy.WGS84
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# How far the authalic latitude is from the geodetic one

* `authalicSin_le`: the authalic latitude is never farther from the equator than the geodetic one.
* `sub_authalicSin_le`: with `s = sin φ`, the sines differ by at most `K s (1 - s²)`, where
  `K = (4/3) e² / ((1 - e²)² q 1)`.
* `authalicLat_shift`: **so the latitudes differ by an angle `δ ≥ 0` with
  `sin (δ / 2) ≤ K / 4`**, for every ellipsoid.
* `authalicLat_shift_earth`: for `e² ≤ 0.0067`, as on WGS84 and GRS80, `δ` is below `0.0023`
  radians, about `0.13` degrees or `15` km.  Tiles cut by the wrong latitude are off by up to that.
-/

namespace Geodesy.ReferenceEllipsoid

open Real Set

variable (E : ReferenceEllipsoid)

/-- The slope of `q`. -/
noncomputable def qSlope (s : ℝ) : ℝ := 2 * (1 - E.e2) / (1 - E.e2 * s ^ 2) ^ 2

theorem hasDerivAt_qSlope {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt E.qSlope (8 * (1 - E.e2) * E.e2 * s / (1 - E.e2 * s ^ 2) ^ 3) s := by
  have h := E.one_sub_e2_sq_pos hs
  have h1 : HasDerivAt (fun s : ℝ => 1 - E.e2 * s ^ 2) (-(E.e2 * (2 * s))) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul E.e2).const_sub 1
  have h2 := ((h1.pow 2).inv (pow_ne_zero 2 h.ne')).const_mul (2 * (1 - E.e2))
  have h3 : E.qSlope = fun s => 2 * (1 - E.e2) * ((fun s : ℝ => 1 - E.e2 * s ^ 2) ^ 2)⁻¹ s := by
    funext s; simp [qSlope, div_eq_mul_inv]
  rw [h3]
  convert h2 using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- A function that is zero at `0` and `1` and bends down is not negative between. -/
theorem nonneg_of_bend {f f' f'' : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s) (hn : ∀ s ∈ Icc (0 : ℝ) 1, f'' s ≤ 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ f s := by
  have hanti : AntitoneOn f' (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun x hx => (hf' x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · exact fun x hx => by rw [(hf' x (interior_subset hx)).deriv]; exact hn x (interior_subset hx)
  have hc : ConcaveOn ℝ (Icc 0 1) f := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
    · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      rw [(hf x (interior_subset hx)).deriv, (hf y (interior_subset hy)).deriv]
      exact hanti (interior_subset hx) (interior_subset hy) hxy
  have := hc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs.1 (by ring)
  simpa [h0, h1] using this

/-- **The authalic latitude is not farther from the equator.** -/
theorem authalicSin_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : E.authalicSin s ≤ s := by
  have hq := E.authalicQ_one_pos
  have h := nonneg_of_bend (f := fun s => s * E.authalicQ 1 - E.authalicQ s)
    (f' := fun s => E.authalicQ 1 - E.qSlope s)
    (f'' := fun s => -(8 * (1 - E.e2) * E.e2 * s / (1 - E.e2 * s ^ 2) ^ 3))
    (by simp [E.authalicQ_zero]) (by simp)
    (fun x hx => by
      have := (E.hasDerivAt_authalicQ (s := x) ⟨by linarith [hx.1], hx.2⟩)
      simpa [qSlope] using ((hasDerivAt_id x).mul_const (E.authalicQ 1)).fun_sub this)
    (fun x hx => (E.hasDerivAt_qSlope ⟨by linarith [hx.1], hx.2⟩).const_sub _)
    (fun x hx => by
      have h1 := E.one_sub_e2_sq_pos (s := x) ⟨by linarith [hx.1], hx.2⟩
      have h2 := E.e2_nonneg
      have h3 := E.e2_lt_one
      have h4 : 0 ≤ 1 - E.e2 := by linarith
      have := hx.1
      have : 0 ≤ 8 * (1 - E.e2) * E.e2 * x / (1 - E.e2 * x ^ 2) ^ 3 := by positivity
      linarith) hs
  rw [authalicSin, div_le_iff₀ hq]
  linarith

/-- The size of the shift. -/
noncomputable def shiftSize : ℝ := 4 / 3 * E.e2 / ((1 - E.e2) ^ 2 * E.authalicQ 1)

/-- **The sines differ by at most `K s (1 - s²)`.** -/
theorem sub_authalicSin_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s - E.authalicSin s ≤ E.shiftSize * (s * (1 - s ^ 2)) := by
  have hq := E.authalicQ_one_pos
  have h2 := E.e2_nonneg
  have h4 : 0 < 1 - E.e2 := by linarith [E.e2_lt_one]
  set c : ℝ := 4 / 3 * E.e2 / (1 - E.e2) ^ 2 with hc
  have h := nonneg_of_bend (f := fun s => E.authalicQ s - s * E.authalicQ 1 + c * (s - s ^ 3))
    (f' := fun s => E.qSlope s - E.authalicQ 1 + c * (1 - 3 * s ^ 2))
    (f'' := fun s => 8 * (1 - E.e2) * E.e2 * s / (1 - E.e2 * s ^ 2) ^ 3 - c * (6 * s))
    (by simp [E.authalicQ_zero]) (by simp)
    (fun x hx => by
      have a := (E.hasDerivAt_authalicQ (s := x) ⟨by linarith [hx.1], hx.2⟩)
      have b := (hasDerivAt_id x).mul_const (E.authalicQ 1)
      have d := ((hasDerivAt_id x).fun_sub (hasDerivAt_pow 3 x)).const_mul c
      simpa [qSlope] using (a.fun_sub b).fun_add d)
    (fun x hx => by
      have a := (E.hasDerivAt_qSlope (s := x) ⟨by linarith [hx.1], hx.2⟩).sub_const (E.authalicQ 1)
      have b := (((hasDerivAt_pow 2 x).const_mul 3).const_sub 1).const_mul c
      convert a.add b using 1
      push_cast; ring)
    (fun x hx => by
      have h1 : 1 - E.e2 ≤ 1 - E.e2 * x ^ 2 := by
        have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        nlinarith
      have h5 : (1 - E.e2) ^ 3 ≤ (1 - E.e2 * x ^ 2) ^ 3 := pow_le_pow_left₀ h4.le h1 3
      have h6 : 0 ≤ 8 * (1 - E.e2) * E.e2 * x := by have := hx.1; positivity
      have h7 : 8 * (1 - E.e2) * E.e2 * x / (1 - E.e2 * x ^ 2) ^ 3 ≤
          8 * (1 - E.e2) * E.e2 * x / (1 - E.e2) ^ 3 :=
        div_le_div_of_nonneg_left h6 (by positivity) h5
      have h8 : 8 * (1 - E.e2) * E.e2 * x / (1 - E.e2) ^ 3 = c * (6 * x) := by
        rw [hc]; field_simp; ring
      linarith) hs
  have e : E.shiftSize = c / E.authalicQ 1 := by rw [shiftSize, hc, div_div]
  rw [authalicSin, e]
  have h9 : s - E.authalicQ s / E.authalicQ 1 =
      (s * E.authalicQ 1 - E.authalicQ s) / E.authalicQ 1 := by field_simp
  rw [h9, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hq.le
  nlinarith

/-- **The two latitudes differ by an angle whose half has a sine of at most `K / 4`.** -/
theorem authalicLat_shift {φ : ℝ} (hφ : φ ∈ Ico 0 (π / 2)) :
    0 ≤ φ - E.authalicLat φ ∧ sin ((φ - E.authalicLat φ) / 2) ≤ E.shiftSize / 4 := by
  have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have hs : sin φ ∈ Icc (0 : ℝ) 1 := ⟨sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, pi_pos]), sin_le_one _⟩
  have hφ' : φ ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩
  have hle : E.authalicLat φ ≤ φ := by
    rw [authalicLat, arcsin_le_iff_le_sin' ⟨by linarith [hφ.1, pi_pos], hφ.2⟩]
    exact E.authalicSin_le hs
  have h0 : 0 ≤ E.authalicLat φ := by
    have := E.authalicLat_strictMonoOn.monotoneOn (a := 0) (b := φ) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hφ' hφ.1
    rwa [E.authalicLat_equator] at this
  refine ⟨by linarith, ?_⟩
  have h1 := E.sub_authalicSin_le hs
  rw [← E.sin_authalicLat, sin_sub_sin, show 1 - sin φ ^ 2 = cos φ ^ 2 by rw [cos_sq']] at h1
  have h2 : cos φ ≤ cos ((φ + E.authalicLat φ) / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2, pi_pos]) (by linarith)
  have h3 : 0 ≤ sin ((φ - E.authalicLat φ) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ.2, pi_pos])
  have hK : 0 ≤ E.shiftSize := by
    have := E.e2_nonneg; have := E.authalicQ_one_pos; unfold shiftSize; positivity
  have h4 : 2 * sin ((φ - E.authalicLat φ) / 2) * cos φ ≤ E.shiftSize * (sin φ * cos φ) * cos φ := by
    calc _ ≤ 2 * sin ((φ - E.authalicLat φ) / 2) * cos ((φ + E.authalicLat φ) / 2) := by gcongr
      _ ≤ _ := h1
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_right h4 hcos
  have h6 : sin φ * cos φ ≤ 1 / 2 := by nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (sin φ - cos φ)]
  nlinarith

/-- `q 1` is at least `2 (1 - e²)`. -/
theorem authalicQ_one_ge : 2 * (1 - E.e2) ≤ E.authalicQ 1 := by
  have h4 : 0 < 1 - E.e2 := by linarith [E.e2_lt_one]
  have hm : MonotoneOn (fun s => E.authalicQ s - 2 * (1 - E.e2) * s) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun x hx => ((E.hasDerivAt_authalicQ (s := x) ⟨by linarith [hx.1], hx.2⟩).sub
        ((hasDerivAt_id x).const_mul _)).continuousAt.continuousWithinAt
    · exact fun x hx => by
        have hx := interior_subset hx
        exact ((E.hasDerivAt_authalicQ (s := x) ⟨by linarith [hx.1], hx.2⟩).sub
          ((hasDerivAt_id x).const_mul _)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx := interior_subset hx
      have hd := (E.hasDerivAt_authalicQ (s := x) ⟨by linarith [hx.1], hx.2⟩).sub
        ((hasDerivAt_id x).const_mul (2 * (1 - E.e2)))
      have h1 := E.one_sub_e2_sq_pos (s := x) ⟨by linarith [hx.1], hx.2⟩
      have h2 : (1 - E.e2 * x ^ 2) ^ 2 ≤ 1 := by
        apply pow_le_one₀ h1.le
        have := E.e2_nonneg; nlinarith [sq_nonneg x]
      have h3 : 2 * (1 - E.e2) ≤ 2 * (1 - E.e2) / (1 - E.e2 * x ^ 2) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have e : deriv (fun s => E.authalicQ s - 2 * (1 - E.e2) * s) x =
          2 * (1 - E.e2) / (1 - E.e2 * x ^ 2) ^ 2 - 2 * (1 - E.e2) * 1 := hd.deriv
      rw [e]; linarith
  have := hm (a := 0) (b := 1) (by simp) (by simp) zero_le_one
  simp only [E.authalicQ_zero] at this
  linarith

/-- **On the Earth the two latitudes differ by less than `0.0023` radians.** -/
theorem authalicLat_shift_earth (he : E.e2 ≤ 0.0067) {φ : ℝ} (hφ : φ ∈ Ico 0 (π / 2)) :
    0 ≤ φ - E.authalicLat φ ∧ φ - E.authalicLat φ < 0.0023 := by
  obtain ⟨h0, h1⟩ := E.authalicLat_shift hφ
  refine ⟨h0, ?_⟩
  have h2 := E.e2_nonneg
  have hK : E.shiftSize ≤ 0.00456 := by
    have hq := E.authalicQ_one_ge
    have h4 : 0 < 1 - E.e2 := by linarith
    have hd : 2 * (1 - E.e2) ^ 3 ≤ (1 - E.e2) ^ 2 * E.authalicQ 1 := by nlinarith [sq_nonneg (1 - E.e2)]
    have h5 : (0.9933 : ℝ) ^ 3 ≤ (1 - E.e2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hq' := E.authalicQ_one_pos
    rw [shiftSize, div_le_iff₀ (by positivity)]
    norm_num at h5 he ⊢
    linarith
  by_contra hc
  push Not at hc
  have h6 : sin (0.00115 : ℝ) ≤ sin ((φ - E.authalicLat φ) / 2) := by
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos]
    · have : 0 ≤ E.authalicLat φ := by
        have := E.authalicLat_strictMonoOn.monotoneOn (a := 0) (b := φ)
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ hφ.1
        rwa [E.authalicLat_equator] at this
      linarith [hφ.2, pi_pos]
    · norm_num at hc ⊢; linarith
  have h7 : (0.00115 : ℝ) - 0.00115 ^ 3 / 6 < sin 0.00115 := sin_gt_sub_cube (by norm_num)
  norm_num at h6 h7 h1 hK
  linarith

end Geodesy.ReferenceEllipsoid

namespace Geodesy

/-- WGS84 and GRS80 are flat enough for `ReferenceEllipsoid.authalicLat_shift_earth`. -/
theorem e2_wgs84_le : wgs84.e2 ≤ 0.0067 := by
  rw [ReferenceEllipsoid.e2, wgs84]; norm_num

theorem e2_grs80_le : grs80.e2 ≤ 0.0067 := by
  rw [ReferenceEllipsoid.e2, grs80]; norm_num

end Geodesy
