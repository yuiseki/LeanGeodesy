import LeanGeodesy.Projection.Mercator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Web Mercator pixels with few digits

A GPU has no exact real numbers, often not even double precision. Two ways around this:

* **Eastward in whole numbers** (`mul_div_split`, `tileX_exact`). With longitudes in units of `10⁻⁷` degrees,
  counted from the antimeridian, a tile of zoom 14 is `3515625 / 16` units wide. Column and remainder come out
  exactly, and no intermediate value reaches `2³²` (`tileX_no_overflow`).
* **Northward by a table and a cubic** (`abs_mercatorY_sub_cubic_le`). Around a tabulated latitude the Mercator
  northing differs from its cubic Taylor polynomial by at most `d⁴ / (4 c⁴)`, where `d` is the distance in radians
  and `c` the least cosine on the way. With a table every `1/32°`, zoom 14 and 4096 pixels per tile this is less than
  `10⁻⁵` pixels where `cos φ ≥ 1/5`, up to about `78.4°` (`cubic_pixel_mid`), and less than `3 · 10⁻⁴` pixels in
  all of Web Mercator (`cubic_pixel_all`).

These are errors of the polynomial with exact coefficients. Rounding in single precision is not included, and it is
the larger one.
-/

namespace Geodesy.Projection

open Real Set

/-! ## Eastward -/

/-- Multiplying and dividing in two parts. -/
theorem mul_div_split (u m D : ℕ) (hD : 0 < D) :
    u * m / D = u / D * m + u % D * m / D ∧ u * m % D = u % D * m % D := by
  have h : u * m = u % D * m + D * (u / D * m) := by
    conv_lhs => rw [← Nat.mod_add_div u D]
    ring
  rw [h, Nat.add_mul_div_left _ _ hD, Nat.add_mul_mod_self_left]
  exact ⟨add_comm _ _, rfl⟩

/-- **The column of zoom 14, computed in whole numbers.** `u` is the longitude in units of `10⁻⁷` degrees plus
`180` degrees. -/
theorem tileX_exact (u : ℕ) :
    ⌊(2 : ℝ) ^ 14 * ((((u : ℝ) - 1800000000) / 10000000) / 360 + 1 / 2)⌋ =
      ((u / 3515625 * 16 + u % 3515625 * 16 / 3515625 : ℕ) : ℤ) := by
  rw [← (mul_div_split u 16 3515625 (by norm_num)).1]
  have : (2 : ℝ) ^ 14 * ((((u : ℝ) - 1800000000) / 10000000) / 360 + 1 / 2) =
      ((u * 16 : ℕ) : ℝ) / ((3515625 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Int.floor_eq_iff]
  have h1 : ((u * 16 / 3515625 : ℕ) : ℝ) * 3515625 ≤ ((u * 16 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : ((u * 16 : ℕ) : ℝ) < (((u * 16 / 3515625 : ℕ) : ℝ) + 1) * 3515625 := by
    exact_mod_cast (by omega : u * 16 < (u * 16 / 3515625 + 1) * 3515625)
  constructor
  · rw [le_div_iff₀ (by norm_num)]; exact_mod_cast h1
  · rw [div_lt_iff₀ (by norm_num)]; exact_mod_cast h2

/-- Every intermediate value fits into 32 bits. -/
theorem tileX_no_overflow {u : ℕ} (hu : u ≤ 3600000000) :
    u < 2 ^ 32 ∧ u % 3515625 * 16 < 2 ^ 32 ∧
      u / 3515625 * 16 + u % 3515625 * 16 / 3515625 ≤ 2 ^ 14 := by omega

/-! ## Northward -/

theorem hasDerivAt_sec {φ : ℝ} (hc : cos φ ≠ 0) :
    HasDerivAt (fun x => 1 / cos x) (1 / cos φ * tan φ) φ := by
  have h := (hasDerivAt_cos φ).inv hc
  simp only [one_div]
  refine h.congr_deriv ?_
  rw [tan_eq_sin_div_cos]; field_simp

/-- One step of Taylor's estimate on `[0, 1]`. -/
theorem taylor_step {E E' : ℝ → ℝ} {C : ℝ} (n : ℕ) (h0 : E 0 = 0)
    (hE : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt E (E' s) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, |E' s| ≤ C * s ^ n) :
    ∀ s ∈ Icc (0 : ℝ) 1, |E s| ≤ C / (n + 1) * s ^ (n + 1) := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := E') (B' := fun s => C * s ^ n)
    (fun s hs => (hE s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hE s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [h0]) (fun s => ?_)
    (fun s hs => hb s (Ico_subset_Icc_self hs))
  refine ((hasDerivAt_pow (n + 1) s).const_mul (C / (n + 1))).congr_deriv ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- The cubic Taylor polynomial of the Mercator northing at latitude `a`. -/
noncomputable def mercatorCubic (a d : ℝ) : ℝ :=
  mercatorY a + d * (1 / cos a + d * (1 / cos a * tan a / 2 +
    d * (1 / cos a * (1 + 2 * tan a ^ 2) / 6)))

/-- **Error of the cubic.** -/
theorem abs_mercatorY_sub_cubic_le {a d c : ℝ} (hc : 0 < c)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ cos (a + s * d)) :
    |mercatorY (a + d) - mercatorCubic a d| ≤ d ^ 4 / (4 * c ^ 4) := by
  have pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < cos (a + s * d) := fun s hs => hc.trans_le (h s hs)
  have lin : ∀ s : ℝ, HasDerivAt (fun s => a + s * d) d s := fun s => by
    simpa using ((hasDerivAt_id s).mul_const d).const_add a
  have dS : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => 1 / cos (a + s * d))
      (1 / cos (a + s * d) * tan (a + s * d) * d) s := fun s hs =>
    HasDerivAt.comp (h₂ := fun x => 1 / cos x) s (hasDerivAt_sec (pos s hs).ne') (lin s)
  have dT : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => tan (a + s * d))
      ((1 + tan (a + s * d) ^ 2) * d) s := fun s hs => by
    have := (hasDerivAt_tan (pos s hs).ne').comp s (lin s)
    rwa [← inv_one_add_tan_sq (pos s hs).ne', one_div, inv_inv] at this
  have dY : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => mercatorY (a + s * d))
      (1 / cos (a + s * d) * d) s := fun s hs => 
    HasDerivAt.comp (h₂ := mercatorY) s (hasDerivAt_mercatorY (pos s hs)) (lin s)
  set S := 1 / cos a with hS
  set T := tan a with hT
  have dpow : ∀ (k : ℝ) (n : ℕ) (s : ℝ),
      HasDerivAt (fun s : ℝ => k * s ^ (n + 1)) (k * ((n + 1 : ℕ) * s ^ n)) s := fun k n s =>
    (hasDerivAt_pow (n + 1) s).const_mul k
  -- the four successive errors
  have b3 := taylor_step (C := 6 * d ^ 4 / c ^ 4) 0
    (E := fun s => d ^ 3 * (1 / cos (a + s * d) * (1 + 2 * tan (a + s * d) ^ 2) - S * (1 + 2 * T ^ 2)))
    (E' := fun s => d ^ 4 * (1 / cos (a + s * d) * tan (a + s * d) * (5 + 6 * tan (a + s * d) ^ 2)))
    (by simp [hS, hT])
    (fun s hs => ((((dS s hs).mul ((((dT s hs).pow 2).const_mul 2).const_add 1)).sub_const
      (S * (1 + 2 * T ^ 2))).const_mul (d ^ 3)).congr_deriv (by
        simp only [Pi.pow_apply]; push_cast; ring))
    (fun s hs => by
      have hp := pos s hs
      have hq := h s hs
      set C := cos (a + s * d)
      have ht : tan (a + s * d) ^ 2 = 1 / C ^ 2 - 1 := by
        have := inv_one_add_tan_sq hp.ne'
        rw [one_div, ← this, inv_inv]; ring
      have h1 : |tan (a + s * d)| ≤ 1 / C :=
        abs_le_of_sq_le_sq (by rw [ht, div_pow, one_pow]; linarith) (by positivity)
      have h2 : 0 ≤ 5 + 6 * tan (a + s * d) ^ 2 := by positivity
      have h3 : 5 + 6 * tan (a + s * d) ^ 2 ≤ 6 / C ^ 2 := by rw [ht]; ring_nf; linarith
      have h4 : 1 / C ≤ 1 / c := one_div_le_one_div_of_le hc hq
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2, abs_of_pos (by positivity : 0 < 1 / C),
        abs_of_nonneg (by positivity : 0 ≤ d ^ 4), pow_zero, mul_one]
      calc d ^ 4 * (1 / C * |tan (a + s * d)| * (5 + 6 * tan (a + s * d) ^ 2))
          ≤ d ^ 4 * (1 / C * (1 / C) * (6 / C ^ 2)) := by gcongr
        _ = 6 * d ^ 4 * (1 / C) ^ 4 := by ring
        _ ≤ 6 * d ^ 4 * (1 / c) ^ 4 := by gcongr
        _ = 6 * d ^ 4 / c ^ 4 := by ring)
  have b2 := taylor_step (C := 6 * d ^ 4 / c ^ 4) 1
    (E' := fun s => d ^ 3 * (1 / cos (a + s * d) * (1 + 2 * tan (a + s * d) ^ 2) - S * (1 + 2 * T ^ 2)))
    (E := fun s => d ^ 2 * (1 / cos (a + s * d) * tan (a + s * d) - S * T -
      S * (1 + 2 * T ^ 2) * d * s ^ (0 + 1)))
    (by simp [hS, hT])
    (fun s hs => ((((dS s hs).mul (dT s hs)).sub_const (S * T)).sub
      (dpow (S * (1 + 2 * T ^ 2) * d) 0 s)).const_mul (d ^ 2) |>.congr_deriv (by push_cast; ring))
    (fun s hs => (b3 s hs).trans_eq (by push_cast; ring))
  have b1 := taylor_step (C := 6 * d ^ 4 / c ^ 4 / 2) 2
    (E' := fun s => d ^ 2 * (1 / cos (a + s * d) * tan (a + s * d) - S * T -
      S * (1 + 2 * T ^ 2) * d * s ^ (0 + 1)))
    (E := fun s => d * (1 / cos (a + s * d) - S - S * T * d * s ^ (0 + 1) -
      S * (1 + 2 * T ^ 2) / 2 * d ^ 2 * s ^ (1 + 1)))
    (by simp [hS])
    (fun s hs => ((((dS s hs).sub_const S).sub (dpow (S * T * d) 0 s)).sub
      (dpow (S * (1 + 2 * T ^ 2) / 2 * d ^ 2) 1 s)).const_mul d |>.congr_deriv (by push_cast; ring))
    (fun s hs => (b2 s hs).trans_eq (by push_cast; ring))
  have b0 := taylor_step (C := 6 * d ^ 4 / c ^ 4 / 6) 3
    (E' := fun s => d * (1 / cos (a + s * d) - S - S * T * d * s ^ (0 + 1) -
      S * (1 + 2 * T ^ 2) / 2 * d ^ 2 * s ^ (1 + 1)))
    (E := fun s => mercatorY (a + s * d) - mercatorY a - S * d * s ^ (0 + 1) -
      S * T / 2 * d ^ 2 * s ^ (1 + 1) - S * (1 + 2 * T ^ 2) / 6 * d ^ 3 * s ^ (2 + 1))
    (by simp)
    (fun s hs => ((((dY s hs).sub_const (mercatorY a)).sub (dpow (S * d) 0 s)).sub
      (dpow (S * T / 2 * d ^ 2) 1 s)).sub (dpow (S * (1 + 2 * T ^ 2) / 6 * d ^ 3) 2 s)
      |>.congr_deriv (by push_cast; ring))
    (fun s hs => (b1 s hs).trans_eq (by push_cast; ring))
  have e := b0 1 (by simp)
  refine (le_of_eq (congrArg _ ?_)).trans (e.trans (le_of_eq ?_))
  · simp only [mercatorCubic, one_mul, one_pow, mul_one]; ring
  · norm_num; field_simp

/-- Pixels per radian at the equator, for zoom 14 and 4096 pixels per tile. -/
noncomputable def pixelScale : ℝ := 2 ^ 14 * 4096 / (2 * π)

theorem cubic_pixel {a d c : ℝ} (hc : 0 < c) (h : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ cos (a + s * d))
    (hd : |d| ≤ 1 / 64 * (π / 180)) :
    |pixelScale * mercatorY (a + d) - pixelScale * mercatorCubic a d| ≤ 6 / 10 ^ 8 / (4 * c ^ 4) := by
  have hp := pi_pos
  have hs : 0 < pixelScale := by unfold pixelScale; positivity
  have h1 := abs_mercatorY_sub_cubic_le hc h
  have h2 : d ^ 4 ≤ (1 / 64 * (π / 180)) ^ 4 := by
    rw [← Even.pow_abs (by decide : Even 4)]; gcongr
  have h3 : π ^ 3 ≤ 3.15 ^ 3 := by gcongr; exact pi_lt_d2.le
  have h4 : pixelScale * d ^ 4 ≤ 6 / 10 ^ 8 := by
    calc pixelScale * d ^ 4 ≤ pixelScale * (1 / 64 * (π / 180)) ^ 4 := by gcongr
      _ = π ^ 3 * (2 ^ 25 / 11520 ^ 4) := by unfold pixelScale; field_simp; norm_num
      _ ≤ 3.15 ^ 3 * (2 ^ 25 / 11520 ^ 4) := by gcongr
      _ ≤ 6 / 10 ^ 8 := by norm_num
  rw [← mul_sub, abs_mul, abs_of_pos hs]
  calc pixelScale * |mercatorY (a + d) - mercatorCubic a d|
      ≤ pixelScale * (d ^ 4 / (4 * c ^ 4)) := by gcongr
    _ = pixelScale * d ^ 4 / (4 * c ^ 4) := by ring
    _ ≤ 6 / 10 ^ 8 / (4 * c ^ 4) := by gcongr

/-- Less than `10⁻⁵` pixels where the cosine is at least `1/5`. -/
theorem cubic_pixel_mid {a d : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 5 ≤ cos (a + s * d))
    (hd : |d| ≤ 1 / 64 * (π / 180)) :
    |pixelScale * mercatorY (a + d) - pixelScale * mercatorCubic a d| < 1 / 10 ^ 5 :=
  (cubic_pixel (by norm_num) h hd).trans_lt (by norm_num)

/-- Less than `3 · 10⁻⁴` pixels where the cosine is at least `0.086`, which includes all of Web Mercator. -/
theorem cubic_pixel_all {a d : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, 0.086 ≤ cos (a + s * d))
    (hd : |d| ≤ 1 / 64 * (π / 180)) :
    |pixelScale * mercatorY (a + d) - pixelScale * mercatorCubic a d| < 3 / 10 ^ 4 :=
  (cubic_pixel (by norm_num) h hd).trans_lt (by norm_num)

end Geodesy.Projection
