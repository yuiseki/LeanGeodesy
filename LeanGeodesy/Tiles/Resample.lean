import Mathlib

/-!
# Resampling pixels

* `weighted_mem_Icc`: a weighted mean lies between the least and the greatest value, also when
  pixels without a value are left out and the weights are scaled up for it.
* `bilinear_affine`: bilinear interpolation reproduces planes exactly.
* `bilinear_edge`: on the edge between two pixels only those two count, so neighbouring cells agree.
* `opaque_mean_eq`: the quick mean of four opaque pixels is the mean weighted by opacity.
* `rounded_mean_err`: halving the resolution is off by at most half a step of a pixel value.
-/

namespace Geodesy.Tiles

/-- **A weighted mean stays between the bounds of its values.** -/
theorem weighted_mem_Icc {ι : Type*} (s : Finset ι) (w v : ι → ℝ) {a b : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hpos : 0 < ∑ i ∈ s, w i) (hv : ∀ i ∈ s, v i ∈ Set.Icc a b) :
    (∑ i ∈ s, w i * v i) / ∑ i ∈ s, w i ∈ Set.Icc a b := by
  constructor
  · rw [le_div_iff₀ hpos, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by nlinarith [hw i hi, (hv i hi).1]
  · rw [div_le_iff₀ hpos, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by nlinarith [hw i hi, (hv i hi).2]

/-- Interpolation between four pixels. -/
def bilinear (a b c d x y : ℝ) : ℝ :=
  a * ((1 - x) * (1 - y)) + b * (x * (1 - y)) + c * ((1 - x) * y) + d * (x * y)

/-- The way it is written with two steps along the rows. -/
theorem bilinear_eq (a b c d x y : ℝ) :
    bilinear a b c d x y =
      (a + (b - a) * x) + ((c + (d - c) * x) - (a + (b - a) * x)) * y := by
  unfold bilinear; ring

/-- **Planes are reproduced exactly.** -/
theorem bilinear_affine (p q r x y : ℝ) :
    bilinear r (p + r) (q + r) (p + q + r) x y = p * x + q * y + r := by
  unfold bilinear; ring

theorem bilinear_edge (a b c d y : ℝ) :
    bilinear a b c d 1 y = b * (1 - y) + d * y ∧ bilinear a b c d 0 y = a * (1 - y) + c * y := by
  unfold bilinear; constructor <;> ring

theorem bilinear_mem_Icc {a b c d x y l u : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hc : c ∈ Set.Icc l u) (hd : d ∈ Set.Icc l u) : bilinear a b c d x y ∈ Set.Icc l u := by
  have h1 := mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2)
  have h2 := mul_nonneg hx.1 (sub_nonneg.2 hy.2)
  have h3 := mul_nonneg (sub_nonneg.2 hx.2) hy.1
  have h4 := mul_nonneg hx.1 hy.1
  unfold bilinear
  constructor
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 ha.1), mul_nonneg h2 (sub_nonneg.2 hb.1),
      mul_nonneg h3 (sub_nonneg.2 hc.1), mul_nonneg h4 (sub_nonneg.2 hd.1)]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 ha.2), mul_nonneg h2 (sub_nonneg.2 hb.2),
      mul_nonneg h3 (sub_nonneg.2 hc.2), mul_nonneg h4 (sub_nonneg.2 hd.2)]

/-- **The quick mean is the exact one**: with four opaque pixels, whole-number division by the sum
of the opacities gives the same as adding two and dividing by four. -/
theorem opaque_mean_eq (s : ℕ) : (s * 255 + 1020 / 2) / 1020 = (s + 2) / 4 := by omega

/-- The rounded mean of four whole numbers is within a half of the mean. -/
theorem rounded_mean_err (s : ℕ) : |((s + 2) / 4 : ℕ) - (s : ℝ) / 4| ≤ 1 / 2 := by
  have h1 : 4 * ((s + 2) / 4) ≤ s + 2 := by omega
  have h2 : s ≤ 4 * ((s + 2) / 4) + 1 := by omega
  have h1' : (4 : ℝ) * ((s + 2) / 4 : ℕ) ≤ s + 2 := by exact_mod_cast h1
  have h2' : (s : ℝ) ≤ 4 * ((s + 2) / 4 : ℕ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

end Geodesy.Tiles
