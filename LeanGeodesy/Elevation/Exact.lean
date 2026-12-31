import LeanGeodesy.Elevation.Residual

/-!
# When elevations are computed without rounding errors

A reader and a writer must predict the same height, to the last bit, or every height below is off by
whole steps.  With a height step that is a power of two they do, because nothing is rounded.

`Rep p` are the numbers with `p` binary digits, and `Rounding p fl` says that `fl` rounds to such
numbers as IEEE 754 does, as long as no number is too large or too small.

* `bilinear_exact`: **the stretched value is computed exactly** from heights of up to `31` binary
  digits, with weights that are multiples of `1/32`.
* `predict_exact`: so is the prediction, rounded to a step; `store_exact`: and with up to `24` digits
  it fits a number of 32 bits.
* `mean_exact`: when pixels are missing, the mean is a quotient and is rounded, but **the rounded
  prediction is still the right one**.
* `rep_inv_iff`: **a height step of `1/d` metres is exact only when `d` is a power of two**;
  `tenth_not_rep`: tenths of a metre are not.
* `tenth_differs`: and there it matters: from the height `1.4` stored in 32 bits follows another
  prediction than from `1.4`.
-/

namespace Geodesy.Elevation.Exact

/-- The numbers with `p` binary digits. -/
def Rep (p : ℕ) (v : ℝ) : Prop := ∃ m e : ℤ, |m| ≤ 2 ^ p ∧ v = m * 2 ^ e

/-- Rounding to `p` binary digits. -/
structure Rounding (p : ℕ) (fl : ℝ → ℝ) : Prop where
  rep : ∀ v, Rep p (fl v)
  exact : ∀ v, Rep p v → fl v = v
  near : ∀ v, |fl v - v| ≤ |v| / 2 ^ p

theorem Rep.scale {p : ℕ} {v : ℝ} (h : Rep p v) (k : ℤ) : Rep p (v * 2 ^ k) := by
  obtain ⟨m, e, hm, rfl⟩ := h
  exact ⟨m, e + k, hm, by rw [zpow_add₀ (by norm_num)]; ring⟩

theorem Rep.unscale {p : ℕ} {v : ℝ} (h : Rep p v) (k : ℤ) : Rep p (v / 2 ^ k) := by
  have := h.scale (-k)
  rwa [zpow_neg, ← div_eq_mul_inv] at this

theorem Rep.mono {p q : ℕ} (hpq : p ≤ q) {v : ℝ} (h : Rep p v) : Rep q v := by
  obtain ⟨m, e, hm, rfl⟩ := h
  exact ⟨m, e, hm.trans (pow_le_pow_right₀ (by norm_num) hpq), rfl⟩

/-- A whole number of `2^r`-th parts of a step. -/
theorem rep_part {p : ℕ} (m e : ℤ) (r : ℕ) (hm : |m| ≤ 2 ^ p) : Rep p (m * 2 ^ e / 2 ^ r) :=
  ⟨m, e - r, hm, by rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring⟩

variable {fl : ℝ → ℝ}

/-- The stretched value as programs compute it: along the two rows, then between them. -/
def bilinearFl (fl : ℝ → ℝ) (a b c d fx fy : ℝ) : ℝ :=
  let t := fl (a + fl (fl (b - a) * fx))
  let u := fl (c + fl (fl (d - c) * fx))
  fl (t + fl (fl (u - t) * fy))

/-- One step along a row. -/
theorem row_exact (H : Rounding 53 fl) (A B e : ℤ) (r i : ℕ) (hr : r ≤ 5) (hi : i ≤ 2 ^ r)
    (hA : |A| ≤ 2 ^ 31) (hB : |B| ≤ 2 ^ 31) :
    fl (A * 2 ^ e + fl (fl (B * 2 ^ e - A * 2 ^ e) * ((i : ℝ) / 2 ^ r))) =
      ((A * 2 ^ r + (B - A) * i : ℤ) : ℝ) * 2 ^ e / 2 ^ r ∧
    |A * 2 ^ r + (B - A) * i| ≤ 2 ^ 36 := by
  have h2r : (2 : ℤ) ^ r ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hr
  have hi' : (i : ℤ) ≤ 2 ^ r := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  rw [abs_le] at hA hB
  have b1 : |B - A| ≤ 2 ^ 53 := by rw [abs_le]; constructor <;> linarith
  have b2 : |(B - A) * i| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hi0]
    have : |B - A| ≤ 2 ^ 32 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (B - A)]
  have b3 : |A * 2 ^ r + (B - A) * i| ≤ 2 ^ 36 := by
    have e1 : A * 2 ^ r + (B - A) * i = A * (2 ^ r - i) + B * i := by ring
    rw [e1, abs_le]
    constructor <;> nlinarith [mul_nonneg hi0 (sub_nonneg.2 hi')]
  refine ⟨?_, b3⟩
  have s1 : fl ((B : ℝ) * 2 ^ e - A * 2 ^ e) = ((B - A : ℤ) : ℝ) * 2 ^ e := by
    rw [H.exact _ ⟨B - A, e, b1, by push_cast; ring⟩]; push_cast; ring
  have s2 : fl (((B - A : ℤ) : ℝ) * 2 ^ e * ((i : ℝ) / 2 ^ r)) =
      (((B - A) * i : ℤ) : ℝ) * 2 ^ e / 2 ^ r := by
    have e2 : ((B - A : ℤ) : ℝ) * 2 ^ e * ((i : ℝ) / 2 ^ r) =
        (((B - A) * i : ℤ) : ℝ) * 2 ^ e / 2 ^ r := by push_cast; ring
    rw [e2]; exact H.exact _ (rep_part _ _ _ b2)
  have e3 : (A : ℝ) * 2 ^ e + (((B - A) * i : ℤ) : ℝ) * 2 ^ e / 2 ^ r =
      ((A * 2 ^ r + (B - A) * i : ℤ) : ℝ) * 2 ^ e / 2 ^ r := by push_cast; field_simp
  rw [s1, s2, e3]
  exact H.exact _ (rep_part _ _ _ (b3.trans (by norm_num)))

/-- The stretched value in `4^r`-th parts of a step. -/
def parts (A B C D : ℤ) (r i j : ℕ) : ℤ :=
  (A * 2 ^ r + (B - A) * i) * 2 ^ r +
    ((C * 2 ^ r + (D - C) * i) - (A * 2 ^ r + (B - A) * i)) * j

theorem abs_parts_le {A B C D : ℤ} {r i j : ℕ} (hr : r ≤ 5) (hj : j ≤ 2 ^ r)
    (hT : |A * 2 ^ r + (B - A) * i| ≤ 2 ^ 36) (hU : |C * 2 ^ r + (D - C) * i| ≤ 2 ^ 36) :
    |parts A B C D r i j| ≤ 2 ^ 41 := by
  have h2r : (2 : ℤ) ^ r ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hr
  have hj' : (j : ℤ) ≤ 2 ^ r := by exact_mod_cast hj
  have hj0 : (0 : ℤ) ≤ j := by positivity
  unfold parts
  generalize A * 2 ^ r + (B - A) * i = T at *
  generalize C * 2 ^ r + (D - C) * i = U at *
  rw [abs_le] at hT hU
  rw [show T * 2 ^ r + (U - T) * j = T * (2 ^ r - j) + U * j by ring, abs_le]
  constructor <;> nlinarith [mul_nonneg hj0 (sub_nonneg.2 hj')]

/-- **The stretched value is computed exactly.** -/
theorem bilinear_exact (H : Rounding 53 fl) (A B C D e : ℤ) (r i j : ℕ) (hr : r ≤ 5)
    (hi : i ≤ 2 ^ r) (hj : j ≤ 2 ^ r) (hA : |A| ≤ 2 ^ 31) (hB : |B| ≤ 2 ^ 31) (hC : |C| ≤ 2 ^ 31)
    (hD : |D| ≤ 2 ^ 31) :
    bilinearFl fl (A * 2 ^ e) (B * 2 ^ e) (C * 2 ^ e) (D * 2 ^ e) (i / 2 ^ r) (j / 2 ^ r) =
      (parts A B C D r i j : ℝ) * 2 ^ e / 2 ^ (2 * r) := by
  obtain ⟨t1, t2⟩ := row_exact H A B e r i hr hi hA hB
  obtain ⟨u1, u2⟩ := row_exact H C D e r i hr hi hC hD
  have hv := abs_parts_le (A := A) (B := B) (C := C) (D := D) hr hj t2 u2
  have h2r : (2 : ℤ) ^ r ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hr
  have hj' : (j : ℤ) ≤ 2 ^ r := by exact_mod_cast hj
  have hj0 : (0 : ℤ) ≤ j := by positivity
  unfold bilinearFl
  simp only
  rw [t1, u1]
  unfold parts at hv ⊢
  generalize A * 2 ^ r + (B - A) * i = T at *
  generalize C * 2 ^ r + (D - C) * i = U at *
  have b1 : |U - T| ≤ 2 ^ 37 := by rw [abs_le] at *; constructor <;> linarith [t2.1, t2.2, u2.1, u2.2]
  have b2 : |(U - T) * j| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_nonneg hj0]; nlinarith [abs_nonneg (U - T)]
  have e1 : (U : ℝ) * 2 ^ e / 2 ^ r - T * 2 ^ e / 2 ^ r = ((U - T : ℤ) : ℝ) * 2 ^ e / 2 ^ r := by
    push_cast; ring
  rw [e1, H.exact _ (rep_part _ _ _ (b1.trans (by norm_num)))]
  have e2 : ((U - T : ℤ) : ℝ) * 2 ^ e / 2 ^ r * ((j : ℝ) / 2 ^ r) =
      (((U - T) * j : ℤ) : ℝ) * 2 ^ e / 2 ^ (2 * r) := by
    rw [two_mul, pow_add]; push_cast; field_simp
  rw [e2, H.exact _ (rep_part _ _ _ b2)]
  have e3 : (T : ℝ) * 2 ^ e / 2 ^ r + (((U - T) * j : ℤ) : ℝ) * 2 ^ e / 2 ^ (2 * r) =
      ((T * 2 ^ r + (U - T) * j : ℤ) : ℝ) * 2 ^ e / 2 ^ (2 * r) := by
    rw [two_mul, pow_add]; push_cast; field_simp
  rw [e3]
  exact H.exact _ (rep_part _ _ _ (hv.trans (by norm_num)))

/-- `floor (v / unit + 0.5)` as programs compute it. -/
noncomputable def roundFl (fl : ℝ → ℝ) (v : ℝ) (e : ℤ) : ℤ := ⌊fl (fl (v / 2 ^ e) + 1 / 2)⌋

/-- **The prediction, in whole steps, is computed exactly.** -/
theorem predict_exact (H : Rounding 53 fl) (V e : ℤ) (r : ℕ) (hr : r ≤ 5) (hV : |V| ≤ 2 ^ 41) :
    roundFl fl (V * 2 ^ e / 2 ^ (2 * r)) e = roundUp ((V : ℝ) / 2 ^ (2 * r)) := by
  have hp : (2 : ℝ) ^ e ≠ 0 := by positivity
  have e1 : (V : ℝ) * 2 ^ e / 2 ^ (2 * r) / 2 ^ e = V * 2 ^ (0 : ℤ) / 2 ^ (2 * r) := by
    rw [zpow_zero]; field_simp
  have e2 : (V : ℝ) * 2 ^ (0 : ℤ) / 2 ^ (2 * r) + 1 / 2 =
      ((2 * V + 2 ^ (2 * r) : ℤ) : ℝ) * 2 ^ (0 : ℤ) / 2 ^ (2 * r + 1) := by
    rw [zpow_zero, pow_succ]; push_cast; field_simp
  have hb : |2 * V + 2 ^ (2 * r)| ≤ 2 ^ 53 := by
    have : (2 : ℤ) ^ (2 * r) ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : (0 : ℤ) < 2 ^ (2 * r) := by positivity
    rw [abs_le] at hV ⊢; constructor <;> linarith
  rw [roundFl, e1, H.exact _ (rep_part _ _ _ (hV.trans (by norm_num))), e2,
    H.exact _ (rep_part _ _ _ hb), ← e2, roundUp, zpow_zero, mul_one]

/-- **Heights of up to `24` binary digits fit a number of 32 bits.** -/
theorem store_exact {fl32 : ℝ → ℝ} (H : Rounding 24 fl32) (k e : ℤ) (hk : |k| ≤ 2 ^ 24) :
    fl32 (k * 2 ^ e) = k * 2 ^ e := H.exact _ ⟨k, e, hk, rfl⟩

/-! ### The mean when pixels are missing -/

/-- A quotient of whole numbers is far from the next whole number, or on it. -/
theorem floor_robust {S n : ℤ} (hn : 0 < n) {w : ℝ} (h : |w - (S : ℝ) / n| < 1 / n)
    (h' : (∃ m : ℤ, (S : ℝ) / n = m) → w = S / n) : ⌊w⌋ = ⌊(S : ℝ) / n⌋ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (n : ℝ) * (S / n : ℤ) + (S % n : ℤ) = S := by exact_mod_cast Int.mul_ediv_add_emod S n
  have h0 := Int.emod_nonneg S hn.ne'
  have h1 := Int.emod_lt_of_pos S hn
  have hq : (S : ℝ) / n = (S / n : ℤ) + ((S % n : ℤ) : ℝ) / n := by rw [← hS]; field_simp
  by_cases hz : S % n = 0
  · rw [h' ⟨S / n, by rw [hq, hz]; simp⟩]
  · have h2 : (1 : ℝ) ≤ (S % n : ℤ) := by exact_mod_cast (by omega : 1 ≤ S % n)
    have h3 : ((S % n : ℤ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : S % n + 1 ≤ n)
    have h4 : 1 / (n : ℝ) ≤ ((S % n : ℤ) : ℝ) / n := div_le_div_of_nonneg_right h2 hn'.le
    have h5 : ((S % n : ℤ) : ℝ) / n + 1 / n ≤ 1 := by rw [← add_div, div_le_one hn']; exact h3
    rw [abs_lt, hq] at h
    have a : ⌊w⌋ = S / n := by rw [Int.floor_eq_iff]; constructor <;> linarith [h.1, h.2]
    have b : ⌊(S : ℝ) / n⌋ = S / n := by
      have : 0 < 1 / (n : ℝ) := by positivity
      rw [hq, Int.floor_eq_iff]; constructor <;> linarith
    rw [a, b]

/-- **The mean of the pixels that are there is rounded to the right step**, though the quotient is
not exact: `S` is the sum of the heights in steps times their weights, `n` the sum of the weights,
both in `4^r`-th parts. -/
theorem mean_exact (H : Rounding 53 fl) (S n e : ℤ) (hn : 0 < n) (hn' : n ≤ 2 ^ 10)
    (hS : |S| ≤ 2 ^ 31 * n) :
    roundFl fl (fl ((S : ℝ) * 2 ^ e / n)) e = roundUp ((S : ℝ) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpe : (0 : ℝ) < 2 ^ e := by positivity
  set q : ℝ := (S : ℝ) / n with hq
  have hqb : |q| ≤ 2 ^ 31 := by
    rw [hq, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]; exact_mod_cast hS
  have e0 : (S : ℝ) * 2 ^ e / n = q * 2 ^ e := by rw [hq]; ring
  set y : ℝ := fl (q * 2 ^ e) / 2 ^ e with hy
  have hyr : fl y = y := H.exact _ ((H.rep _).unscale e)
  have hye : |y - q| ≤ |q| / 2 ^ 53 := by
    have := H.near (q * 2 ^ e)
    have e1 : y - q = (fl (q * 2 ^ e) - q * 2 ^ e) / 2 ^ e := by rw [hy]; field_simp
    rw [e1, abs_div, abs_of_pos hpe, div_le_iff₀ hpe]
    calc _ ≤ _ := this
      _ = _ := by rw [abs_mul, abs_of_pos hpe]; ring
  have hwe := H.near (y + 1 / 2)
  have hyb : |y + 1 / 2| ≤ 2 ^ 31 + 1 := by
    have h1 : |y| ≤ |y - q| + |q| := by simpa using abs_add_le (y - q) q
    have h2 : |y + 1 / 2| ≤ |y| + 1 / 2 := (abs_add_le _ _).trans (by norm_num)
    have : |q| / 2 ^ 53 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have heq : ((2 * S + n : ℤ) : ℝ) / (2 * n : ℤ) = q + 1 / 2 := by
    rw [hq]; push_cast; field_simp
  rw [roundFl, e0, ← hy, hyr, roundUp, ← heq]
  apply floor_robust (by omega)
  · rw [heq]
    have h1 : |fl (y + 1 / 2) - (q + 1 / 2)| ≤ |fl (y + 1 / 2) - (y + 1 / 2)| + |y - q| := by
      have := abs_add_le (fl (y + 1 / 2) - (y + 1 / 2)) (y - q)
      convert this using 2; ring
    have h2 : |y + 1 / 2| / 2 ^ 53 ≤ (2 ^ 31 + 1) / 2 ^ 53 := div_le_div_of_nonneg_right hyb (by positivity)
    have h3 : |q| / 2 ^ 53 ≤ 2 ^ 31 / 2 ^ 53 := div_le_div_of_nonneg_right hqb (by positivity)
    have h4 : (1 : ℝ) / 2 ^ 11 ≤ 1 / (2 * n : ℤ) := by
      apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 2 * n))
      exact_mod_cast (by omega : 2 * n ≤ 2 ^ 11)
    refine lt_of_lt_of_le ?_ h4
    norm_num at h2 h3 ⊢
    linarith
  · rintro ⟨m, hm⟩
    rw [heq] at hm ⊢
    have hqr : q = ((2 * m - 1 : ℤ) : ℝ) * 2 ^ (-1 : ℤ) := by
      rw [zpow_neg_one]; push_cast; linarith
    have hmb : |2 * m - 1| ≤ 2 ^ 53 := by
      have h1 : |((2 * m - 1 : ℤ) : ℝ)| ≤ 2 ^ 32 := by
        have : ((2 * m - 1 : ℤ) : ℝ) = 2 * q := by push_cast; linarith
        rw [this, abs_mul, abs_two]; linarith
      rw [← Int.cast_abs] at h1
      have h2 : |2 * m - 1| ≤ 2 ^ 32 := by exact_mod_cast h1
      exact h2.trans (by norm_num)
    have hyq : y = q := by
      rw [hy, H.exact _ (Rep.scale ⟨_, _, hmb, hqr⟩ e)]; field_simp
    have hmb' : |m| ≤ 2 ^ 53 := by rw [abs_le] at hmb ⊢; constructor <;> omega
    rw [hyq, H.exact _ ⟨m, 0, hmb', by rw [hm]; simp⟩]

/-! ### Steps that are not powers of two -/

/-- **The step `1/d` is exact only when `d` is a power of two.** -/
theorem rep_inv_iff (p : ℕ) {d : ℕ} (hd : 0 < d) : Rep p (1 / (d : ℝ)) ↔ ∃ k, d = 2 ^ k := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rintro ⟨m, e, -, h⟩
    have h1 : (m : ℝ) * d * 2 ^ e = 1 := by
      field_simp at h; linarith
    rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
    · have h2 : m * d * 2 ^ n = 1 := by rw [zpow_natCast] at h1; exact_mod_cast h1
      have : (d : ℤ) ∣ 1 := ⟨m * 2 ^ n, by rw [← h2]; ring⟩
      have := Int.natCast_dvd_natCast.1 (by simpa using this : (d : ℤ) ∣ ((1 : ℕ) : ℤ))
      exact ⟨0, by simpa using this⟩
    · have h2 : m * d = 2 ^ n := by
        rw [zpow_neg, zpow_natCast] at h1
        have : (m : ℝ) * d = 2 ^ n := by field_simp at h1; linarith
        exact_mod_cast this
      have : (d : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := ⟨m, by push_cast; rw [← h2]; ring⟩
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Int.natCast_dvd_natCast.1 this)
      exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨1, -k, by simpa using one_le_pow₀ (by norm_num), by simp⟩

/-- **A tenth of a metre has no exact binary form**, with any number of digits. -/
theorem tenth_not_rep (p : ℕ) : ¬ Rep p (1 / 10) := by
  intro h
  obtain ⟨k, hk⟩ := (rep_inv_iff p (d := 10) (by norm_num)).1 (by simpa using h)
  have h5 : 5 ∣ 2 ^ k := ⟨2, by rw [← hk]⟩
  have := (Nat.prime_five.dvd_of_dvd_pow h5)
  omega

/-- `1.4` as it is stored in 32 bits. -/
noncomputable def stored14 : ℝ := 11744051 / 2 ^ 23

theorem stored14_nearest (m : ℤ) : |7 / 5 - stored14| ≤ |7 / 5 - (m : ℝ) / 2 ^ 23| := by
  have e : (7 / 5 - stored14 : ℝ) = 1 / (5 * 2 ^ 23) := by rw [stored14]; norm_num
  have e2 : (7 / 5 - (m : ℝ) / 2 ^ 23 : ℝ) = ((7 * 2 ^ 23 - 5 * m : ℤ) : ℝ) / (5 * 2 ^ 23) := by
    push_cast; field_simp; norm_num
  rw [e, e2, abs_div, abs_div, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 5 * 2 ^ 23)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : 1 ≤ |7 * 2 ^ 23 - 5 * m| := Int.one_le_abs (by omega)
  exact_mod_cast this

/-- **With steps of a tenth the two ways to store a height predict differently**: a quarter of the
way from `0` to `1.4` is `0.35`, a tie, which goes to `4` tenths; with `1.4` as stored in 32 bits it
goes to `3` tenths. -/
theorem tenth_differs : roundUp ((0 + (7 / 5 - 0) * (1 / 4)) * 10) = 4 ∧
    roundUp ((0 + (stored14 - 0) * (1 / 4)) * 10) = 3 := by
  constructor
  · rw [roundUp, Int.floor_eq_iff]; norm_num
  · rw [roundUp, Int.floor_eq_iff, stored14]; norm_num

end Geodesy.Elevation.Exact
