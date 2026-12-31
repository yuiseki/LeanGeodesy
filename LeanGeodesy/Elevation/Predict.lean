import LeanGeodesy.Elevation.Residual
import LeanGeodesy.Tiles.Morton
import LeanGeodesy.Tiles.Resample

/-!
# Predicting an elevation tile from an ancestor

A tile of `W × W` heights is predicted from the ancestor `g` orders up: the ancestor's square that
the tile covers is stretched `2^g` times, with bilinear interpolation between pixel centres.

* `morton_ancestor`, `morton_sub`: the ancestor is the number divided by `4^g`, and the remainder is
  the number of the tile inside the ancestor.
* `offset_eq`: the loop over the base-4 digits of that remainder finds the corner of the square.
* `sample_place`: **a pixel is read at its own place on the face**: no shift by half a pixel.
* `sample_mem`, `corner_le`: the four pixels that are read lie in the ancestor.
* `frac_dyadic`: the weights are multiples of `1 / 2^(g+1)`; `weight_gap`: so what is left of the
  weights when pixels are missing is nothing or at least `1 / 4^(g+1)`, never a doubtful `10⁻⁹`.
* `omitted_le`: what a reader shows for a tile that was left out.
-/

namespace Geodesy.Elevation.Predict

open Geodesy.Tiles

/-! ### Which ancestor, which part of it -/

theorem morton_ancestor (z g x y : ℕ) :
    morton (z + g) x y / 4 ^ g = morton z (x / 2 ^ g) (y / 2 ^ g) := by
  induction g generalizing x y with
  | zero => simp
  | succ g ih =>
    rw [← Nat.add_assoc, pow_succ', ← Nat.div_div_eq_div_mul, morton_div_four, ih, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, ← pow_succ']

theorem childDigit_mod (g x y : ℕ) :
    childDigit (x % 2 ^ (g + 1)) (y % 2 ^ (g + 1)) = childDigit x y := by
  unfold childDigit
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero g)),
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero g))]

theorem mod_div_two (g x : ℕ) : x % 2 ^ (g + 1) / 2 = x / 2 % 2 ^ g := by
  rw [pow_succ', Nat.mod_mul_right_div_self]

theorem morton_sub (z g x y : ℕ) :
    morton (z + g) x y % 4 ^ g = morton g (x % 2 ^ g) (y % 2 ^ g) := by
  induction g generalizing x y with
  | zero => simp [morton, Nat.mod_one]
  | succ g ih =>
    have h1 : morton (z + (g + 1)) x y = 4 * morton (z + g) (x / 2) (y / 2) + childDigit x y := rfl
    have h2 : morton (g + 1) (x % 2 ^ (g + 1)) (y % 2 ^ (g + 1)) =
        4 * morton g (x / 2 % 2 ^ g) (y / 2 % 2 ^ g) + childDigit x y := by
      rw [morton, childDigit_mod, mod_div_two, mod_div_two]
    have hc := childDigit_lt x y
    rw [h1, h2, ← ih, pow_succ' 4 g, Nat.mod_mul]
    have e1 : (4 * morton (z + g) (x / 2) (y / 2) + childDigit x y) % 4 = childDigit x y := by omega
    have e2 : (4 * morton (z + g) (x / 2) (y / 2) + childDigit x y) / 4 =
      morton (z + g) (x / 2) (y / 2) := by omega
    rw [e1, e2]; omega

/-- With the face in front: the ancestor has the same face. -/
theorem nested_ancestor (f z g x y : ℕ) :
    (f * 4 ^ (z + g) + morton (z + g) x y) / 4 ^ g = f * 4 ^ z + morton z (x / 2 ^ g) (y / 2 ^ g) ∧
    (f * 4 ^ (z + g) + morton (z + g) x y) % 4 ^ g = morton g (x % 2 ^ g) (y % 2 ^ g) := by
  have e : f * 4 ^ (z + g) = f * 4 ^ z * 4 ^ g := by rw [pow_add]; ring
  constructor
  · rw [e, add_comm, Nat.add_mul_div_right _ _ (by positivity), morton_ancestor, add_comm]
  · rw [e, add_comm, Nat.add_mul_mod_self_right, morton_sub]

/-! ### The corner of the square -/

/-- The loop for the column: digit `j`, the highest first, adds `W / 2^(j+1)` when it is odd. -/
def offsetX (g sub W : ℕ) : ℕ :=
  ∑ j ∈ Finset.range g, sub / 4 ^ (g - 1 - j) % 4 % 2 * (W / 2 ^ (j + 1))

/-- The loop for the row. -/
def offsetY (g sub W : ℕ) : ℕ :=
  ∑ j ∈ Finset.range g, sub / 4 ^ (g - 1 - j) % 4 / 2 * (W / 2 ^ (j + 1))

/-- **The loop finds the corner**: the column and row of the tile inside the ancestor, times the
width of its square. -/
theorem offset_eq (g x y w : ℕ) (hx : x < 2 ^ g) (hy : y < 2 ^ g) :
    offsetX g (morton g x y) (2 ^ g * w) = x * w ∧ offsetY g (morton g x y) (2 ^ g * w) = y * w := by
  induction g generalizing x y w with
  | zero => simp at hx hy; subst hx hy; simp [offsetX, offsetY]
  | succ g ih =>
    have hx2 : x / 2 < 2 ^ g := by rw [pow_succ] at hx; omega
    have hy2 : y / 2 < 2 ^ g := by rw [pow_succ] at hy; omega
    obtain ⟨h1, h2⟩ := ih (x / 2) (y / 2) (2 * w) hx2 hy2
    have hW : 2 ^ (g + 1) * w = 2 ^ g * (2 * w) := by rw [pow_succ]; ring
    have hlast : 2 ^ g * (2 * w) / 2 ^ (g + 1) = w := by
      rw [← hW]; exact Nat.mul_div_cancel_left _ (by positivity)
    have hd : ∀ j ∈ Finset.range g, morton (g + 1) x y / 4 ^ (g + 1 - 1 - j) =
        morton g (x / 2) (y / 2) / 4 ^ (g - 1 - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show g + 1 - 1 - j = (g - 1 - j) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
        morton_div_four]
    have hc : morton (g + 1) x y % 4 = childDigit x y := morton_mod_four g x y
    have c1 : childDigit x y % 2 = x % 2 := by unfold childDigit; omega
    have c2 : childDigit x y / 2 = y % 2 := by unfold childDigit; omega
    constructor
    · rw [offsetX, Finset.sum_range_succ, hW, hlast, Finset.sum_congr rfl fun j hj => by rw [hd j hj]]
      rw [offsetX] at h1
      rw [h1, show g + 1 - 1 - g = 0 by omega, pow_zero, Nat.div_one, hc, c1]
      conv_rhs => rw [← Nat.div_add_mod x 2]
      ring
    · rw [offsetY, Finset.sum_range_succ, hW, hlast, Finset.sum_congr rfl fun j hj => by rw [hd j hj]]
      rw [offsetY] at h2
      rw [h2, show g + 1 - 1 - g = 0 by omega, pow_zero, Nat.div_one, hc, c2]
      conv_rhs => rw [← Nat.div_add_mod y 2]
      ring

/-! ### Where a pixel is read -/

/-- The place in the ancestor, in pixels from the centre of its first pixel, before it is cut to the
pixels there are. -/
noncomputable def place (o x g : ℕ) : ℝ := o + ((x : ℝ) + 1 / 2) / 2 ^ g - 1 / 2

/-- The place cut to `[0, W - 1]`. -/
noncomputable def cutPlace (W o x g : ℕ) : ℝ := max 0 (min ((W : ℝ) - 1) (place o x g))

/-- **A pixel is read at its own place on the face.**  The left side is the centre of pixel `x` of
the tile `i` at order `k + g`; the right side is the place `place` in the ancestor `i / 2^g` at order
`k`, when the square of the tile begins at the pixel `(i mod 2^g) W / 2^g`. -/
theorem sample_place (k g i x w : ℕ) (hw : 0 < w) :
    ((i : ℝ) + (x + 1 / 2) / (2 ^ g * w : ℕ)) / 2 ^ (k + g) =
      ((i / 2 ^ g : ℕ) + (place (i % 2 ^ g * w) x g + 1 / 2) / (2 ^ g * w : ℕ)) / 2 ^ k := by
  have h : (i : ℝ) = 2 ^ g * (i / 2 ^ g : ℕ) + (i % 2 ^ g : ℕ) := by
    exact_mod_cast (Nat.div_add_mod i (2 ^ g)).symm
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [place, h, pow_add]
  generalize ((i / 2 ^ g : ℕ) : ℝ) = a
  generalize i % 2 ^ g = b
  push_cast
  field_simp
  ring

/-- Only the outer half pixel of the ancestor is cut. -/
theorem place_mem {g b x w : ℕ} (hb : b < 2 ^ g) (hx : x < 2 ^ g * w) :
    -(1 / 2) < place (b * w) x g ∧ place (b * w) x g < (2 ^ g * w : ℕ) - 1 / 2 := by
  have hp : (0 : ℝ) < 2 ^ g := by positivity
  have h1 : 0 < ((x : ℝ) + 1 / 2) / 2 ^ g := by positivity
  have h2 : ((x : ℝ) + 1 / 2) / 2 ^ g < w := by
    rw [div_lt_iff₀ hp]
    have : (x : ℝ) + 1 ≤ 2 ^ g * w := by exact_mod_cast hx
    linarith
  have h3 : ((b * w : ℕ) : ℝ) + w ≤ (2 ^ g * w : ℕ) := by
    have : b * w + w ≤ 2 ^ g * w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
    exact_mod_cast this
  unfold place
  constructor
  · have : (0 : ℝ) ≤ ((b * w : ℕ) : ℝ) := by positivity
    linarith
  · linarith

theorem sample_mem {W : ℕ} (hW : 0 < W) (o x g : ℕ) :
    0 ≤ cutPlace W o x g ∧ cutPlace W o x g ≤ W - 1 := by
  have : (1 : ℝ) ≤ W := by exact_mod_cast hW
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **The pixels that are read exist**, and the weight of the second is in `[0, 1)`. -/
theorem corner_le {W : ℕ} (hW : 0 < W) (o x g : ℕ) :
    0 ≤ ⌊cutPlace W o x g⌋ ∧ ⌊cutPlace W o x g⌋ ≤ W - 1 ∧
      min ((W : ℤ) - 1) (⌊cutPlace W o x g⌋ + 1) ≤ W - 1 ∧
      0 ≤ Int.fract (cutPlace W o x g) ∧ Int.fract (cutPlace W o x g) < 1 := by
  obtain ⟨h1, h2⟩ := sample_mem hW o x g
  refine ⟨Int.floor_nonneg.2 h1, ?_, min_le_left _ _, Int.fract_nonneg _, Int.fract_lt_one _⟩
  have := (Int.floor_le (cutPlace W o x g)).trans h2
  exact_mod_cast this

/-- **The weights are multiples of `1 / 2^(g+1)`.** -/
theorem frac_dyadic (W o x g : ℕ) :
    ∃ n : ℕ, n < 2 ^ (g + 1) ∧ Int.fract (cutPlace W o x g) = n / 2 ^ (g + 1) := by
  have hp : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℤ, cutPlace W o x g = m / 2 ^ (g + 1) := by
    unfold cutPlace
    rcases max_cases (0 : ℝ) (min ((W : ℝ) - 1) (place o x g)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ⟨0, by simp⟩
    · rcases min_cases ((W : ℝ) - 1) (place o x g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact ⟨(W - 1) * 2 ^ (g + 1), by push_cast; field_simp⟩
      · refine ⟨o * 2 ^ (g + 1) + (2 * x + 1) - 2 ^ g, ?_⟩
        rw [place]; push_cast; rw [pow_succ]; field_simp
  have h2 : Int.fract (cutPlace W o x g) =
      ((m - ⌊cutPlace W o x g⌋ * 2 ^ (g + 1) : ℤ) : ℝ) / 2 ^ (g + 1) := by
    rw [Int.fract, hm]; push_cast; field_simp
  have h0 := Int.fract_nonneg (cutPlace W o x g)
  have h1 := Int.fract_lt_one (cutPlace W o x g)
  rw [h2] at h0 h1
  generalize m - ⌊cutPlace W o x g⌋ * 2 ^ (g + 1) = n at h0 h1 h2
  have hn : 0 ≤ n := by
    rw [le_div_iff₀ hp, zero_mul] at h0; exact_mod_cast h0
  have hn1 : n < 2 ^ (g + 1) := by
    rw [div_lt_one hp] at h1; exact_mod_cast h1
  lift n to ℕ using hn
  exact ⟨n, by exact_mod_cast hn1, by rw [h2]; push_cast; rfl⟩

/-- The four weights as whole numbers over `4^(g+1)`. -/
def weights (D i j : ℕ) : Fin 4 → ℕ := ![(D - i) * (D - j), i * (D - j), (D - i) * j, i * j]

/-- The weights of the four pixels add up to one. -/
theorem sum_weights {D i j : ℕ} (hi : i ≤ D) (hj : j ≤ D) : ∑ q, weights D i j q = D * D := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hj
  simp only [weights, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show i + a - i = a by omega, show i + a - j = b by omega]
  rw [hb]
  have : a + i = j + b := by omega
  nlinarith

/-- **What is left of the weights is nothing or at least `1 / 4^(g+1)`**: with `g ≤ 4` it is never
near the limit `10⁻⁹`. -/
theorem weight_gap {g : ℕ} (hg : g ≤ 4) (i j : ℕ) (valid : Finset (Fin 4)) :
    ((∑ q ∈ valid, weights (2 ^ (g + 1)) i j q : ℕ) : ℝ) / 4 ^ (g + 1) = 0 ∨
      1 / 10 ^ 9 < ((∑ q ∈ valid, weights (2 ^ (g + 1)) i j q : ℕ) : ℝ) / 4 ^ (g + 1) := by
  rcases Nat.eq_zero_or_pos (∑ q ∈ valid, weights (2 ^ (g + 1)) i j q) with h | h
  · left; rw [h]; simp
  · right
    have h1 : (1 : ℝ) ≤ (∑ q ∈ valid, weights (2 ^ (g + 1)) i j q : ℕ) := by exact_mod_cast h
    have h2 : (4 : ℝ) ^ (g + 1) ≤ 4 ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

/-! ### Tiles that are left out -/

/-- **A tile may be left out when its prediction is good enough**: if the prediction, rounded to
whole steps, is within `t` steps of the height, then what a reader shows by stretching the ancestor
without rounding is within `t + 1/2` steps. -/
theorem omitted_le {v : ℝ} {k : ℤ} {t : ℕ} (h : |k - roundUp v| ≤ t) : |(k : ℝ) - v| ≤ t + 1 / 2 := by
  have h1 := abs_sub_roundUp_le v
  have h2 : |(k : ℝ) - roundUp v| ≤ t := by exact_mod_cast h
  calc |(k : ℝ) - v| = |((k : ℝ) - roundUp v) - (v - roundUp v)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- The half cannot be left out: a prediction that rounds to the height may be half a step off. -/
theorem omitted_sharp : roundUp (-(1 / 2)) = 0 ∧ |((0 : ℤ) : ℝ) - -(1 / 2)| = 1 / 2 := by
  constructor
  · rw [roundUp]; norm_num
  · norm_num

/-- The orders that are held: all up to the root, then every `s`-th. -/
def Held (lo root s k : ℕ) : Prop := (lo ≤ k ∧ k ≤ root) ∨ ∃ j, k = root + j * s

/-- **The ancestor of a held order is held**, `s` orders up. -/
theorem held_ancestor {lo root s k : ℕ} (hl : lo ≤ root) (hk : Held lo root s k) (h : root < k) :
    s ≤ k ∧ Held lo root s (k - s) ∧ root ≤ k - s := by
  rcases hk with ⟨-, h2⟩ | ⟨j, rfl⟩
  · omega
  · cases j with
    | zero => omega
    | succ j =>
      have e : root + (j + 1) * s - s = root + j * s := by rw [Nat.succ_mul]; omega
      refine ⟨by rw [Nat.succ_mul]; omega, ?_, by rw [e]; omega⟩
      rw [e]; exact .inr ⟨j, rfl⟩

/-- A mask of one bit for each pixel fills whole bytes when the width is a power of two from `4`
on; for the widths `1` and `2` it does not. -/
theorem mask_bytes (m : ℕ) : 8 ∣ (2 ^ m) ^ 2 ↔ 2 ≤ m := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  omega

end Geodesy.Elevation.Predict
