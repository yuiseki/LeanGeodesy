import LeanGeodesy.Tiles.Morton
import Mathlib.Tactic.Linarith

/-!
# Morton range queries in 2D, and the 3D Morton code

`Tiles.Morton` proves that the 2D Morton code is a bijection, interleaves the
bits of the column and the row, and divides by 4 to the parent. This file
adds what a key-value or Parquet range query relies on, and the same theory
in three dimensions (column, row and a height bin), the key design of
`morton3d` in study-cng-spatial-index.

**2D range queries.**

* `morton_mono`: the Morton code is monotone in each coordinate, so every
  tile of the box `[x₀, x₁] × [y₀, y₁]` has its code in
  `[morton x₀ y₀, morton x₁ y₁]` (`morton_mem_box_range`): one `BETWEEN`
  scan finds every candidate.
* `morton_box_range_not_exact`: the converse fails, the range can contain
  codes of tiles outside the box, so the scan needs a filter (or a split into
  several ranges).
* `morton_lt_two_pow_64`: up to zoom 32 the code fits an unsigned 64-bit key.

**3D Morton.** `morton3 z x y h` interleaves the bits of `x`, `y`, `h`
(`morton3_eq_interleave`: bit `i` of `x`, `y`, `h` goes to `3i`, `3i + 1`,
`3i + 2`).

* `morton3Equiv`: a bijection `Fin (2^z)³ ≃ Fin (8^z)`, with the explicit
  decoder `morton3Decode`;
* `morton3_div_eight`, `morton3_mod_eight`: dividing by 8 gives the parent
  (the octree cell with halved coordinates), the remainder is the child digit;
  `morton3_div_eight_pow`: dividing by `8^k` gives the ancestor `k` levels up;
* `morton3_descends_iff`: the descendants of a cell are exactly
  the codes of one interval `[c · 8^k, (c + 1) · 8^k)`;
* `morton3_mono`, `morton3_mem_box_range`: monotone in each coordinate, so a
  3D box query is one `BETWEEN` scan plus a filter;
* `morton3_lt_two_pow_63`: up to level 21 the code fits a 64-bit key.
-/

namespace Geodesy.Tiles

/-! ### 2D range queries -/

theorem morton_lt : (z x y : ℕ) → x < 2 ^ z → y < 2 ^ z → morton z x y < 4 ^ z
  | 0, _, _, _, _ => by simp [morton]
  | z + 1, x, y, hx, hy => by
    have ih := morton_lt z (x / 2) (y / 2) (by rw [pow_succ] at hx; omega)
      (by rw [pow_succ] at hy; omega)
    have := childDigit_lt x y
    rw [morton, pow_succ]
    omega

/-- **The Morton code is monotone in each coordinate.** -/
theorem morton_mono : (z x y x' y' : ℕ) → x ≤ x' → y ≤ y' → x' < 2 ^ z → y' < 2 ^ z →
    morton z x y ≤ morton z x' y'
  | 0, _, _, _, _, _, _, _, _ => by simp [morton]
  | z + 1, x, y, x', y', hx, hy, hx', hy' => by
    have bx : x' / 2 < 2 ^ z := by rw [pow_succ] at hx'; omega
    have by' : y' / 2 < 2 ^ z := by rw [pow_succ] at hy'; omega
    have ih := morton_mono z (x / 2) (y / 2) (x' / 2) (y' / 2) (Nat.div_le_div_right hx)
      (Nat.div_le_div_right hy) bx by'
    have h1 := childDigit_lt x y
    have h2 := childDigit_lt x' y'
    simp only [morton]
    rcases Nat.lt_or_eq_of_le ih with h | h
    · omega
    · have e := congrArg (mortonDecode z) h
      rw [mortonDecode_morton z _ _ (by omega) (by omega),
        mortonDecode_morton z _ _ bx by'] at e
      simp only [Prod.mk.injEq] at e
      unfold childDigit
      omega

/-- **A box query is one range**: every tile of the box has its code between
the codes of the two corners. -/
theorem morton_mem_box_range {z x₀ y₀ x₁ y₁ x y : ℕ} (hx₁ : x₁ < 2 ^ z) (hy₁ : y₁ < 2 ^ z)
    (hx : x₀ ≤ x ∧ x ≤ x₁) (hy : y₀ ≤ y ∧ y ≤ y₁) :
    morton z x₀ y₀ ≤ morton z x y ∧ morton z x y ≤ morton z x₁ y₁ :=
  ⟨morton_mono z _ _ _ _ hx.1 hy.1 (by omega) (by omega),
    morton_mono z _ _ _ _ hx.2 hy.2 hx₁ hy₁⟩

/-- **The range is not exact**: for the box `{0} × [0, 1]` at zoom 1 the range
`[morton 0 0, morton 0 1] = [0, 2]` contains `1`, the code of `(1, 0)`, which is
outside the box. -/
theorem morton_box_range_not_exact :
    morton 1 0 0 ≤ morton 1 1 0 ∧ morton 1 1 0 ≤ morton 1 0 1 ∧ ¬ (1 ≤ 0) := by decide

/-- Up to zoom 32 the 2D Morton code fits an unsigned 64-bit integer. -/
theorem morton_lt_two_pow_64 {z x y : ℕ} (hz : z ≤ 32) (hx : x < 2 ^ z) (hy : y < 2 ^ z) :
    morton z x y < 2 ^ 64 := by
  have h := morton_lt z x y hx hy
  have : 4 ^ z ≤ 2 ^ 64 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### The 3D Morton code -/

/-- The child digit of an octree cell: the low bits of `x`, `y`, `h`. -/
def childDigit3 (x y h : ℕ) : ℕ := 4 * (h % 2) + 2 * (y % 2) + x % 2

theorem childDigit3_lt (x y h : ℕ) : childDigit3 x y h < 8 := by unfold childDigit3; omega

/-- The 3D Morton code: eight times the parent's code plus the child digit. -/
def morton3 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | z + 1, x, y, h => 8 * morton3 z (x / 2) (y / 2) (h / 2) + childDigit3 x y h

/-- Decoding a 3D Morton code. -/
def morton3Decode : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (0, 0, 0)
  | z + 1, c =>
    let p := morton3Decode z (c / 8)
    (2 * p.1 + c % 8 % 2, 2 * p.2.1 + c % 8 / 2 % 2, 2 * p.2.2 + c % 8 / 4)

theorem morton3_lt : (z x y h : ℕ) → x < 2 ^ z → y < 2 ^ z → h < 2 ^ z → morton3 z x y h < 8 ^ z
  | 0, _, _, _, _, _, _ => by simp [morton3]
  | z + 1, x, y, h, hx, hy, hh => by
    have ih := morton3_lt z (x / 2) (y / 2) (h / 2) (by rw [pow_succ] at hx; omega)
      (by rw [pow_succ] at hy; omega) (by rw [pow_succ] at hh; omega)
    have := childDigit3_lt x y h
    rw [morton3, pow_succ]
    omega

theorem morton3_div_eight (z x y h : ℕ) :
    morton3 (z + 1) x y h / 8 = morton3 z (x / 2) (y / 2) (h / 2) := by
  have := childDigit3_lt x y h
  simp only [morton3]
  omega

theorem morton3_mod_eight (z x y h : ℕ) : morton3 (z + 1) x y h % 8 = childDigit3 x y h := by
  have := childDigit3_lt x y h
  simp only [morton3]
  omega

theorem morton3Decode_morton3 : (z x y h : ℕ) → x < 2 ^ z → y < 2 ^ z → h < 2 ^ z →
    morton3Decode z (morton3 z x y h) = (x, y, h)
  | 0, x, y, h, hx, hy, hh => by
    simp only [pow_zero] at hx hy hh
    simp [morton3Decode]
    omega
  | z + 1, x, y, h, hx, hy, hh => by
    have ih := morton3Decode_morton3 z (x / 2) (y / 2) (h / 2) (by rw [pow_succ] at hx; omega)
      (by rw [pow_succ] at hy; omega) (by rw [pow_succ] at hh; omega)
    simp only [morton3Decode, morton3_div_eight, morton3_mod_eight, ih, childDigit3,
      Prod.mk.injEq]
    omega

theorem morton3Decode_lt : (z c : ℕ) → (morton3Decode z c).1 < 2 ^ z ∧
    (morton3Decode z c).2.1 < 2 ^ z ∧ (morton3Decode z c).2.2 < 2 ^ z
  | 0, _ => by simp [morton3Decode]
  | z + 1, c => by
    have ih := morton3Decode_lt z (c / 8)
    simp only [morton3Decode, pow_succ]
    omega

theorem morton3_morton3Decode : (z c : ℕ) → c < 8 ^ z →
    morton3 z (morton3Decode z c).1 (morton3Decode z c).2.1 (morton3Decode z c).2.2 = c
  | 0, c, hc => by simp at hc; simp [morton3, hc]
  | z + 1, c, hc => by
    have ih := morton3_morton3Decode z (c / 8) (by rw [pow_succ] at hc; omega)
    simp only [morton3Decode, morton3, childDigit3]
    have e1 : (2 * (morton3Decode z (c / 8)).1 + c % 8 % 2) / 2 = (morton3Decode z (c / 8)).1 := by
      omega
    have e2 : (2 * (morton3Decode z (c / 8)).2.1 + c % 8 / 2 % 2) / 2 =
        (morton3Decode z (c / 8)).2.1 := by omega
    have e3 : (2 * (morton3Decode z (c / 8)).2.2 + c % 8 / 4) / 2 =
        (morton3Decode z (c / 8)).2.2 := by omega
    rw [e1, e2, e3, ih]
    omega

/-- An octree cell at level `z`. -/
abbrev Cell3 (z : ℕ) := Fin (2 ^ z) × Fin (2 ^ z) × Fin (2 ^ z)

/-- **The 3D Morton code is a bijection** from the cells of level `z` onto
`Fin (8^z)`. -/
def morton3Equiv (z : ℕ) : Cell3 z ≃ Fin (8 ^ z) where
  toFun t := ⟨morton3 z t.1 t.2.1 t.2.2, morton3_lt z _ _ _ t.1.2 t.2.1.2 t.2.2.2⟩
  invFun c := (⟨_, (morton3Decode_lt z c).1⟩, ⟨_, (morton3Decode_lt z c).2.1⟩,
    ⟨_, (morton3Decode_lt z c).2.2⟩)
  left_inv := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨h, hh⟩⟩
    have := morton3Decode_morton3 z x y h hx hy hh
    exact Prod.ext (Fin.ext (congrArg Prod.fst this))
      (Prod.ext (Fin.ext (congrArg (·.2.1) this)) (Fin.ext (congrArg (·.2.2) this)))
  right_inv c := Fin.ext (morton3_morton3Decode z c c.2)

theorem card_cell3 (z : ℕ) : Fintype.card (Cell3 z) = 8 ^ z := by
  rw [Fintype.card_congr (morton3Equiv z), Fintype.card_fin]

/-- Dividing by `8^k` gives the ancestor `k` levels up. -/
theorem morton3_div_eight_pow (z : ℕ) : (k x y h : ℕ) →
    morton3 (z + k) x y h / 8 ^ k = morton3 z (x / 2 ^ k) (y / 2 ^ k) (h / 2 ^ k)
  | 0, x, y, h => by simp
  | k + 1, x, y, h => by
    rw [show z + (k + 1) = z + k + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
      morton3_div_eight, morton3_div_eight_pow z k, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']

/-- The interval form: a cell of level `z + k` descends from the cell with
code `c` at level `z` exactly when its code lies in `[c · 8^k, (c + 1) · 8^k)`. -/
theorem morton3_descends_iff (z k : ℕ) {x y h x₀ y₀ h₀ : ℕ} (hx : x < 2 ^ (z + k))
    (hy : y < 2 ^ (z + k)) (hh : h < 2 ^ (z + k)) (hx₀ : x₀ < 2 ^ z) (hy₀ : y₀ < 2 ^ z)
    (hh₀ : h₀ < 2 ^ z) :
    (x / 2 ^ k = x₀ ∧ y / 2 ^ k = y₀ ∧ h / 2 ^ k = h₀) ↔
      morton3 z x₀ y₀ h₀ * 8 ^ k ≤ morton3 (z + k) x y h ∧
        morton3 (z + k) x y h < (morton3 z x₀ y₀ h₀ + 1) * 8 ^ k := by
  have h8 : 0 < 8 ^ k := pow_pos (by norm_num) k
  have hdiv : x / 2 ^ k < 2 ^ z ∧ y / 2 ^ k < 2 ^ z ∧ h / 2 ^ k < 2 ^ z := by
    have h2 : 0 < 2 ^ k := pow_pos (by norm_num) k
    refine ⟨?_, ?_, ?_⟩ <;> rw [Nat.div_lt_iff_lt_mul h2, ← pow_add] <;> assumption
  have key : ∀ a c : ℕ, a / 8 ^ k = c ↔ c * 8 ^ k ≤ a ∧ a < (c + 1) * 8 ^ k := by
    intro a c
    constructor
    · rintro rfl
      refine ⟨Nat.div_mul_le_self a _, ?_⟩
      have := Nat.lt_mul_div_succ a h8
      linarith
    · rintro ⟨h1, h2⟩
      exact Nat.div_eq_of_lt_le h1 h2
  rw [← key, morton3_div_eight_pow]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; rfl
  · intro e
    have := congrArg (morton3Decode z) e
    rw [morton3Decode_morton3 z _ _ _ hdiv.1 hdiv.2.1 hdiv.2.2,
      morton3Decode_morton3 z _ _ _ hx₀ hy₀ hh₀] at this
    simpa [Prod.mk.injEq] using this

/-- **The 3D Morton code is monotone in each coordinate.** -/
theorem morton3_mono : (z x y h x' y' h' : ℕ) → x ≤ x' → y ≤ y' → h ≤ h' →
    x' < 2 ^ z → y' < 2 ^ z → h' < 2 ^ z → morton3 z x y h ≤ morton3 z x' y' h'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [morton3]
  | z + 1, x, y, h, x', y', h', hx, hy, hh, hx', hy', hh' => by
    have bx : x' / 2 < 2 ^ z := by rw [pow_succ] at hx'; omega
    have by' : y' / 2 < 2 ^ z := by rw [pow_succ] at hy'; omega
    have bh : h' / 2 < 2 ^ z := by rw [pow_succ] at hh'; omega
    have ih := morton3_mono z (x / 2) (y / 2) (h / 2) (x' / 2) (y' / 2) (h' / 2)
      (Nat.div_le_div_right hx) (Nat.div_le_div_right hy) (Nat.div_le_div_right hh) bx by' bh
    have h1 := childDigit3_lt x y h
    have h2 := childDigit3_lt x' y' h'
    simp only [morton3]
    rcases Nat.lt_or_eq_of_le ih with hl | he
    · omega
    · have e := congrArg (morton3Decode z) he
      rw [morton3Decode_morton3 z _ _ _ (by omega) (by omega) (by omega),
        morton3Decode_morton3 z _ _ _ bx by' bh] at e
      simp only [Prod.mk.injEq] at e
      unfold childDigit3
      omega

/-- **A 3D box query is one range.** -/
theorem morton3_mem_box_range {z x₀ y₀ h₀ x₁ y₁ h₁ x y h : ℕ} (hx₁ : x₁ < 2 ^ z)
    (hy₁ : y₁ < 2 ^ z) (hh₁ : h₁ < 2 ^ z) (hx : x₀ ≤ x ∧ x ≤ x₁) (hy : y₀ ≤ y ∧ y ≤ y₁)
    (hh : h₀ ≤ h ∧ h ≤ h₁) :
    morton3 z x₀ y₀ h₀ ≤ morton3 z x y h ∧ morton3 z x y h ≤ morton3 z x₁ y₁ h₁ :=
  ⟨morton3_mono z _ _ _ _ _ _ hx.1 hy.1 hh.1 (by omega) (by omega) (by omega),
    morton3_mono z _ _ _ _ _ _ hx.2 hy.2 hh.2 hx₁ hy₁ hh₁⟩

/-- The 3D range is not exact either: in the box `{0} × {0} × [0, 1]` at
level 1, the range `[0, 4]` contains the codes of `(1, 0, 0)`, `(0, 1, 0)` and
`(1, 1, 0)`. -/
theorem morton3_box_range_not_exact :
    morton3 1 0 0 0 = 0 ∧ morton3 1 0 0 1 = 4 ∧ morton3 1 1 0 0 = 1 ∧ morton3 1 0 1 0 = 2 ∧
      morton3 1 1 1 0 = 3 := by decide

/-- **Bit interleaving**: bit `i` of `x`, `y`, `h` goes to bit `3i`, `3i + 1`,
`3i + 2` of the code. -/
theorem morton3_eq_interleave : (z x y h : ℕ) →
    morton3 z x y h = ∑ i ∈ Finset.range z,
      (x / 2 ^ i % 2 * 8 ^ i + y / 2 ^ i % 2 * (2 * 8 ^ i) + h / 2 ^ i % 2 * (4 * 8 ^ i))
  | 0, x, y, h => by simp [morton3]
  | z + 1, x, y, h => by
    rw [morton3, morton3_eq_interleave z (x / 2) (y / 2) (h / 2), Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one, pow_succ, Finset.mul_sum, childDigit3]
    have hs : ∀ i ∈ Finset.range z,
        8 * (x / 2 / 2 ^ i % 2 * 8 ^ i + y / 2 / 2 ^ i % 2 * (2 * 8 ^ i) +
          h / 2 / 2 ^ i % 2 * (4 * 8 ^ i)) =
        x / (2 ^ i * 2) % 2 * (8 ^ i * 8) + y / (2 ^ i * 2) % 2 * (2 * (8 ^ i * 8)) +
          h / (2 ^ i * 2) % 2 * (4 * (8 ^ i * 8)) := by
      intro i _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        mul_comm 2 (2 ^ i)]
      ring
    rw [Finset.sum_congr rfl hs]
    ring

/-- Up to level 21 the 3D Morton code fits a 64-bit key (below `2^63`). -/
theorem morton3_lt_two_pow_63 {z x y h : ℕ} (hz : z ≤ 21) (hx : x < 2 ^ z) (hy : y < 2 ^ z)
    (hh : h < 2 ^ z) : morton3 z x y h < 2 ^ 63 := by
  have h1 := morton3_lt z x y h hx hy hh
  have : 8 ^ z ≤ 2 ^ 63 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end Geodesy.Tiles
