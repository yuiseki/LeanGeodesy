import LeanGeodesy.H3.Aperture7
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Digits.Defs

/-!
# H3: twelve pentagons, cell counts, and the 64-bit index

* `twelve_pentagons`: **a map on the sphere whose vertices all have degree 3
  and whose faces are pentagons and hexagons has exactly 12 pentagons**, by
  Euler's formula `V - E + F = 2`. This is why H3 (whose cells' dual is such a
  map at every resolution) has 12 pentagons at every resolution, centred on
  the icosahedron's vertices.
* Under a pentagon H3 deletes the `K` sub-sequence: a digit sequence is valid
  when its first nonzero digit is not `K = 1` (`pentOK`). There are
  `pentCount r` such sequences with `6 · pentCount r = 5 · 7^r + 1`
  (`six_mul_pentCount`).
* `cellCount_eq`: with 110 hexagonal and 12 pentagonal base cells, **H3 has
  `2 + 120 · 7^r` cells at resolution `r`**: 122 at resolution 0 and
  569 707 381 193 162 at resolution 15 (`cellCount_zero`, `cellCount_fifteen`).
* `h3Index`: the 64-bit layout of a cell index: mode 1 at bit 59, the
  resolution in bits 52–55, the base cell in bits 45–51, and fifteen 3-bit
  digits (unused ones are 7). `h3Index_lt`: the index is below `2^63`, so the
  sign bit is 0; `h3Index_inj`: the index determines the resolution, the base
  cell and the digits (`digitCode` is the base-8 number of the fifteen
  digits, a bijection `digitEquiv`). `h3Index_example`: the index
  `0x8a2a1072b59ffff` is resolution 10, base cell 21.
-/

namespace Geodesy.H3

/-! ### Twelve pentagons -/

/-- **Euler's formula forces twelve pentagons.** -/
theorem twelve_pentagons {V E p h : ℕ} (hEuler : V + (p + h) = E + 2) (hV : 3 * V = 2 * E)
    (hE : 2 * E = 5 * p + 6 * h) : p = 12 := by
  omega

/-! ### Counting cells -/

/-- A digit sequence (coarsest first) is valid under a pentagon when its first
nonzero digit is not `K = 1`. -/
def pentOK : List (Fin 7) → Bool
  | [] => true
  | d :: t => if d = 0 then pentOK t else decide (d ≠ 1)

/-- The number of valid digit sequences of length `r` under a pentagon. -/
def pentCount (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r → Fin 7)).filter fun s => pentOK (List.ofFn s)).card

theorem pentCount_succ (r : ℕ) : pentCount (r + 1) = pentCount r + 5 * 7 ^ r := by
  unfold pentCount
  rw [Finset.card_filter, Finset.card_filter]
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => Fin 7).sum_comp]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.sum_prod_type, Fin.sum_univ_seven]
  simp only [pentOK]
  simp [Finset.sum_boole, Finset.card_univ]
  ring

/-- `6 · pentCount r = 5 · 7^r + 1`. -/
theorem six_mul_pentCount : (r : ℕ) → 6 * pentCount r = 5 * 7 ^ r + 1
  | 0 => by decide
  | r + 1 => by
    rw [pentCount_succ, mul_add, six_mul_pentCount r, pow_succ]
    ring

/-- The number of cells at resolution `r`: 110 hexagonal base cells with all
`7^r` digit sequences, and 12 pentagonal ones with the valid sequences. -/
def cellCount (r : ℕ) : ℕ := 110 * 7 ^ r + 12 * pentCount r

/-- **H3 has `2 + 120 · 7^r` cells at resolution `r`.** -/
theorem cellCount_eq (r : ℕ) : cellCount r = 2 + 120 * 7 ^ r := by
  have := six_mul_pentCount r
  unfold cellCount
  omega

theorem cellCount_zero : cellCount 0 = 122 := by rw [cellCount_eq]; norm_num

theorem cellCount_fifteen : cellCount 15 = 569707381193162 := by rw [cellCount_eq]; norm_num

/-- Each resolution has 7 times the cells of the previous one, less 12: the
twelve pentagons have six children, not seven. -/
theorem cellCount_succ (r : ℕ) : cellCount (r + 1) + 12 = 7 * cellCount r := by
  rw [cellCount_eq, cellCount_eq, pow_succ]
  ring

/-! ### The 64-bit index -/

/-- The fifteen digits (digit `i + 1` of H3 at position `i`) as one base-8
number, the first digit most significant. -/
def digitCode (ds : Fin 15 → Fin 8) : ℕ := (finFunctionFinEquiv (ds ∘ Fin.rev)).1

/-- The digits and their code are in bijection with `Fin (8^15)`. -/
def digitEquiv : (Fin 15 → Fin 8) ≃ Fin (8 ^ 15) :=
  (Equiv.arrowCongr (Fin.revPerm) (Equiv.refl _)).trans finFunctionFinEquiv

theorem digitCode_lt (ds : Fin 15 → Fin 8) : digitCode ds < 2 ^ 45 := by
  have := (finFunctionFinEquiv (ds ∘ Fin.rev)).2
  unfold digitCode
  norm_num at this ⊢
  exact this

theorem digitCode_injective : Function.Injective digitCode := by
  intro ds ds' h
  have h1 : finFunctionFinEquiv (ds ∘ Fin.rev) = finFunctionFinEquiv (ds' ∘ Fin.rev) := Fin.ext h
  have h2 := finFunctionFinEquiv.injective h1
  funext i
  have := congrFun h2 (Fin.rev i)
  simpa using this

/-- The H3 cell index (mode 1) of resolution `r`, base cell `bc` and digit
code `D`. -/
def h3Index (r bc D : ℕ) : ℕ := 2 ^ 59 + r * 2 ^ 52 + bc * 2 ^ 45 + D

/-- **The index fits below `2^63`.** -/
theorem h3Index_lt {r bc D : ℕ} (hr : r ≤ 15) (hbc : bc < 122) (hD : D < 2 ^ 45) :
    h3Index r bc D < 2 ^ 63 := by
  unfold h3Index
  have : r * 2 ^ 52 ≤ 15 * 2 ^ 52 := Nat.mul_le_mul_right _ hr
  have : bc * 2 ^ 45 ≤ 121 * 2 ^ 45 := Nat.mul_le_mul_right _ (by omega)
  norm_num at *
  omega

/-- **The index determines the resolution, the base cell and the digit code.** -/
theorem h3Index_inj {r bc D r' bc' D' : ℕ} (hbc : bc < 128) (hD : D < 2 ^ 45)
    (hbc' : bc' < 128) (hD' : D' < 2 ^ 45)
    (h : h3Index r bc D = h3Index r' bc' D') : r = r' ∧ bc = bc' ∧ D = D' := by
  unfold h3Index at h
  norm_num at h hD hD'
  omega

/-- A real index: `0x8a2a1072b59ffff` is mode 1, resolution 10, base cell 21,
digits `0 2 0 3 4 5 3 2 6 3` and five unused 7s. -/
theorem h3Index_example :
    h3Index 10 21 (Nat.ofDigits 8 [7, 7, 7, 7, 7, 3, 6, 2, 3, 5, 4, 3, 0, 2, 0]) =
      0x8a2a1072b59ffff := by
  norm_num [h3Index, Nat.ofDigits]

end Geodesy.H3
