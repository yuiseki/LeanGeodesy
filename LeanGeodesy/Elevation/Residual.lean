import Mathlib

/-!
# Elevations as differences from a coarser tile

A height is rounded to whole steps of `u` metres, a prediction is subtracted, and the difference
is rounded to multiples of the odd number `2 t + 1`.  The reader adds the prediction back.

* `abs_sub_decode_le`: the error is at most `t` steps, whatever the prediction is.
* `abs_height_sub_le`: with the rounding to a step, at most `(t + 1/2) u` metres.
* `abs_chain_le`: **the error does not grow from level to level**, when every tile is predicted
  from the tiles *as the reader decodes them*.
* `openLoop_error`: if the writer predicts from the original heights instead, the errors add up:
  `n` levels can be `n t` steps off.
* `zigzag_unzigzag`, `unzigzag_zigzag`, `readVarint_writeVarint`: signed numbers and variable-length
  numbers come back as they were.
-/

namespace Geodesy.Elevation

/-- To the nearest whole number, halves up. -/
noncomputable def roundUp (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

theorem abs_sub_roundUp_le (x : ℝ) : |x - roundUp x| ≤ 1 / 2 := by
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  rw [roundUp, abs_le]
  constructor <;> linarith

/-- The way programs write it. -/
theorem roundUp_eq (x : ℝ) :
    roundUp x = if 1 / 2 ≤ x - ⌊x⌋ then ⌊x⌋ + 1 else ⌊x⌋ := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rw [roundUp]
  split_ifs with h
  · rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · rw [Int.floor_eq_iff]
    constructor <;> linarith

/-- The multiple of `2 t + 1` that is written for the difference `r`. -/
noncomputable def quantum (t : ℕ) (r : ℤ) : ℤ := roundUp ((r : ℝ) / (2 * t + 1))

/-- **An odd step loses at most `t`.** -/
theorem abs_sub_quantum_le (t : ℕ) (r : ℤ) : |r - quantum t r * (2 * t + 1)| ≤ t := by
  have h := abs_sub_roundUp_le ((r : ℝ) / (2 * t + 1))
  have hp : (0 : ℝ) < 2 * t + 1 := by positivity
  have h2 : |(r : ℝ) - quantum t r * (2 * t + 1)| ≤ t + 1 / 2 := by
    have e : (r : ℝ) - quantum t r * (2 * t + 1) =
        ((r : ℝ) / (2 * t + 1) - roundUp ((r : ℝ) / (2 * t + 1))) * (2 * t + 1) := by
      rw [quantum]; field_simp
    rw [e, abs_mul, abs_of_pos hp]
    nlinarith
  have h3 : ((|r - quantum t r * (2 * t + 1)| : ℤ) : ℝ) < (t + 1 : ℤ) := by
    push_cast
    linarith
  exact Int.lt_add_one_iff.1 (by exact_mod_cast h3)

/-- What a reader makes of a height of `k` steps, given the prediction `p`. -/
noncomputable def decode (t : ℕ) (p k : ℤ) : ℤ := p + quantum t (k - p) * (2 * t + 1)

/-- The error does not depend on how good the prediction is. -/
theorem abs_sub_decode_le (t : ℕ) (p k : ℤ) : |k - decode t p k| ≤ t := by
  have := abs_sub_quantum_le t (k - p)
  rwa [decode, ← sub_sub]

/-- Without tolerance nothing is lost after the rounding to a step. -/
theorem decode_zero (p k : ℤ) : decode 0 p k = k := by
  have := abs_sub_decode_le 0 p k
  rw [Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at this
  exact this.symm

/-- **The error in metres.** -/
theorem abs_height_sub_le {u : ℝ} (hu : 0 < u) (t : ℕ) (p : ℤ) (h : ℝ) :
    |h - decode t p (roundUp (h / u)) * u| ≤ (t + 1 / 2) * u := by
  have h1 := abs_sub_roundUp_le (h / u)
  have h2 : |((roundUp (h / u) : ℤ) : ℝ) - decode t p (roundUp (h / u))| ≤ t := by
    exact_mod_cast abs_sub_decode_le t p (roundUp (h / u))
  have e : h - decode t p (roundUp (h / u)) * u = ((h / u - roundUp (h / u)) +
      ((roundUp (h / u) : ℤ) - decode t p (roundUp (h / u)))) * u := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos hu]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hu.le

/-! ## From level to level -/

/-- The decoded heights level by level: each is predicted by any rule `f` from the one decoded
before it. -/
noncomputable def chain (t : ℕ) (f : ℕ → ℤ → ℤ) (k : ℕ → ℤ) : ℕ → ℤ
  | 0 => decode t 0 (k 0)
  | n + 1 => decode t (f n (chain t f k n)) (k (n + 1))

/-- **No drift**: at every level the error is at most `t` steps. -/
theorem abs_chain_le (t : ℕ) (f : ℕ → ℤ → ℤ) (k : ℕ → ℤ) (n : ℕ) :
    |k n - chain t f k n| ≤ t := by
  cases n <;> exact abs_sub_decode_le t _ _

/-- What a reader gets when the writer took the differences from the *original* height above. -/
noncomputable def openLoop (t : ℕ) (k : ℕ → ℤ) : ℕ → ℤ
  | 0 => decode t 0 (k 0)
  | n + 1 => openLoop t k n + quantum t (k (n + 1) - k n) * (2 * t + 1)

/-- **Predicting from the originals drifts**: heights rising by `t` steps a level are never seen
to rise. -/
theorem openLoop_error (t n : ℕ) : openLoop t (fun n => n * t) n = 0 := by
  have h : quantum t t = 0 := by
    have hp : (0 : ℝ) < 2 * t + 1 := by positivity
    rw [quantum, roundUp, Int.floor_eq_iff]
    push_cast
    constructor
    · positivity
    · have : (t : ℝ) / (2 * t + 1) < 1 / 2 := by
        rw [div_lt_iff₀ hp]; linarith
      linarith
  induction n with
  | zero =>
    have h0 : quantum t 0 = 0 := by simp [quantum, roundUp]; norm_num
    simp [openLoop, decode, h0]
  | succ n ih =>
    rw [openLoop, ih, show ((n + 1 : ℕ) : ℤ) * t - (n : ℤ) * t = t by push_cast; ring, h]
    simp

/-! ## Writing whole numbers -/

/-- `0, -1, 1, -2, 2, …` become `0, 1, 2, 3, 4, …`. -/
def zigzag (q : ℤ) : ℕ := if 0 ≤ q then (2 * q).toNat else (-2 * q - 1).toNat

/-- Back again. -/
def unzigzag (n : ℕ) : ℤ := if n % 2 = 0 then n / 2 else -((n + 1) / 2)

theorem unzigzag_zigzag (q : ℤ) : unzigzag (zigzag q) = q := by
  unfold unzigzag zigzag
  split_ifs <;> omega

theorem zigzag_unzigzag (n : ℕ) : zigzag (unzigzag n) = n := by
  unfold unzigzag zigzag
  split_ifs <;> omega

/-- Small differences of either sign give small numbers. -/
theorem zigzag_le (q : ℤ) : (zigzag q : ℤ) ≤ 2 * |q| := by
  unfold zigzag
  split_ifs with h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Seven bits a byte, the lowest first; the bytes that are not the last are raised by 128. -/
def writeVarint (n : ℕ) : List ℕ :=
  if n < 128 then [n] else (n % 128 + 128) :: writeVarint (n / 128)

/-- Read one number and return what follows it. -/
def readVarint : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: l => if b < 128 then some (b, l) else
      (readVarint l).map fun r => (b - 128 + 128 * r.1, r.2)

/-- **A number is read back**, and exactly its bytes are used. -/
theorem readVarint_writeVarint (n : ℕ) (l : List ℕ) :
    readVarint (writeVarint n ++ l) = some (n, l) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [writeVarint]
    split_ifs with h
    · simp [readVarint, h]
    · rw [List.cons_append, readVarint, ite_eq_right (by omega), ih _ (by omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      omega

/-- Every byte is a byte. -/
theorem writeVarint_lt (n : ℕ) : ∀ b ∈ writeVarint n, b < 256 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [writeVarint]
    split_ifs with h
    · simp; omega
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · exact ih _ (by omega) b hb

end Geodesy.Elevation
