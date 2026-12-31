import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Where two tiles meet

A tile keeps its points on a grid of `E` steps to a side (4096 as a rule).  A point near the edge is
kept by both neighbours, each counting from its own corner, so the second one sees `x - E` where the
first sees `x`.  The two pictures fit when rounding does not care about that shift.

* `round_neighbour`, `same_place`: **rounding halves up fits**, for every point and every `E`.
* `evenRound_neighbour`: halves to even fits when `E` is even; `evenRound_odd`: not when it is odd.
* `awayRound_neighbour_iff`: halves away from zero fits but for the halves.
* `cut_neighbour_iff`: **cutting the digits off never fits**, but for points on the grid: all points
  to the left of or above a tile move by one step against the neighbour.
* `segment_near`: a line between rounded points stays within half a step of the line it stands for.
* `seam_exact`: **lines cut on the seam itself meet**; `buffer_gap_le`, `buffer_gap`: lines cut out in
  the margin may miss each other there, by at most one step.
* `tee_gap`: a point on the middle of an edge may leave it when rounded, unless it is a point of both.
* `twice_rounded_le`, `twice_rounded_differs`: rounding at one zoom and again at the zoom above is not
  rounding once.
-/

namespace Geodesy.VectorTile

noncomputable section

/-! ### Four ways to round -/

/-- Cut the digits off, toward zero. -/
def cut (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

/-- To the nearest, halves away from zero. -/
def awayRound (x : ℝ) : ℤ := if 0 ≤ x then ⌊x + 1 / 2⌋ else ⌈x - 1 / 2⌉

/-- To the nearest, halves to the even one. -/
def evenRound (x : ℝ) : ℤ := if Int.fract x = 1 / 2 then 2 * ((⌊x⌋ + 1) / 2) else round x

/-- **Halves up: the neighbour, `k` tiles on, gets the same point.** -/
theorem round_neighbour (E k : ℤ) (x : ℝ) : round (x - E * k) = round x - E * k := by
  rw [← Int.cast_mul, round_sub_intCast]

/-- The place of a rounded point: tile and grid step, in tiles. -/
theorem same_place {E : ℤ} (hE : 0 < E) (t k : ℤ) (w : ℝ) :
    ((t + k : ℤ) : ℝ) + round ((w - (t + k : ℤ)) * E) / E = t + round ((w - t) * E) / E := by
  have hE' : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have e : (w - (t + k : ℤ)) * E = (w - t) * E - E * k := by push_cast; ring
  rw [e, round_neighbour]; push_cast; field_simp; ring

/-- The rounded point is within half a step of the point. -/
theorem place_near {E : ℤ} (hE : 0 < E) (t : ℤ) (w : ℝ) :
    |t + round ((w - t) * E) / E - w| ≤ 1 / (2 * E) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have h := abs_sub_round ((w - t) * E)
  have e : t + round ((w - t) * E) / E - w = -(((w - t) * E - round ((w - t) * E)) / E) := by
    field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos hE', div_le_div_iff₀ hE' (by positivity)]
  nlinarith

/-- **Halves to even: the same for an even number of steps to a side.** -/
theorem evenRound_neighbour {E : ℤ} (hE : 2 ∣ E) (k : ℤ) (x : ℝ) :
    evenRound (x - E * k) = evenRound x - E * k := by
  obtain ⟨m, rfl⟩ := hE
  unfold evenRound
  rw [← Int.cast_mul, Int.fract_sub_intCast, Int.floor_sub_intCast, round_sub_intCast]
  split_ifs
  · have : 2 * m * k = 2 * (m * k) := by ring
    rw [this]; omega
  · rfl

/-- With an odd number it moves some points. -/
theorem evenRound_odd : evenRound (3 / 2 - 1) ≠ evenRound (3 / 2) - 1 := by
  have h1 : ⌊(3 / 2 - 1 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have h2 : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  have f1 : Int.fract (3 / 2 - 1 : ℝ) = 1 / 2 := by rw [Int.fract, h1]; norm_num
  have f2 : Int.fract (3 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, h2]; norm_num
  rw [evenRound, evenRound, ite_eq_left f1, ite_eq_left f2, h1, h2]; decide

theorem ceil_eq_of_not_int {x : ℝ} (h : ¬ ∃ m : ℤ, x = m) : ⌈x⌉ = ⌊x⌋ + 1 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  have c : ((⌊x⌋ : ℤ) : ℝ) ≠ x := fun e => h ⟨_, e.symm⟩
  rw [Int.ceil_eq_iff]; push_cast
  exact ⟨by linarith [lt_of_le_of_ne a c], b.le⟩

/-- **Cutting the digits off: the neighbour gets the same point only on the grid.**  Here `x` is
inside the first tile, so it lies in the margin of the second. -/
theorem cut_neighbour_iff {E : ℤ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < E) :
    cut (x - E) = cut x - E ↔ ∃ m : ℤ, x = m := by
  rw [cut, cut, ite_eq_right (by linarith), ite_eq_left h0, Int.ceil_sub_intCast]
  constructor
  · intro h
    by_contra hc
    rw [ceil_eq_of_not_int hc] at h; omega
  · rintro ⟨m, rfl⟩; rw [Int.ceil_intCast, Int.floor_intCast]

/-- And it is one step off everywhere else. -/
theorem cut_neighbour {E : ℤ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < E) (h : ¬ ∃ m : ℤ, x = m) :
    cut (x - E) = cut x - E + 1 := by
  rw [cut, cut, ite_eq_right (by linarith), ite_eq_left h0, Int.ceil_sub_intCast, ceil_eq_of_not_int h]
  ring

/-- **Halves away from zero: the same but for the halves.** -/
theorem awayRound_neighbour_iff {E : ℤ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < E) :
    awayRound (x - E) = awayRound x - E ↔ ¬ ∃ m : ℤ, x + 1 / 2 = m := by
  have e : x - E - 1 / 2 = x + 1 / 2 - ((E + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [awayRound, awayRound, ite_eq_right (by linarith), ite_eq_left h0, e, Int.ceil_sub_intCast]
  constructor
  · rintro h ⟨m, hm⟩
    rw [hm, Int.ceil_intCast, Int.floor_intCast] at h; omega
  · intro h; rw [ceil_eq_of_not_int h]; ring

/-! ### Lines -/

/-- The height of a line at the part `s` of the way. -/
def along (a b s : ℝ) : ℝ := (1 - s) * a + s * b

/-- **A line between moved ends stays as near as its ends.** -/
theorem segment_near {a b a' b' s δ : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : |a' - a| ≤ δ)
    (hb : |b' - b| ≤ δ) : |along a' b' s - along a b s| ≤ δ := by
  rw [abs_le] at *
  unfold along
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 hb.1), mul_nonneg h0 (sub_nonneg.2 hb.2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.2)]

/-- With rounded ends, within half a step. -/
theorem rounded_segment_near {a b s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |along (round a) (round b) s - along a b s| ≤ 1 / 2 :=
  segment_near h0 h1 (by rw [abs_sub_comm]; exact abs_sub_round a) (by rw [abs_sub_comm]; exact abs_sub_round b)

/-- **Cut on the seam, the two halves of a line meet there**: both tiles round the same height.
Nothing is left to prove once the cut point is the same number for both. -/
theorem seam_exact (a b c : ℝ) :
    along (round a) (round c) 1 = along (round c) (round b) 0 := by simp [along]

/-- **Cut out in the margin, they miss each other by at most one step.** -/
theorem buffer_gap_le {a b c d s t y : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (h1 : along a b s = y) (h2 : along c d t = y) :
    |along (round a) (round b) s - along (round c) (round d) t| ≤ 1 := by
  have p := rounded_segment_near (a := a) (b := b) hs.1 hs.2
  have q := rounded_segment_near (a := c) (b := d) ht.1 ht.2
  rw [h1, abs_le] at p
  rw [h2, abs_le] at q
  rw [abs_le]
  constructor <;> linarith [p.1, p.2, q.1, q.2]

/-- **And they do**: the line `y = x / 10` from `x = 0` to `8`, the seam at `4`, a margin of `1`.  The
first tile keeps `0` to `5` and draws `4/5` on the seam, the second keeps `3` to `8` and draws
`1/5`. -/
theorem buffer_gap : along (0 / 10) (5 / 10) (4 / 5) = (4 / 10 : ℝ) ∧
    along (3 / 10) (8 / 10) (1 / 5) = (4 / 10 : ℝ) ∧
    along (round (0 / 10 : ℝ)) (round (5 / 10 : ℝ)) (4 / 5) = 4 / 5 ∧
    along (round (3 / 10 : ℝ)) (round (8 / 10 : ℝ)) (1 / 5) = 1 / 5 := by
  have r0 : round (0 / 10 : ℝ) = 0 := by simp
  have r5 : round (5 / 10 : ℝ) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  have r3 : round (3 / 10 : ℝ) = 0 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  have r8 : round (8 / 10 : ℝ) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [r0, r5, r3, r8]
  unfold along
  norm_num

/-- **A point in the middle of an edge may leave it**: `(1, 1/2)` is on the edge from `(0, 0)` to
`(2, 1)`, whose ends are on the grid, and is rounded to `(1, 1)`, which is not. -/
theorem tee_gap : along 0 1 (1 / 2) = (1 / 2 : ℝ) ∧ (round (1 / 2 : ℝ) : ℝ) ≠ along 0 1 (1 / 2) := by
  have : round (1 / 2 : ℝ) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [this]; unfold along; norm_num

/-! ### From zoom to zoom -/

/-- Rounded on the finer grid and then on the coarser one, a point is within three quarters of a
step. -/
theorem twice_rounded_le (x : ℝ) : |(round ((round (2 * x) : ℝ) / 2) : ℝ) - x| ≤ 3 / 4 := by
  have a := abs_le.1 (abs_sub_round (2 * x))
  have b := abs_le.1 (abs_sub_round ((round (2 * x) : ℝ) / 2))
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **It is not the point rounded once**: `1/4` goes to `1` instead of `0`. -/
theorem twice_rounded_differs : round ((round (2 * (1 / 4 : ℝ)) : ℝ) / 2) = 1 ∧ round (1 / 4 : ℝ) = 0 := by
  have h : round (2 * (1 / 4 : ℝ)) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [h]
  constructor <;> · rw [round_eq, Int.floor_eq_iff]; norm_num

end

end Geodesy.VectorTile
