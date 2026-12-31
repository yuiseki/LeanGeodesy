import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Which way a ring runs, and what is a hole

A vector tile tells an outer ring from a hole by the sign of its area alone.  A ring is a family of
points with a permutation `σ` that gives the next one; `area2` is twice the area.

* `area2_shift`, `area2_scale`: the same in every tile, and at every number of steps to a side.
* `area2_flip`: **turning the vertical axis over turns every outer ring into a hole**;
  `area2_reverse`: running the other way does too, so the two together change nothing.
* `abs_area2_sub_le`: rounding changes twice the area by at most the length of the ring (counted along
  the axes) and half the number of its points; `sign_kept`: **a ring with more area than that keeps
  its sign**.
* `rounded_to_hole`: **a small ring may change its sign when rounded**, so an outer ring becomes a hole;
  `rounded_to_nothing`: or lose its area.
* `classify_groups`: a reader that takes the sign of the first ring as "outer" gives the polygons back,
  for either direction of the vertical axis.
* `hole_to_polygon`, `hole_to_neighbour`: **when an outer ring has lost its area, such a reader takes
  its holes for a polygon, or for holes of the polygon before.**  `outer_lost`: rounding does this to
  a sound polygon.
-/

namespace Geodesy.VectorTile

open Finset

section Area

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)

/-- `x y' - y x'`. -/
def cross (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

/-- Twice the area of the ring that goes from `p i` to `p (σ i)`. -/
def area2 (p : ι → R × R) : R := ∑ i, cross (p i) (p (σ i))

theorem sum_next (f : ι → R) : ∑ i, f (σ i) = ∑ i, f i := Equiv.sum_comp σ f

/-- **The same counted from the corner of another tile.** -/
theorem area2_shift (p : ι → R × R) (c : R × R) : area2 σ (fun i => p i + c) = area2 σ p := by
  have h1 := sum_next σ fun i => (p i).1
  have h2 := sum_next σ fun i => (p i).2
  have e : ∀ i, cross (p i + c) (p (σ i) + c) = cross (p i) (p (σ i)) +
      (c.2 * ((p i).1 - (p (σ i)).1) + c.1 * ((p (σ i)).2 - (p i).2)) := by
    intro i; simp only [cross, Prod.fst_add, Prod.snd_add]; ring
  simp only [area2, e, sum_add_distrib, ← mul_sum, sum_sub_distrib, h1, h2, sub_self, mul_zero, add_zero]

theorem area2_scale (p : ι → R × R) (k : R) :
    area2 σ (fun i => (k * (p i).1, k * (p i).2)) = k ^ 2 * area2 σ p := by
  rw [area2, area2, mul_sum]
  exact sum_congr rfl fun i _ => by simp only [cross]; ring

/-- **The vertical axis turned over, from any height.** -/
theorem area2_flip (p : ι → R × R) (h : R) : area2 σ (fun i => ((p i).1, h - (p i).2)) = -area2 σ p := by
  have h1 := sum_next σ fun i => (p i).1
  have e : ∀ i, cross ((p i).1, h - (p i).2) ((p (σ i)).1, h - (p (σ i)).2) =
      -cross (p i) (p (σ i)) + h * ((p i).1 - (p (σ i)).1) := by intro i; simp only [cross]; ring
  simp only [area2, e, sum_add_distrib, ← mul_sum, sum_sub_distrib, h1, sub_self, mul_zero, add_zero,
    sum_neg_distrib]

/-- **The other way round.** -/
theorem area2_reverse (p : ι → R × R) : area2 σ.symm p = -area2 σ p := by
  rw [area2, ← Equiv.sum_comp σ, area2, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by simp only [cross, Equiv.symm_apply_apply]; ring

end Area

/-! ### Rounding -/

section Rounding

variable {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)

/-- The length of the ring counted along the axes. -/
def length1 (p : ι → ℝ × ℝ) : ℝ := ∑ i, (|(p (σ i)).1 - (p i).1| + |(p (σ i)).2 - (p i).2|)

theorem abs_cross_le {d q : ℝ × ℝ} (h1 : |d.1| ≤ 1 / 2) (h2 : |d.2| ≤ 1 / 2) :
    |cross d q| ≤ 1 / 2 * (|q.1| + |q.2|) := by
  have a : |d.1 * q.2| ≤ 1 / 2 * |q.2| := by rw [abs_mul]; gcongr
  have b : |d.2 * q.1| ≤ 1 / 2 * |q.1| := by rw [abs_mul]; gcongr
  calc |cross d q| ≤ |d.1 * q.2| + |d.2 * q.1| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **How much moving the points by half a step changes twice the area.** -/
theorem abs_area2_sub_le (p q : ι → ℝ × ℝ) (h : ∀ i, |(q i).1 - (p i).1| ≤ 1 / 2 ∧
    |(q i).2 - (p i).2| ≤ 1 / 2) :
    |area2 σ q - area2 σ p| ≤ length1 σ p + Fintype.card ι / 2 := by
  set d : ι → ℝ × ℝ := fun i => q i - p i with hd
  have hd1 : ∀ i, |(d i).1| ≤ 1 / 2 := fun i => (h i).1
  have hd2 : ∀ i, |(d i).2| ≤ 1 / 2 := fun i => (h i).2
  set D : ι → ℝ × ℝ := fun i => p (σ i) - p i with hD
  have key : area2 σ q - area2 σ p = ∑ i, (cross (d i) (D i) + cross (d (σ i)) (D i) +
      cross (d i) (d (σ i))) := by
    have t := sum_next σ fun i => cross (d i) (p i)
    have e : ∀ i, cross (q i) (q (σ i)) - cross (p i) (p (σ i)) = (cross (d i) (D i) +
        cross (d (σ i)) (D i) + cross (d i) (d (σ i))) +
        (cross (d i) (p i) - cross (d (σ i)) (p (σ i))) := by
      intro i; simp only [cross, hd, hD, Prod.fst_sub, Prod.snd_sub]; ring
    rw [area2, area2, ← sum_sub_distrib, sum_congr rfl fun i _ => e i, sum_add_distrib,
      sum_sub_distrib, t, sub_self, add_zero]
  rw [key, length1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have c : (Fintype.card ι : ℝ) / 2 = ∑ _i : ι, (1 / 2 : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [c, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have a1 := abs_cross_le (q := D i) (hd1 i) (hd2 i)
  have a2 := abs_cross_le (q := D i) (hd1 (σ i)) (hd2 (σ i))
  have a3 := abs_cross_le (q := d (σ i)) (hd1 i) (hd2 i)
  have a4 := hd1 (σ i)
  have a5 := hd2 (σ i)
  have b := abs_add_three (cross (d i) (D i)) (cross (d (σ i)) (D i)) (cross (d i) (d (σ i)))
  have e1 : |(D i).1| = |(p (σ i)).1 - (p i).1| := rfl
  have e2 : |(D i).2| = |(p (σ i)).2 - (p i).2| := rfl
  rw [← e1, ← e2]
  linarith

/-- The points on the grid. -/
noncomputable def snap (p : ι → ℝ × ℝ) (i : ι) : ℝ × ℝ := (round (p i).1, round (p i).2)

/-- **A ring with enough area keeps its sign when rounded.** -/
theorem sign_kept (p : ι → ℝ × ℝ) (h : length1 σ p + Fintype.card ι / 2 < area2 σ p) :
    0 < area2 σ (snap p) := by
  have := abs_le.1 (abs_area2_sub_le σ p (snap p) fun i =>
    ⟨by rw [abs_sub_comm]; exact abs_sub_round _, by rw [abs_sub_comm]; exact abs_sub_round _⟩)
  linarith [this.1]

end Rounding

theorem round_of {x : ℝ} {n : ℤ} (h : (n : ℝ) - 1 / 2 ≤ x ∧ x < n + 1 / 2) : round x = n := by
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith [h.1, h.2]

/-- Twice the area of a triangle. -/
theorem area2_three {R : Type*} [CommRing R] (a b c : R × R) :
    area2 (finRotate 3) ![a, b, c] = cross a b + cross b c + cross c a := by
  rw [area2, Fin.sum_univ_three]; rfl

theorem snap_three (a b c : ℝ × ℝ) : snap ![a, b, c] =
    ![((round a.1 : ℝ), (round a.2 : ℝ)), (round b.1, round b.2), (round c.1, round c.2)] := by
  funext i; fin_cases i <;> rfl

/-- **An outer ring becomes a hole**: a thin triangle that runs one way before rounding and the other
way after it. -/
theorem rounded_to_hole : ∃ p : Fin 3 → ℝ × ℝ,
    0 < area2 (finRotate 3) p ∧ area2 (finRotate 3) (snap p) < 0 := by
  refine ⟨![(0, 0), (2, 0.6), (1, 0.4)], ?_, ?_⟩
  · rw [area2_three]; norm_num [cross]
  · have a : round (0.6 : ℝ) = 1 := round_of (by norm_num)
    have b : round (0.4 : ℝ) = 0 := round_of (by norm_num)
    have c : round (2 : ℝ) = 2 := round_of (by norm_num)
    rw [snap_three, area2_three]
    simp only [a, b, c, round_zero, round_one]; norm_num [cross]

/-- Or it loses its area. -/
theorem rounded_to_nothing : ∃ p : Fin 3 → ℝ × ℝ,
    0 < area2 (finRotate 3) p ∧ area2 (finRotate 3) (snap p) = 0 := by
  refine ⟨![(0, 0), (0.4, 0), (0, 0.4)], ?_, ?_⟩
  · rw [area2_three]; norm_num [cross]
  · have a : round (0.4 : ℝ) = 0 := round_of (by norm_num)
    rw [snap_three, area2_three]
    simp only [a, round_zero]; norm_num [cross]

/-! ### Outer rings and holes -/

section Classify

variable {α : Type*} (area : α → ℤ)

/-- From the last ring to the first: holes that wait for their outer ring, and finished polygons.
Rings without area are passed over. -/
def gather (s : ℤ) : List α → List α × List (List α)
  | [] => ([], [])
  | a :: l => let r := gather s l
    if area a = 0 then r else if 0 < s * area a then ([], (a :: r.1) :: r.2) else (a :: r.1, r.2)

/-- What several readers do, though the specification fixes the sign: the first ring with an area says which sign is "outer"; a ring of that sign
begins a polygon, the others are holes of the polygon before. -/
def classify (l : List α) : List (List α) :=
  match l.find? (fun a => area a ≠ 0) with
  | none => []
  | some a => (gather area (area a).sign l).2

variable {area}

theorem gather_holes {s : ℤ} {hs l : List α} (h : ∀ a ∈ hs, s * area a < 0) :
    gather area s (hs ++ l) = (hs ++ (gather area s l).1, (gather area s l).2) := by
  induction hs with
  | nil => rfl
  | cons a hs ih =>
    have ha := h a List.mem_cons_self
    have h0 : area a ≠ 0 := fun e => by rw [e] at ha; simp at ha
    rw [List.cons_append, gather, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp only [h0, ↓reduceIte, not_lt.2 ha.le, List.cons_append]

theorem gather_groups {s : ℤ} (gs : List (α × List α))
    (h : ∀ g ∈ gs, 0 < s * area g.1 ∧ ∀ a ∈ g.2, s * area a < 0) :
    gather area s (gs.flatMap fun g => g.1 :: g.2) = ([], gs.map fun g => g.1 :: g.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := h g List.mem_cons_self
    have h0 : area g.1 ≠ 0 := fun e => by rw [e] at h1; simp at h1
    rw [List.flatMap_cons, List.cons_append, gather, gather_holes h2,
      ih fun g' hg => h g' (List.mem_cons_of_mem _ hg)]
    simp only [h0, ↓reduceIte, h1, List.append_nil, List.map_cons]

/-- **The polygons are given back**, whichever sign outer rings have (`s = 1` or `s = -1`), as long as
no ring has lost its area. -/
theorem classify_groups {s : ℤ} (hs : s = 1 ∨ s = -1) (gs : List (α × List α))
    (h : ∀ g ∈ gs, 0 < s * area g.1 ∧ ∀ a ∈ g.2, s * area a < 0) :
    classify area (gs.flatMap fun g => g.1 :: g.2) = gs.map fun g => g.1 :: g.2 := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    have h1 := (h g List.mem_cons_self).1
    have h0 : area g.1 ≠ 0 := fun e => by rw [e] at h1; simp at h1
    have hsign : (area g.1).sign = s := by
      rcases hs with rfl | rfl
      · exact Int.sign_eq_one_of_pos (by linarith)
      · exact Int.sign_eq_neg_one_of_neg (by linarith)
    have hf : ((g :: gs).flatMap fun g => g.1 :: g.2).find? (fun a => area a ≠ 0) = some g.1 := by
      rw [List.flatMap_cons, List.cons_append, List.find?_cons_of_pos (by simpa using h0)]
    rw [classify, hf]
    simp only [hsign, gather_groups _ h]

end Classify

/-- **An outer ring without area, then its hole: the hole is drawn as a polygon.**  Rings are given by
their areas here. -/
theorem hole_to_polygon : classify id [0, -4] = [[-4]] := by decide

/-- `q` is inside the triangle. -/
def InTriangle (a b c q : ℝ × ℝ) : Prop :=
  0 < cross (b - a) (q - a) ∧ 0 < cross (c - b) (q - b) ∧ 0 < cross (a - c) (q - c)

/-- **It happens to a sound polygon**: a triangle with a triangular hole inside it.  Rounded, the
outer ring has no area and the hole still has some. -/
theorem outer_lost : ∃ a b c u v w : ℝ × ℝ,
    (InTriangle a b c u ∧ InTriangle a b c v ∧ InTriangle a b c w) ∧
    0 < area2 (finRotate 3) ![a, b, c] ∧ area2 (finRotate 3) ![u, v, w] < 0 ∧
    area2 (finRotate 3) (snap ![a, b, c]) = 0 ∧ area2 (finRotate 3) (snap ![u, v, w]) < 0 := by
  refine ⟨(2.1, 0.5), (1.3, 3.2), (0.7, 3), (1, 2.9), (1.5, 2.2), (1.2, 2.4), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [cross]
  · rw [area2_three]; norm_num [cross]
  · rw [area2_three]; norm_num [cross]
  · have h1 : round (2.1 : ℝ) = 2 := round_of (by norm_num)
    have h2 : round (0.5 : ℝ) = 1 := round_of (by norm_num)
    have h3 : round (1.3 : ℝ) = 1 := round_of (by norm_num)
    have h4 : round (3.2 : ℝ) = 3 := round_of (by norm_num)
    have h5 : round (0.7 : ℝ) = 1 := round_of (by norm_num)
    have h6 : round (3 : ℝ) = 3 := round_of (by norm_num)
    rw [snap_three, area2_three]
    simp only [h1, h2, h3, h4, h5, h6]; norm_num [cross]
  · have h1 : round (2.9 : ℝ) = 3 := round_of (by norm_num)
    have h2 : round (1.5 : ℝ) = 2 := round_of (by norm_num)
    have h3 : round (2.2 : ℝ) = 2 := round_of (by norm_num)
    have h4 : round (1.2 : ℝ) = 1 := round_of (by norm_num)
    have h5 : round (2.4 : ℝ) = 2 := round_of (by norm_num)
    rw [snap_three, area2_three]
    simp only [round_one, h1, h2, h3, h4, h5]; norm_num [cross]

/-- After another polygon, the hole is cut out of that one. -/
theorem hole_to_neighbour : classify id [100, 0, -4] = [[100, -4]] := by decide

end Geodesy.VectorTile
