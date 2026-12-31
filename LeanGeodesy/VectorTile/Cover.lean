import LeanGeodesy.VectorTile.Winding
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Rounding a map of areas without gaps

Neighbouring areas share their borders.  Here a border is shared when every edge inside the map is
an edge of two areas, once in each direction (`Fits`), so a point where three areas meet has to be a
point of all three.  Points are moved by any function `f`, such as rounding; what is asked is only
that one point goes to one place.

`turns p r` says how often the ring `r` goes round `p`, by counting edges to the east of `p`.

* `Fits.map`: **moving the points keeps the borders shared.**
* `Fits.turns_eq`: the areas together go round a point as often as the outline does;
  `no_gap`: **so a point inside the moved outline is in some area**.
* `turns_insert`: a point added on an edge changes no area before it is moved, so adding the missing
  points is free.
* `gap_without_node`: **without the added point there may be a gap**; `fits_with_node`: with it the
  areas of that example fit.
* `turns_triangle`, `turns_flat`: a triangle that runs the right way is gone round once or not at all,
  a flat one not at all.
* `exactly_one`: **when no triangle is turned over by moving, a point inside the outline is in exactly
  one**: neither gap nor overlap.
-/

namespace Geodesy.VectorTile

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Rings and their edges -/

/-- The edges of the way from `a` through the points. -/
def way {P : Type*} : P → List P → List (P × P)
  | _, [] => []
  | a, b :: l => (a, b) :: way b l

/-- The edges of a ring. -/
def edges {P : Type*} : List P → List (P × P)
  | [] => []
  | a :: l => way a (l ++ [a])

theorem way_map {P Q : Type*} (f : P → Q) (a : P) (l : List P) :
    way (f a) (l.map f) = (way a l).map (Prod.map f f) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [way, ih]

theorem edges_map {P Q : Type*} (f : P → Q) (r : List P) :
    edges (r.map f) = (edges r).map (Prod.map f f) := by
  cases r with
  | nil => rfl
  | cons a l => rw [List.map_cons, edges, edges, ← way_map]; simp

theorem way_append {P : Type*} (a : P) (l m : List P) :
    way a (l ++ m) = way a l ++ way (l.getLastD a) m := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.cons_append, way, way, ih, List.getLastD_cons, List.cons_append]

/-- **The areas fit together inside the outline**: their edges are those of the outline, and others
that come in both directions. -/
def Fits {P : Type*} (areas : List (List P)) (outline : List P) : Prop :=
  ∃ inner : Multiset (P × P), ((areas.flatMap edges : List (P × P)) : Multiset (P × P)) =
    (edges outline : Multiset (P × P)) + inner + inner.map Prod.swap

/-- **Moving points keeps the borders shared**, whatever the movement. -/
theorem Fits.map {P Q : Type*} {areas : List (List P)} {outline : List P} (h : Fits areas outline)
    (f : P → Q) : Fits (areas.map (List.map f)) (outline.map f) := by
  obtain ⟨I, h⟩ := h
  refine ⟨I.map (Prod.map f f), ?_⟩
  have e : (areas.map (List.map f)).flatMap edges = (areas.flatMap edges).map (Prod.map f f) := by
    rw [List.flatMap_map, List.map_flatMap]
    exact congrArg (fun g => areas.flatMap g) (funext fun r => edges_map f r)
  rw [e, edges_map, ← Multiset.map_coe, ← Multiset.map_coe, h, Multiset.map_add, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  rfl

/-- What an edge counts, added up along a ring. -/
def total {P : Type*} (φ : P → P → ℤ) (r : List P) : ℤ := ((edges r).map fun e => φ e.1 e.2).sum

/-- **What changes its sign with the direction cancels inside.** -/
theorem Fits.total_eq {P : Type*} {areas : List (List P)} {outline : List P} (h : Fits areas outline)
    {φ : P → P → ℤ} (hφ : ∀ a b, φ b a = -φ a b) :
    (areas.map (total φ)).sum = total φ outline := by
  obtain ⟨I, h⟩ := h
  have e : (areas.map (total φ)).sum = ((areas.flatMap edges).map fun e => φ e.1 e.2).sum := by
    clear h
    induction areas with
    | nil => rfl
    | cons r rs ih => simp [ih, total]
  have hs : ∀ l : List (P × P), (l.map fun e => φ e.1 e.2).sum =
      ((l : Multiset (P × P)).map fun e => φ e.1 e.2).sum := fun l => by
    rw [Multiset.map_coe, Multiset.sum_coe]
  have hI : ∀ J : Multiset (P × P), ((J.map Prod.swap).map fun e : P × P => φ e.1 e.2).sum =
      -(J.map fun e => φ e.1 e.2).sum := fun J => by
    induction J using Multiset.induction_on with
    | empty => rfl
    | cons e J ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Prod.fst_swap, Prod.snd_swap, neg_add]
      rw [hφ e.1 e.2]
  rw [e, hs, h, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, hI, total, hs]
  ring

/-! ### Going round a point -/

/-- Twice the area of `a b p`: positive when `p` is to the left of the way from `a` to `b`. -/
def side (a b p : K × K) : K := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

/-- An edge to the east of `p`: `1` when it goes up past `p`, `-1` when it goes down. -/
def pass (p a b : K × K) : ℤ :=
  if a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < side a b p then 1
  else if b.2 ≤ p.2 ∧ p.2 < a.2 ∧ side a b p < 0 then -1 else 0

/-- How often the ring goes round `p`. -/
def turns (p : K × K) (r : List (K × K)) : ℤ := total (pass p) r

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem side_swap (a b p : K × K) : side b a p = -side a b p := by unfold side; ring

theorem pass_swap (p a b : K × K) : pass p b a = -pass p a b := by
  unfold pass
  rw [side_swap a b p]
  simp only [Left.neg_pos_iff, Left.neg_neg_iff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; obtain ⟨a1, a2, a3⟩ := h1; obtain ⟨b1, b2, b3⟩ := h2; linarith)

/-- **The areas together go round a point as often as the outline.** -/
theorem Fits.turns_eq {areas : List (List (K × K))} {outline : List (K × K)}
    (h : Fits areas outline) (p : K × K) : (areas.map (turns p)).sum = turns p outline :=
  h.total_eq (pass_swap p)

/-- **No gap**: a point that the moved outline goes round is gone round by a moved area. -/
theorem no_gap {areas : List (List (K × K))} {outline : List (K × K)} (h : Fits areas outline)
    (f : K × K → K × K) (p : K × K) (hp : turns p (outline.map f) ≠ 0) :
    ∃ r ∈ areas, turns p (r.map f) ≠ 0 := by
  by_contra hc
  push Not at hc
  refine hp ?_
  rw [← (h.map f).turns_eq p, List.map_map]
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hc r hr

/-! ### Points added on an edge -/

theorem pass_self (p a : K × K) : pass p a a = 0 := by
  have := pass_swap p a a
  omega

/-- **An edge counts as much as its two parts.** -/
theorem pass_split (p a b : K × K) {s : K} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    pass p a ((1 - s) * a.1 + s * b.1, (1 - s) * a.2 + s * b.2) +
      pass p ((1 - s) * a.1 + s * b.1, (1 - s) * a.2 + s * b.2) b = pass p a b := by
  set m : K × K := ((1 - s) * a.1 + s * b.1, (1 - s) * a.2 + s * b.2) with hm
  have e1 : side a m p = s * side a b p := by simp only [side, hm]; ring
  have e2 : side m b p = (1 - s) * side a b p := by simp only [side, hm]; ring
  have e3 : m.2 = (1 - s) * a.2 + s * b.2 := rfl
  have h1' : 0 ≤ 1 - s := sub_nonneg.2 h1
  rcases h0.eq_or_lt with hs | hs
  · have : m = a := by rw [hm, ← hs]; ext <;> simp
    rw [this, pass_self]; simp
  rcases h1'.eq_or_lt with ht | ht
  · have hs1 : s = 1 := by linarith
    have : m = b := by rw [hm, hs1]; ext <;> simp
    rw [this, pass_self]; simp
  have p1 : 0 < side a m p ↔ 0 < side a b p := by rw [e1]; exact mul_pos_iff_of_pos_left hs
  have p2 : 0 < side m b p ↔ 0 < side a b p := by rw [e2]; exact mul_pos_iff_of_pos_left ht
  have n1 : side a m p < 0 ↔ side a b p < 0 := by rw [e1]; exact ⟨fun h => by by_contra hc; exact absurd h (not_lt.2 (mul_nonneg hs.le (not_lt.1 hc))), mul_neg_of_pos_of_neg hs⟩
  have n2 : side m b p < 0 ↔ side a b p < 0 := by rw [e2]; exact ⟨fun h => by by_contra hc; exact absurd h (not_lt.2 (mul_nonneg ht.le (not_lt.1 hc))), mul_neg_of_pos_of_neg ht⟩
  unfold pass
  simp only [p1, p2, n1, n2]
  rcases le_total a.2 b.2 with hab | hab
  · have ham : a.2 ≤ m.2 := by rw [e3]; nlinarith
    have hmb : m.2 ≤ b.2 := by rw [e3]; nlinarith
    have k1 : ¬ (m.2 ≤ p.2 ∧ p.2 < a.2) := fun h => by linarith [h.1, h.2]
    have k2 : ¬ (b.2 ≤ p.2 ∧ p.2 < m.2) := fun h => by linarith [h.1, h.2]
    have k3 : ¬ (b.2 ≤ p.2 ∧ p.2 < a.2) := fun h => by linarith [h.1, h.2]
    simp only [← and_assoc, k1, k2, k3, false_and, ↓reduceIte]
    by_cases hd : 0 < side a b p
    · rcases lt_or_ge p.2 m.2 with q | q
      · have q' : p.2 < b.2 := q.trans_le hmb
        simp [hd, q, q', not_le.2 q]
      · have q' : a.2 ≤ p.2 := ham.trans q
        simp [hd, q, q', not_lt.2 q]
    · simp [hd]
  · have ham : m.2 ≤ a.2 := by rw [e3]; nlinarith
    have hmb : b.2 ≤ m.2 := by rw [e3]; nlinarith
    have k1 : ¬ (a.2 ≤ p.2 ∧ p.2 < m.2) := fun h => by linarith [h.1, h.2]
    have k2 : ¬ (m.2 ≤ p.2 ∧ p.2 < b.2) := fun h => by linarith [h.1, h.2]
    have k3 : ¬ (a.2 ≤ p.2 ∧ p.2 < b.2) := fun h => by linarith [h.1, h.2]
    simp only [← and_assoc, k1, k2, k3, false_and, ↓reduceIte]
    by_cases hd : side a b p < 0
    · rcases lt_or_ge p.2 m.2 with q | q
      · have q' : p.2 < a.2 := q.trans_le ham
        simp [hd, q, q', not_le.2 q]
      · have q' : b.2 ≤ p.2 := hmb.trans q
        simp [hd, q, q', not_lt.2 q]
    · simp [hd]

/-- **A point added on an edge changes nothing.**  The ring begins at `a`; the new point comes after
`l`, on the way to `b`, the next point of the ring. -/
theorem turns_insert (p a b : K × K) (l m t : List (K × K)) (hb : m ++ [a] = b :: t) {s : K}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    turns p (a :: (l ++ ((1 - s) * (l.getLastD a).1 + s * b.1,
      (1 - s) * (l.getLastD a).2 + s * b.2) :: m)) = turns p (a :: (l ++ m)) := by
  have h := pass_split p (l.getLastD a) b h0 h1
  simp only [turns, total, edges]
  rw [List.append_assoc, List.append_assoc, List.cons_append, hb, way_append, way_append]
  simp only [way, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith

/-! ### A gap -/

/-- Rounding both coordinates. -/
def snapQ (p : ℚ × ℚ) : ℚ × ℚ := (round p.1, round p.2)

/-- **Without the added point there may be a gap.**  A square of side `2` is cut by the line from
`(0, 0)` to `(2, 1)`; above it are two areas that meet at `(1, 1/2)`, below it one that does not have
that point.  Before rounding the point `(9/10, 7/10)` is in an area, after it in none, though the
outline goes round it; with the point added to the area below it is in one again. -/
theorem gap_without_node :
    let above₁ : List (ℚ × ℚ) := [(0, 0), (1, 1 / 2), (1, 2), (0, 2)]
    let above₂ : List (ℚ × ℚ) := [(1, 1 / 2), (2, 1), (2, 2), (1, 2)]
    let below : List (ℚ × ℚ) := [(0, 0), (2, 0), (2, 1)]
    let below' : List (ℚ × ℚ) := [(0, 0), (2, 0), (2, 1), (1, 1 / 2)]
    let outline : List (ℚ × ℚ) := [(0, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2)]
    let p : ℚ × ℚ := (9 / 10, 7 / 10)
    [above₁, above₂, below].map (turns p) = [1, 0, 0] ∧
    turns p (outline.map snapQ) = 1 ∧
    [above₁, above₂, below].map (fun r => turns p (r.map snapQ)) = [0, 0, 0] ∧
    [above₁, above₂, below'].map (fun r => turns p (r.map snapQ)) = [0, 0, 1] := by
  decide +kernel

/-- The areas of the example fit together once the point is added. -/
theorem fits_with_node : Fits (P := ℚ × ℚ)
    [[(0, 0), (1, 1 / 2), (1, 2), (0, 2)], [(1, 1 / 2), (2, 1), (2, 2), (1, 2)],
      [(0, 0), (2, 0), (2, 1), (1, 1 / 2)]]
    [(0, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2)] :=
  ⟨([((0, 0), (1, 1 / 2)), ((1, 1 / 2), (2, 1)), ((1, 1 / 2), (1, 2))] : List ((ℚ × ℚ) × ℚ × ℚ)), by decide +kernel⟩

/-! ### Triangles -/

omit [IsStrictOrderedRing K] in
theorem turns_three (p a b c : K × K) : turns p [a, b, c] = pass p a b + (pass p b c + pass p c a) := by
  simp [turns, total, edges, way]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem side_sum (a b c p : K × K) : side a b p + side b c p + side c a p = side a b c := by
  unfold side; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem side_height (a b c p : K × K) :
    side a b p * (c.2 - p.2) + side b c p * (a.2 - p.2) + side c a p * (b.2 - p.2) = 0 := by
  unfold side; ring

/-- The case of one corner above `p`. -/
theorem one_above {x y z u v w : K} (hs : 0 ≤ x + y + z) (h : x * w + y * u + z * v = 0) (hw : 0 < w)
    (hu : u ≤ 0) (hv : v ≤ 0) (hz : z < 0) : 0 < y := by
  by_contra hy
  push Not at hy
  nlinarith [mul_nonneg hs hw.le, mul_nonneg_of_nonpos_of_nonpos hy hu,
    mul_nonneg_of_nonpos_of_nonpos hz.le hv, mul_pos_of_neg_of_neg hz (neg_neg_of_pos hw),
    mul_nonneg_of_nonpos_of_nonpos hy (neg_nonpos.2 hw.le)]

/-- The case of one corner below `p`. -/
theorem one_below {x y z u v w : K} (hs : 0 ≤ x + y + z) (h : x * w + y * u + z * v = 0) (hw : w ≤ 0)
    (hu : 0 < u) (hv : 0 < v) (hy : y < 0) : 0 < z := by
  by_contra hz
  push Not at hz
  nlinarith [mul_nonneg hs (neg_nonneg.2 hw), mul_neg_of_neg_of_pos hy hu,
    mul_nonpos_of_nonpos_of_nonneg hz hv.le, mul_nonneg_of_nonpos_of_nonpos hy.le hw,
    mul_nonneg_of_nonpos_of_nonpos hz hw]

/-- **A triangle that is not turned over is gone round once or not at all.** -/
theorem turns_triangle (p a b c : K × K) (h : 0 ≤ side a b c) :
    turns p [a, b, c] = 0 ∨ turns p [a, b, c] = 1 := by
  have hs : 0 ≤ side a b p + side b c p + side c a p := by rw [side_sum]; exact h
  have hh := side_height a b c p
  have s1 : 0 ≤ side b c p + side c a p + side a b p := by linarith
  have s2 : 0 ≤ side c a p + side a b p + side b c p := by linarith
  have t1 : side b c p * (a.2 - p.2) + side c a p * (b.2 - p.2) + side a b p * (c.2 - p.2) = 0 := by linarith
  have t2 : side c a p * (b.2 - p.2) + side a b p * (c.2 - p.2) + side b c p * (a.2 - p.2) = 0 := by linarith
  rw [turns_three]
  unfold pass
  rcases le_or_gt a.2 p.2 with ha | ha <;> rcases le_or_gt b.2 p.2 with hb | hb <;>
    rcases le_or_gt c.2 p.2 with hc | hc <;>
    simp only [ha, hb, hc, not_le.2, not_lt.2, true_and, false_and, and_false, ↓reduceIte, zero_add, add_zero]
  · exact .inl trivial
  · have k := one_above hs hh (by linarith) (by linarith) (by linarith)
    split_ifs with q1 q2 <;> simp_all
  · have k := one_above s2 t2 (by linarith) (by linarith) (by linarith)
    split_ifs with q1 q2 <;> simp_all
  · have k := one_below s1 t1 (by linarith) (by linarith) (by linarith)
    split_ifs with q1 q2 <;> simp_all
  · have k := one_above s1 t1 (by linarith) (by linarith) (by linarith)
    split_ifs with q1 q2 <;> simp_all
  · have k := one_below s2 t2 (by linarith) (by linarith) (by linarith)
    split_ifs with q1 q2 <;> simp_all
  · have k := one_below hs hh (by linarith) (by linarith) (by linarith)
    split_ifs with q1 q2 <;> simp_all
  · exact .inl trivial

/-- The other way round, a ring of three goes round as often the other way. -/
theorem turns_three_reverse (p a b c : K × K) : turns p [a, c, b] = -turns p [a, b, c] := by
  rw [turns_three, turns_three, pass_swap p a b, pass_swap p b c, pass_swap p c a]; ring

/-- **A flat triangle is not gone round**, so losing it loses nothing. -/
theorem turns_flat (p a b c : K × K) (h : side a b c = 0) : turns p [a, b, c] = 0 := by
  have h' : side a c b = 0 := by rw [← neg_eq_zero, ← h]; unfold side; ring
  have h1 := turns_triangle p a b c h.ge
  have h2 := turns_triangle p a c b h'.ge
  rw [turns_three_reverse] at h2
  omega

/-! ### Neither gap nor overlap -/

/-- Whole numbers from `0` up with sum `1`: one of them is `1`, the others `0`. -/
theorem one_of_sum {l : List ℤ} (h0 : ∀ x ∈ l, 0 ≤ x) (h : l.sum = 1) :
    ∃ l₁ l₂, l = l₁ ++ 1 :: l₂ ∧ (∀ x ∈ l₁, x = 0) ∧ ∀ x ∈ l₂, x = 0 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    have hx := h0 x List.mem_cons_self
    have hl : ∀ y ∈ l, 0 ≤ y := fun y hy => h0 y (List.mem_cons_of_mem _ hy)
    have hs := List.sum_nonneg hl
    rw [List.sum_cons] at h
    rcases hx.eq_or_lt with h1 | h1
    · obtain ⟨l₁, l₂, e, h2, h3⟩ := ih hl (by omega)
      exact ⟨x :: l₁, l₂, by rw [e]; rfl, by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h1.symm
        · exact h2 y hy, h3⟩
    · have hz : l.sum = 0 := by omega
      exact ⟨[], l, by rw [show x = 1 by omega]; rfl, by simp, fun y hy =>
        le_antisymm (hz ▸ List.single_le_sum hl y hy) (hl y hy)⟩

/-- **Neither gap nor overlap.**  Areas that fit together are moved by `f`, and none of them goes
round a point the wrong way afterwards.  Then a point that the moved outline goes round once is in
exactly one of them. -/
theorem exactly_one {areas : List (List (K × K))} {outline : List (K × K)} (h : Fits areas outline)
    (f : K × K → K × K) (p : K × K) (h0 : ∀ r ∈ areas, 0 ≤ turns p (r.map f))
    (hp : turns p (outline.map f) = 1) :
    ∃ l₁ l₂, areas.map (fun r => turns p (r.map f)) = l₁ ++ 1 :: l₂ ∧ (∀ x ∈ l₁, x = 0) ∧
      ∀ x ∈ l₂, x = 0 := by
  refine one_of_sum ?_ ?_
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact h0 r hr
  · have := (h.map f).turns_eq p
    rwa [List.map_map, hp] at this

/-- **For triangles it is enough that none is turned over**; flat ones do no harm. -/
theorem exactly_one_triangle {ts : List ((K × K) × (K × K) × (K × K))} {outline : List (K × K)}
    (h : Fits (ts.map fun t => [t.1, t.2.1, t.2.2]) outline) (f : K × K → K × K)
    (hf : ∀ t ∈ ts, 0 ≤ side (f t.1) (f t.2.1) (f t.2.2)) (p : K × K)
    (hp : turns p (outline.map f) = 1) :
    ∃ l₁ l₂, (ts.map fun t => turns p [f t.1, f t.2.1, f t.2.2]) = l₁ ++ 1 :: l₂ ∧
      (∀ x ∈ l₁, x = 0) ∧ ∀ x ∈ l₂, x = 0 := by
  have := exactly_one h f p (by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    rcases turns_triangle p _ _ _ (hf t ht) with e | e
    · exact e.ge
    · exact zero_le_one.trans e.ge) hp
  rwa [List.map_map] at this

/-! ### Outer rings that lost their area -/

section Prune

variable {α : Type*} (area : α → ℤ)

/-- Before writing: leave out a polygon whose outer ring has no area or is turned over, **with all its
holes**, and holes that have no area or are turned over. -/
def prune (gs : List (α × List α)) : List (α × List α) :=
  (gs.filter fun g => 0 < area g.1).map fun g => (g.1, g.2.filter fun a => area a < 0)

variable {area}

/-- **Then a reader gets exactly the polygons that were left**, and no hole becomes a polygon.  It does
not say that the map has no gap: for that see `drop_triangles_no_gap` and `drop_quad_gap`. -/
theorem classify_prune (gs : List (α × List α)) :
    classify area ((prune area gs).flatMap fun g => g.1 :: g.2) =
      (prune area gs).map fun g => g.1 :: g.2 := by
  refine classify_groups (.inl rfl) _ fun g hg => ?_
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  rw [List.mem_filter] at hg'
  refine ⟨by simpa using hg'.2, fun a ha => ?_⟩
  simpa using (List.mem_filter.1 ha).2

/-- When nothing lost its area or was turned over, nothing is left out. -/
theorem prune_eq {gs : List (α × List α)} (h : ∀ g ∈ gs, 0 < area g.1 ∧ ∀ a ∈ g.2, area a < 0) :
    prune area gs = gs := by
  rw [prune, List.filter_eq_self.2 fun g hg => by simpa using (h g hg).1]
  refine (List.map_congr_left fun g hg => ?_).trans (List.map_id gs)
  rw [List.filter_eq_self.2 fun a ha => by simpa using (h g hg).2 a ha]
  rfl

end Prune

/-- **Leaving out only the outer ring is not enough**: its hole is then cut out of the polygon
before. -/
theorem outer_only : classify id [100, -4] = [[100, -4]] ∧ prune id [((100 : ℤ), []), (0, [-4])] = [(100, [])] := by
  decide

end Geodesy.VectorTile
