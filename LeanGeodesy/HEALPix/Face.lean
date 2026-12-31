import LeanGeodesy.HEALPix.Pixel

/-!
# Coordinates inside a face, and what happens on the edges

A tile matrix on HEALPix gives each of the twelve faces the coordinates `(x, y)` of the unit
square: `x` runs to the north-east, `y` to the north-west, `(0, 0)` is the south corner and `(1, 1)`
the north corner.  This file connects these coordinates with the projection.

* `faceZ_eq`, `faceLon_eq`: the closed formulas programs use, with `3 - row - x - y` and the
  numbers `1, 3, 5, 7, 0, 2, 4, 6, 1, 3, 5, 7`, are the inverse of the HEALPix projection.
* `faceZ_strict`, `faceLon_strict`: north is where `x + y` grows, east where `x - y` grows.
* `exists_unique_face`: **every point but the poles has exactly one face and one pair with
  `0 ≤ x < 1` and `0 < y ≤ 1`.**
* `mem_spix_iff`: the pixel `(f, i, j)` is `i/N ≤ x < (i+1)/N`, `j/N < y ≤ (j+1)/N`.
* `floorRow_eq_iff`, `floorRow_parent`: a program that rounds `y` down chooses another tile only for
  points on a line between two rows, and is as consistent from order to order.
* `halfOpen_misses`: **with `0 ≤ x < 1` and `0 ≤ y < 1` instead, the four meridians between the
  faces of the north cap belong to no face**, nor does the north pole (`halfOpen_misses_pole`);
* `halfOpen_overlaps`: **and those of the south cap belong to two**, the south pole to four
  (`halfOpen_overlaps_pole`).
* `glue_north`, `glue_south`, `glue_north_equator`, `glue_equator_south`, `glue_north_equator'`,
  `glue_equator_south'`: the 24 edges, each with the same parameter seen from both faces, so a point
  put on an edge at a rounded position is the same point in both tiles.
* `volume_edges`: the edges have no area, so no rule for them changes the area of a tile.
-/

namespace Geodesy.HEALPix

open Real Set MeasureTheory

noncomputable section

/-- The row of a face: `0` north, `1` equator, `2` south. -/
def faceRow (f : Fin 12) : ℤ := ((f : ℕ) : ℤ) / 4

/-- Twice the longitude of the middle of a face, in quarters of `π`. -/
def faceCol (f : Fin 12) : ℤ := baseM f + baseN f

/-- The table that programs carry. -/
theorem faceCol_table : (List.finRange 12).map faceCol = [1, 3, 5, 7, 0, 2, 4, 6, 1, 3, 5, 7] := by
  decide

theorem baseM_sub_baseN (f : Fin 12) : baseM f - baseN f = 1 - faceRow f := by
  revert f; decide

theorem faceRow_mem (f : Fin 12) : faceRow f = 0 ∨ faceRow f = 1 ∨ faceRow f = 2 := by
  revert f; decide

/-- The point of the HEALPix plane with the coordinates `(x, y)` in the face `f`. -/
def facePoint (f : Fin 12) (x y : ℝ) : R2 :=
  diag (baseM f + x - 1 / 2) (baseN f + 1 / 2 - y)

/-- The distance from the north pole, in edges of a face: `x + y` counted down. -/
def ringNo (f : Fin 12) (x y : ℝ) : ℝ := 2 + faceRow f - x - y

/-- The width of the parallel through the point: `1` between the caps, less in the caps. -/
def ringWidth (f : Fin 12) (x y : ℝ) : ℝ :=
  if ringNo f x y < 1 then ringNo f x y else if 3 < ringNo f x y then 4 - ringNo f x y else 1

/-- `z` at the point `(x, y)` of the face `f`. -/
def faceZ (f : Fin 12) (x y : ℝ) : ℝ := inv (facePoint f x y) 1

/-- The longitude at the point `(x, y)` of the face `f`, up to whole turns. -/
def faceLon (f : Fin 12) (x y : ℝ) : ℝ := inv (facePoint f x y) 0

theorem facePoint_x (f : Fin 12) (x y : ℝ) : facePoint f x y 0 = π / 4 * (faceCol f + (x - y)) := by
  show π / 4 * ((baseM f + x - 1 / 2) + (baseN f + 1 / 2 - y)) = _
  rw [faceCol]; push_cast; ring

theorem facePoint_y (f : Fin 12) (x y : ℝ) : facePoint f x y 1 = π / 4 * (2 - ringNo f x y) := by
  show π / 4 * ((baseM f + x - 1 / 2) - (baseN f + 1 / 2 - y)) = _
  have h : (baseM f : ℝ) - baseN f = 1 - faceRow f := by exact_mod_cast baseM_sub_baseN f
  rw [ringNo]; linear_combination π / 4 * h

/-- **The latitude as programs compute it.** -/
theorem faceZ_eq (f : Fin 12) (x y : ℝ) :
    faceZ f x y = if ringNo f x y < 1 then 1 - ringNo f x y ^ 2 / 3
      else if 3 < ringNo f x y then (4 - ringNo f x y) ^ 2 / 3 - 1
      else (2 - ringNo f x y) * 2 / 3 := by
  show zOfY (facePoint f x y 1) = _
  rw [facePoint_y]
  generalize ringNo f x y = r
  have hp := pi_pos
  have e : |π / 4 * (2 - r)| = π / 4 * |2 - r| := by rw [abs_mul, abs_of_pos (by positivity)]
  have ht : tau (π / 4 * (2 - r)) = 2 - |2 - r| := by rw [tau, e]; field_simp
  have key : |π / 4 * (2 - r)| ≤ π / 4 ↔ ¬ (r < 1) ∧ ¬ (3 < r) := by
    rw [e, show π / 4 * |2 - r| ≤ π / 4 ↔ |2 - r| ≤ 1 by
      constructor <;> intro h <;> nlinarith, abs_le]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  rw [zOfY, ht]
  by_cases h1 : r < 1
  · rw [ite_eq_right (fun h => (key.1 h).1 h1), ite_eq_left (by nlinarith), ite_eq_left h1,
      abs_of_pos (by linarith)]
    ring
  · by_cases h3 : 3 < r
    · rw [ite_eq_right (fun h => (key.1 h).2 h3), ite_eq_right (by nlinarith), ite_eq_right h1,
        ite_eq_left h3, abs_of_neg (by linarith)]
      ring
    · rw [ite_eq_left (key.2 ⟨h1, h3⟩), ite_eq_right h1, ite_eq_right h3]
      field_simp
      ring

theorem facePoint_polar {f : Fin 12} {x y : ℝ} (h : ringNo f x y < 1 ∨ 3 < ringNo f x y) :
    ¬ |facePoint f x y 1| ≤ π / 4 := by
  rw [facePoint_y, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 4)]
  have hp := pi_pos
  have : 1 < |2 - ringNo f x y| := by
    rw [lt_abs]; rcases h with h | h
    · left; linarith
    · right; linarith
  nlinarith

theorem faceCol_odd : ∀ f : Fin 12, faceRow f ≠ 1 → faceCol f % 2 = 1 := by decide

/-- Outside the equatorial band the row of the face is known, and the point is no farther from the
middle meridian than the width of the parallel. -/
theorem polar_facts {f : Fin 12} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ringNo f x y < 1 ∨ 3 < ringNo f x y) :
    (∃ k : ℤ, faceCol f = 2 * k + 1) ∧ ringWidth f x y < 1 ∧ |x - y| ≤ ringWidth f x y ∧
      ((ringNo f x y < 1 ∧ faceRow f = 0 ∧ ringWidth f x y = 2 - x - y) ∨
        (3 < ringNo f x y ∧ faceRow f = 2 ∧ ringWidth f x y = x + y)) := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  have hcol : faceRow f ≠ 1 → ∃ k : ℤ, faceCol f = 2 * k + 1 := by
    intro hr
    have := faceCol_odd f hr
    exact ⟨faceCol f / 2, by omega⟩
  unfold ringWidth
  rcases h with h | h
  · have hr : faceRow f = 0 := by
      rcases faceRow_mem f with e | e | e
      · exact e
      all_goals rw [ringNo, e] at h; push_cast at h; linarith
    have e : ringNo f x y = 2 - x - y := by rw [ringNo, hr]; push_cast; ring
    rw [ite_eq_left h]
    refine ⟨hcol (by omega), h, ?_, .inl ⟨h, hr, e⟩⟩
    rw [e, abs_le]; constructor <;> linarith
  · have hr : faceRow f = 2 := by
      rcases faceRow_mem f with e | e | e
      · rw [ringNo, e] at h; push_cast at h; linarith
      · rw [ringNo, e] at h; push_cast at h; linarith
      · exact e
    have e : ringNo f x y = 4 - x - y := by rw [ringNo, hr]; push_cast; ring
    rw [ite_eq_right (by linarith), ite_eq_left h]
    refine ⟨hcol (by omega), by linarith, ?_, .inr ⟨h, hr, by rw [e]; ring⟩⟩
    rw [e, abs_le]; constructor <;> linarith

/-- **The longitude as programs compute it.** -/
theorem faceLon_eq (f : Fin 12) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    faceLon f x y = π / 4 * (faceCol f + (x - y) / ringWidth f x y) := by
  show lamOf (facePoint f x y 0) (facePoint f x y 1) = _
  have hp := pi_pos
  by_cases h : ringNo f x y < 1 ∨ 3 < ringNo f x y
  · obtain ⟨⟨k, hk⟩, w1, hw, -⟩ := polar_facts hx hy h
    rw [lamOf, ite_eq_right (facePoint_polar h), facePoint_x]
    have hlt := lt_of_le_of_lt hw w1
    rw [abs_lt] at hlt
    have hf : facet (π / 4 * (faceCol f + (x - y))) = k := by
      apply facet_eq_of <;> rw [hk] <;> push_cast <;> nlinarith
    have ht : tau (facePoint f x y 1) = ringWidth f x y := by
      rw [facePoint_y, tau, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 4), ringWidth]
      split_ifs with h1 h2
      · rw [abs_of_pos (by linarith)]; field_simp; ring
      · rw [abs_of_neg (by linarith)]; field_simp; ring
      · exact absurd h (by tauto)
    rw [hf, ht, center, hk]; push_cast; ring
  · push Not at h
    have hb : |facePoint f x y 1| ≤ π / 4 := by
      rw [facePoint_y, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 4)]
      have : |2 - ringNo f x y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
      nlinarith
    rw [lamOf, ite_eq_left hb, facePoint_x, ringWidth, ite_eq_right (by linarith [h.1]),
      ite_eq_right (by linarith [h.2])]
    ring

/-! ### Directions -/

theorem ringNo_mem (f : Fin 12) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ ringNo f x y ∧ ringNo f x y ≤ 4 := by
  rw [ringNo]
  rcases faceRow_mem f with e | e | e <;> rw [e] <;> push_cast <;>
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- **North is where `x + y` grows.** -/
theorem faceZ_strict (f : Fin 12) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) (h : x + y < x' + y') :
    faceZ f x y < faceZ f x' y' := by
  have h1 := ringNo_mem f hx hy
  have h2 := ringNo_mem f hx' hy'
  have h3 : ringNo f x' y' < ringNo f x y := by unfold ringNo; linarith
  rw [faceZ_eq, faceZ_eq]
  generalize ringNo f x y = r at *
  generalize ringNo f x' y' = s at *
  split_ifs <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **East is where `x - y` grows**, along a parallel. -/
theorem faceLon_strict (f : Fin 12) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (hs : x + y = x' + y') (h : x - y < x' - y') : faceLon f x y < faceLon f x' y' := by
  have hr : ringNo f x' y' = ringNo f x y := by unfold ringNo; linarith
  have hw : ringWidth f x' y' = ringWidth f x y := by unfold ringWidth; rw [hr]
  have hpos : 0 < ringWidth f x y := by
    by_cases hc : ringNo f x y < 1 ∨ 3 < ringNo f x y
    · obtain ⟨-, -, h1, -⟩ := polar_facts hx hy hc
      obtain ⟨-, -, h2, -⟩ := polar_facts hx' hy' (by rwa [hr])
      rw [hw] at h2
      rw [abs_le] at h1 h2
      linarith [h1.1, h2.2]
    · push Not at hc
      rw [ringWidth, ite_eq_right (by linarith [hc.1]), ite_eq_right (by linarith [hc.2])]
      norm_num
  rw [faceLon_eq f hx hy, faceLon_eq f hx' hy', hw]
  have := div_lt_div_of_pos_right h hpos
  nlinarith [pi_pos]

/-! ### One face for every point -/

/-- `p` is the point `(x, y)` of the face `f`, up to whole turns of longitude. -/
def At (p : R2) (f : Fin 12) (x y : ℝ) : Prop := ∃ n : ℤ, p + shift n = inv (facePoint f x y)

theorem at_iff {p : R2} {f : Fin 12} {x y : ℝ} :
    At p f x y ↔ p 1 = faceZ f x y ∧ ∃ n : ℤ, p 0 + 2 * π * n = faceLon f x y := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨?_, n, ?_⟩
    · have := congrFun h 1; simpa [shift, faceZ] using this
    · have := congrFun h 0; simpa [shift, faceLon] using this
  · rintro ⟨h1, n, h2⟩
    refine ⟨n, funext fun i => ?_⟩
    fin_cases i
    · simpa [shift, faceLon] using h2
    · simpa [shift, faceZ] using h1

theorem aC_facePoint (f : Fin 12) (x y : ℝ) : aC (facePoint f x y) = baseM f + x - 1 / 2 := aC_diag _ _
theorem bC_facePoint (f : Fin 12) (x y : ℝ) : bC (facePoint f x y) = baseN f + 1 / 2 - y := bC_diag _ _

/-- The cell of a point of a face. -/
theorem idx_facePoint {N : ℕ} (hN : 0 < N) (f : Fin 12) {x y : ℝ} (i j : Fin N) :
    idx N (facePoint f x y) = canon N (f, i, j) ↔
      ((i : ℝ) / N ≤ x ∧ x < (i + 1) / N) ∧ ((j : ℝ) / N < y ∧ y ≤ (j + 1) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [idx, canon, Prod.mk.injEq, aC_facePoint, bC_facePoint, Int.floor_eq_iff, Int.floor_eq_iff,
    div_le_iff₀ hN', lt_div_iff₀ hN', div_lt_iff₀ hN', le_div_iff₀ hN']
  push_cast
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem facePoint_mem_stair (f : Fin 12) {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
    facePoint f x y ∈ Stair := by
  have h := (idx_facePoint one_pos f (x := x) (y := y) 0 0).2 (by simpa using ⟨hx, hy⟩)
  rw [← valid_idx_iff one_pos, h]
  exact valid_canon one_pos _

theorem at_iff_proj {p : R2} (hp : p ∈ Cyl) {f : Fin 12} {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ioc (0 : ℝ) 1) : At p f x y ↔ ∃ n : ℤ, proj p + shift n = facePoint f x y := by
  refine exists_congr fun n => ?_
  constructor
  · intro h
    rw [← proj_add_shift, h, proj_inv (facePoint_mem_stair f hx hy)]
  · intro h
    rw [← h, ← proj_add_shift, inv_proj ((add_shift_mem_cyl p n).2 hp)]

/-- **The pixel `(f, i, j)` in the coordinates of its face.** -/
theorem mem_spix_iff {N : ℕ} (hN : 0 < N) {f : Fin 12} {i j : Fin N} {p : R2} :
    p ∈ SPix N (f, i, j) ↔ p ∈ Dom ∧ ∃ x y : ℝ, ((i : ℝ) / N ≤ x ∧ x < (i + 1) / N) ∧
      ((j : ℝ) / N < y ∧ y ≤ (j + 1) / N) ∧ At p f x y := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have box : ∀ {x y : ℝ}, ((i : ℝ) / N ≤ x ∧ x < (i + 1) / N) → ((j : ℝ) / N < y ∧ y ≤ (j + 1) / N) →
      x ∈ Ico (0 : ℝ) 1 ∧ y ∈ Ioc (0 : ℝ) 1 := by
    intro x y ⟨a, b⟩ ⟨c, d⟩
    have e1 : ((i : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hN']; exact hi
    have e2 : ((j : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hN']; exact hj
    have e3 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
    have e4 : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [mem_spix]
  refine and_congr_right fun hD => ?_
  have hC := dom_subset_cyl hD
  constructor
  · rintro ⟨n, hn⟩
    set q := proj p + shift n with hq
    have hc : idx N q = canon N (f, i, j) := by
      rw [hq, idx_add_shift, hn]; ext <;> simp
    have hfp : facePoint f (aC q - baseM f + 1 / 2) (baseN f + 1 / 2 - bC q) = q := by
      rw [facePoint, show (baseM f : ℝ) + (aC q - baseM f + 1 / 2) - 1 / 2 = aC q by ring,
        show (baseN f : ℝ) + 1 / 2 - (baseN f + 1 / 2 - bC q) = bC q by ring, diag_aC_bC]
    rw [← hfp] at hc
    obtain ⟨h1, h2⟩ := (idx_facePoint hN f i j).1 hc
    obtain ⟨hx, hy⟩ := box h1 h2
    exact ⟨_, _, h1, h2, (at_iff_proj hC hx hy).2 ⟨n, by rw [hfp]⟩⟩
  · rintro ⟨x, y, h1, h2, h⟩
    obtain ⟨hx, hy⟩ := box h1 h2
    obtain ⟨n, hn⟩ := (at_iff_proj hC hx hy).1 h
    have hc := (idx_facePoint hN f i j).2 ⟨h1, h2⟩
    rw [← hn, idx_add_shift] at hc
    refine ⟨n, ?_⟩
    rw [Prod.ext_iff] at hc ⊢
    exact ⟨by simpa using eq_sub_of_add_eq hc.1, by simpa using eq_sub_of_add_eq hc.2⟩

/-- **Every point but the poles lies in one face at one place**, when the west edges belong to a
face on the side of `x` and the north-west edge on the side of `y`: `0 ≤ x < 1`, `0 < y ≤ 1`. -/
theorem exists_unique_face {p : R2} (hp : p ∈ Dom) :
    ∃! q : Fin 12 × ℝ × ℝ, q.2.1 ∈ Ico (0 : ℝ) 1 ∧ q.2.2 ∈ Ioc (0 : ℝ) 1 ∧ At p q.1 q.2.1 q.2.2 := by
  have hC := dom_subset_cyl hp
  have h0 : p ∈ ⋃ x, SPix 1 x := by rw [iUnion_spix one_pos]; exact hp
  obtain ⟨⟨f, i, j⟩, hf⟩ := mem_iUnion.1 h0
  obtain ⟨-, x, y, h1, h2, h3⟩ := (mem_spix_iff one_pos).1 hf
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  have hx : x ∈ Ico (0 : ℝ) 1 := by simpa using h1
  have hy : y ∈ Ioc (0 : ℝ) 1 := by simpa using h2
  refine ⟨(f, x, y), ⟨hx, hy, h3⟩, ?_⟩
  rintro ⟨f', x', y'⟩ ⟨hx', hy', h'⟩
  have hf' : p ∈ SPix 1 (f', 0, 0) :=
    (mem_spix_iff one_pos).2 ⟨hp, x', y', by simpa using hx', by simpa using hy', h'⟩
  have e : f' = f := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_spix one_pos
      (show ((f', 0, 0) : PixelId 1) ≠ (f, 0, 0) from fun h => hne (congrArg Prod.fst h))) hf' hf
  subst e
  obtain ⟨n, hn⟩ := (at_iff_proj hC hx hy).1 h3
  obtain ⟨m, hm⟩ := (at_iff_proj hC hx' hy').1 h'
  have ha : ∀ k : ℤ, aC (proj p + shift k) = aC (proj p) + 4 * k := by
    intro k; have := pi_pos; simp only [aC, shift, Pi.add_apply]; simp; field_simp; ring
  have hb : ∀ k : ℤ, bC (proj p + shift k) = bC (proj p) + 4 * k := by
    intro k; have := pi_pos; simp only [bC, shift, Pi.add_apply]; simp; field_simp; ring
  have a1 := ha n; rw [hn, aC_facePoint] at a1
  have a2 := ha m; rw [hm, aC_facePoint] at a2
  have b1 := hb n; rw [hn, bC_facePoint] at b1
  have b2 := hb m; rw [hm, bC_facePoint] at b2
  have hnm : n = m := by
    have h4 : ((n - m : ℤ) : ℝ) < 1 := by push_cast; linarith [hx.2, hx'.1]
    have h5 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; linarith [hx.1, hx'.2]
    have h4' : n - m < 1 := by exact_mod_cast h4
    have h5' : m - n < 1 := by exact_mod_cast h5
    omega
  subst hnm
  have e1 : x' = x := by linarith
  have e2 : y' = y := by linarith
  rw [e1, e2]

/-! ### Rounding down in both directions

The index `j` of `mem_spix_iff` is `⌈N y⌉ - 1`.  A program that takes `⌊N y⌋` instead, cut to `N - 1`
on the edge `y = 1`, chooses the other tile for a point on a line between two rows, and the same one
everywhere else. -/

/-- The row of a program that rounds down. -/
def floorRow (N : ℕ) (y : ℝ) : ℤ := min ((N : ℤ) - 1) ⌊(N : ℝ) * y⌋

/-- **The two rules differ exactly on the lines between two rows.** -/
theorem floorRow_eq_iff {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    floorRow N y = ⌈(N : ℝ) * y⌉ - 1 ↔ y = 1 ∨ ¬ ∃ m : ℤ, (N : ℝ) * y = m := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases h1 : y = 1
  · subst h1
    have a : ⌊(N : ℝ) * 1⌋ = N := by rw [mul_one]; exact Int.floor_natCast N
    have b : ⌈(N : ℝ) * 1⌉ = N := by rw [mul_one]; exact Int.ceil_natCast N
    simp only [floorRow, a, b, true_or, iff_true]; omega
  · have hlt : (N : ℝ) * y < N := by nlinarith [lt_of_le_of_ne hy.2 h1]
    have hf : ⌊(N : ℝ) * y⌋ < N := Int.floor_lt.2 (by exact_mod_cast hlt)
    rw [floorRow, min_eq_right (by omega)]
    simp only [h1, false_or]
    constructor
    · rintro h ⟨m, hm⟩
      rw [hm, Int.floor_intCast, Int.ceil_intCast] at h; omega
    · intro h
      have h2 : ⌈(N : ℝ) * y⌉ = ⌊(N : ℝ) * y⌋ + 1 := by
        rw [Int.ceil_eq_iff]
        have a := Int.floor_le ((N : ℝ) * y)
        have b := Int.lt_floor_add_one ((N : ℝ) * y)
        have c : ((⌊(N : ℝ) * y⌋ : ℤ) : ℝ) ≠ (N : ℝ) * y := fun e => h ⟨_, e.symm⟩
        push_cast
        exact ⟨by linarith [lt_of_le_of_ne a c], b.le⟩
      omega

/-- **Rounding down also gives a hierarchy**: the row at half the size is the parent's. -/
theorem floorRow_parent (N : ℕ) (y : ℝ) : floorRow (2 * N) y / 2 = floorRow N y := by
  have h : ⌊(N : ℝ) * y⌋ = ⌊((2 * N : ℕ) : ℝ) * y⌋ / 2 := by
    have := floor_eq_floor_mul_div (N := 2) (by norm_num) ((N : ℝ) * y)
    rw [this]; push_cast; ring_nf
  unfold floorRow
  rw [h]; push_cast; omega

/-- The point at longitude `0` on the equator is the middle of face `4`, where the two rules differ
from order `1` on. -/
theorem origin_at : At ![0, 0] 4 (1 / 2) (1 / 2) := by
  have hr : ringNo 4 (1 / 2) (1 / 2) = 2 := by
    rw [ringNo, show faceRow 4 = 1 by decide]; norm_num
  refine at_iff.2 ⟨?_, 0, ?_⟩
  · rw [faceZ_eq, hr]; norm_num
  · rw [faceLon_eq 4 (by norm_num) (by norm_num), show faceCol 4 = 0 by decide]; simp

/-! ### The rule `0 ≤ x < 1`, `0 ≤ y < 1` -/

/-- **The meridians between the faces of the north cap belong to no face** when both upper edges
are left out. -/
theorem halfOpen_misses {z : ℝ} (hz : 2 / 3 < z) (k : ℤ) (f : Fin 12) {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) : ¬ At ![k * (π / 2), z] f x y := by
  intro h
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le⟩
  obtain ⟨h1, n, h2⟩ := at_iff.1 h
  have h1' : z = faceZ f x y := h1
  have h2' : k * (π / 2) + 2 * π * n = faceLon f x y := h2
  have hr : ringNo f x y < 1 := by
    by_contra hc
    rw [faceZ_eq, ite_eq_right hc] at h1'
    have := (ringNo_mem f hx' hy').2
    split_ifs at h1' <;> nlinarith
  obtain ⟨⟨m, hm⟩, -, hw, hrow⟩ := polar_facts hx' hy' (.inl hr)
  have hw2 : ringWidth f x y = 2 - x - y := by
    rcases hrow with h | h
    · exact h.2.2
    · linarith [h.1]
  have hpos : 0 < ringWidth f x y := by rw [hw2]; linarith [hx.2, hy.2]
  rw [faceLon_eq f hx' hy', hm] at h2'
  have hp := pi_pos
  have h3 : (x - y) / ringWidth f x y = ((2 * k + 8 * n - 2 * m - 1 : ℤ) : ℝ) := by
    push_cast at h2' ⊢
    have : π * (2 * k + 8 * n) = π * (2 * m + 1 + (x - y) / ringWidth f x y) := by linarith
    linarith [mul_left_cancel₀ hp.ne' this]
  have hlt : |x - y| < ringWidth f x y := by
    rw [hw2, abs_lt]; constructor <;> linarith [hx.2, hy.2]
  have h4 : |(x - y) / ringWidth f x y| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]; exact hlt
  rw [h3, ← Int.cast_abs] at h4
  have h5 : |2 * k + 8 * n - 2 * m - 1| < 1 := by exact_mod_cast h4
  rw [abs_lt] at h5
  omega

/-- The north pole belongs to no face either. -/
theorem halfOpen_misses_pole (f : Fin 12) {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) : faceZ f x y < 1 := by
  have h : faceZ f x y < faceZ f 1 1 :=
    faceZ_strict f ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ (by simp) (by simp) (by linarith [hx.2, hy.2])
  have : faceZ f 1 1 ≤ 1 := by
    have := ringNo_mem f (x := 1) (y := 1) (by simp) (by simp)
    rw [faceZ_eq]; split_ifs <;> nlinarith [this.1, this.2]
  linarith

/-- The next face to the east in the same row. -/
def eastFace (r : Fin 3) (k : Fin 4) : Fin 12 := ⟨4 * r + (k + 1 : Fin 4), by omega⟩

/-- The face `k` of the row `r`. -/
def rowFace (r : Fin 3) (k : Fin 4) : Fin 12 := ⟨4 * r + k, by omega⟩

/-- Two places are the same point of the sphere, up to whole turns of longitude. -/
def Same (f : Fin 12) (x y : ℝ) (f' : Fin 12) (x' y' : ℝ) : Prop :=
  faceZ f x y = faceZ f' x' y' ∧ ∃ n : ℤ, faceLon f x y + 2 * π * n = faceLon f' x' y'

/-- A tool for the edges: equal rings and matching longitudes. -/
theorem same_of {f f' : Fin 12} {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) (hr : ringNo f x y = ringNo f' x' y')
    (n : ℤ) (hl : faceCol f + (x - y) / ringWidth f x y + 8 * n =
      faceCol f' + (x' - y') / ringWidth f x y) : Same f x y f' x' y' := by
  have hw : ringWidth f' x' y' = ringWidth f x y := by unfold ringWidth; rw [hr]
  refine ⟨by rw [faceZ_eq, faceZ_eq, hr], n, ?_⟩
  rw [faceLon_eq f hx hy, faceLon_eq f' hx' hy', hw]
  linear_combination π / 4 * hl

theorem faceCol_eastFace (r : Fin 3) (k : Fin 4) :
    ∃ n : ℤ, faceCol (rowFace r k) + 2 = faceCol (eastFace r k) + 8 * n := by
  revert r k
  have : ∀ (r : Fin 3) (k : Fin 4), faceCol (rowFace r k) + 2 = faceCol (eastFace r k) + 8 * 0 ∨
    faceCol (rowFace r k) + 2 = faceCol (eastFace r k) + 8 * 1 := by decide
  intro r k
  rcases this r k with h | h
  exacts [⟨_, h⟩, ⟨_, h⟩]

/-- **The edges between the faces of the north cap**: the north-east edge of a face is the
north-west edge of the next, point by point. -/
theorem glue_north (k : Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Same (rowFace 0 k) 1 t (eastFace 0 k) t 1 := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨n, hn⟩ := faceCol_eastFace 0 k
  have hr : ringNo (rowFace 0 k) 1 t = 1 - t := by 
    rw [ringNo, show faceRow (rowFace 0 k) = 0 by clear * -; revert k; decide]; push_cast; ring
  have hr' : ringNo (eastFace 0 k) t 1 = 1 - t := by 
    rw [ringNo, show faceRow (eastFace 0 k) = 0 by clear * -; revert k; decide]; push_cast; ring
  refine same_of (by simp) ht' ht' (by simp) (by rw [hr, hr']) (-n) ?_
  have hw : ringWidth (rowFace 0 k) 1 t = 1 - t := by
    unfold ringWidth; rw [hr]
    split_ifs with h1 h2
    · rfl
    · linarith [ht.1]
    · linarith [ht.1]
  have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
  have hn' : (faceCol (rowFace 0 k) : ℝ) + 2 = faceCol (eastFace 0 k) + 8 * n := by exact_mod_cast hn
  rw [hw, div_self h1, show t - 1 = -(1 - t) by ring, neg_div, div_self h1]
  push_cast; linarith

/-- **The edges between the faces of the south cap**: the south-east edge of a face is the
south-west edge of the next. -/
theorem glue_south (k : Fin 4) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Same (rowFace 2 k) t 0 (eastFace 2 k) 0 t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨n, hn⟩ := faceCol_eastFace 2 k
  have hr : ringNo (rowFace 2 k) t 0 = 4 - t := by 
    rw [ringNo, show faceRow (rowFace 2 k) = 2 by clear * -; revert k; decide]; push_cast; ring
  have hr' : ringNo (eastFace 2 k) 0 t = 4 - t := by 
    rw [ringNo, show faceRow (eastFace 2 k) = 2 by clear * -; revert k; decide]; push_cast; ring
  refine same_of ht' (by simp) (by simp) ht' (by rw [hr, hr']) (-n) ?_
  have hw : ringWidth (rowFace 2 k) t 0 = t := by
    unfold ringWidth; rw [hr]
    split_ifs with h1 h2
    · linarith [ht.2]
    · ring
    · linarith [ht.2]
  have hn' : (faceCol (rowFace 2 k) : ℝ) + 2 = faceCol (eastFace 2 k) + 8 * n := by exact_mod_cast hn
  rw [hw, sub_zero, zero_sub, neg_div, div_self ht.1.ne']
  push_cast; linarith

/-- In the equatorial band every parallel has the full width. -/
theorem same_band {f f' : Fin 12} {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) (hr : ringNo f x y = ringNo f' x' y')
    (h1 : 1 ≤ ringNo f x y) (h3 : ringNo f x y ≤ 3) (n : ℤ)
    (hl : (faceCol f : ℝ) + (x - y) + 8 * n = faceCol f' + (x' - y')) : Same f x y f' x' y' := by
  refine same_of hx hy hx' hy' hr n ?_
  have hw : ringWidth f x y = 1 := by
    rw [ringWidth, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rw [hw, div_one, div_one]; exact hl

theorem faceCol_down (k : Fin 4) :
    faceCol (rowFace 0 k) = faceCol (rowFace 1 k) + 1 ∧
    faceCol (rowFace 2 k) = faceCol (rowFace 1 k) + 1 ∧
    (faceCol (rowFace 0 k) + 1 = faceCol (eastFace 1 k) + 8 * (0 : ℤ) ∨
      faceCol (rowFace 0 k) + 1 = faceCol (eastFace 1 k) + 8 * (1 : ℤ)) := by
  revert k; decide

/-- The south-west edge of a northern face is the north-east edge of the equatorial face of the
same number. -/
theorem glue_north_equator (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Same (rowFace 0 k) 0 t (rowFace 1 k) 1 t := by
  have hr : ringNo (rowFace 0 k) 0 t = 2 - t := by 
    rw [ringNo, show faceRow (rowFace 0 k) = 0 by clear * -; revert k; decide]; push_cast; ring
  have hr' : ringNo (rowFace 1 k) 1 t = 2 - t := by 
    rw [ringNo, show faceRow (rowFace 1 k) = 1 by clear * -; revert k; decide]; push_cast; ring
  have hc : (faceCol (rowFace 0 k) : ℝ) = faceCol (rowFace 1 k) + 1 := by
    exact_mod_cast (faceCol_down k).1
  refine same_band (by simp) ht (by simp) ht (by rw [hr, hr']) (by rw [hr]; linarith [ht.2])
    (by rw [hr]; linarith [ht.1]) 0 ?_
  push_cast; linarith

/-- The south-east edge of a northern face is the north-west edge of the next equatorial face. -/
theorem glue_north_equator' (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Same (rowFace 0 k) t 0 (eastFace 1 k) t 1 := by
  have hr : ringNo (rowFace 0 k) t 0 = 2 - t := by 
    rw [ringNo, show faceRow (rowFace 0 k) = 0 by clear * -; revert k; decide]; push_cast; ring
  have hr' : ringNo (eastFace 1 k) t 1 = 2 - t := by 
    rw [ringNo, show faceRow (eastFace 1 k) = 1 by clear * -; revert k; decide]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, faceCol (rowFace 0 k) + 1 = faceCol (eastFace 1 k) + 8 * n := by
    rcases (faceCol_down k).2.2 with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  have hc : (faceCol (rowFace 0 k) : ℝ) + 1 = faceCol (eastFace 1 k) + 8 * n := by exact_mod_cast hn
  refine same_band ht (by simp) ht (by simp) (by rw [hr, hr']) (by rw [hr]; linarith [ht.2])
    (by rw [hr]; linarith [ht.1]) (-n) ?_
  push_cast; linarith

/-- The south-east edge of an equatorial face is the north-west edge of the southern face of the
same number. -/
theorem glue_equator_south (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Same (rowFace 1 k) t 0 (rowFace 2 k) t 1 := by
  have hr : ringNo (rowFace 1 k) t 0 = 3 - t := by 
    rw [ringNo, show faceRow (rowFace 1 k) = 1 by clear * -; revert k; decide]; push_cast; ring
  have hr' : ringNo (rowFace 2 k) t 1 = 3 - t := by 
    rw [ringNo, show faceRow (rowFace 2 k) = 2 by clear * -; revert k; decide]; push_cast; ring
  have hc : (faceCol (rowFace 2 k) : ℝ) = faceCol (rowFace 1 k) + 1 := by
    exact_mod_cast (faceCol_down k).2.1
  refine same_band ht (by simp) ht (by simp) (by rw [hr, hr']) (by rw [hr]; linarith [ht.2])
    (by rw [hr]; linarith [ht.1]) 0 ?_
  push_cast; linarith

/-- The south-west edge of an equatorial face is the north-east edge of the southern face before
it. -/
theorem glue_equator_south' (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Same (eastFace 1 k) 0 t (rowFace 2 k) 1 t := by
  have hr : ringNo (eastFace 1 k) 0 t = 3 - t := by 
    rw [ringNo, show faceRow (eastFace 1 k) = 1 by clear * -; revert k; decide]; push_cast; ring
  have hr' : ringNo (rowFace 2 k) 1 t = 3 - t := by 
    rw [ringNo, show faceRow (rowFace 2 k) = 2 by clear * -; revert k; decide]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, faceCol (rowFace 0 k) + 1 = faceCol (eastFace 1 k) + 8 * n := by
    rcases (faceCol_down k).2.2 with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  have hd := faceCol_down k
  have hc : (faceCol (rowFace 2 k) : ℝ) + 1 = faceCol (eastFace 1 k) + 8 * n := by
    exact_mod_cast (by omega : faceCol (rowFace 2 k) + 1 = faceCol (eastFace 1 k) + 8 * n)
  refine same_band (by simp) ht (by simp) ht (by rw [hr, hr']) (by rw [hr]; linarith [ht.2])
    (by rw [hr]; linarith [ht.1]) n ?_
  linarith

/-- **The meridians between the faces of the south cap belong to two faces** when both lower edges
are kept: these two places satisfy `0 ≤ x < 1` and `0 ≤ y < 1` and are one point. -/
theorem halfOpen_overlaps (k : Fin 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    rowFace 2 k ≠ eastFace 2 k ∧ Same (rowFace 2 k) t 0 (eastFace 2 k) 0 t :=
  ⟨by revert k; decide, glue_south k ⟨ht.1, ht.2.le⟩⟩

/-- The south pole is the corner `(0, 0)` of all four southern faces. -/
theorem halfOpen_overlaps_pole (k : Fin 4) : faceZ (rowFace 2 k) 0 0 = -1 := by
  have hr : ringNo (rowFace 2 k) 0 0 = 4 := by 
    rw [ringNo, show faceRow (rowFace 2 k) = 2 by revert k; decide]; push_cast; ring
  rw [faceZ_eq, hr]; norm_num

/-! ### The edges have no area -/

theorem volume_line (u v c : ℝ) (h : u ≠ 0 ∨ v ≠ 0) :
    volume {q : R2 | u * q 0 + v * q 1 = c} = 0 := by
  let L : R2 →ₗ[ℝ] ℝ := u • LinearMap.proj 0 + v • LinearMap.proj 1
  have hL : ∀ q : R2, L q = u * q 0 + v * q 1 := fun q => by simp [L]
  by_cases hne : ∃ q0 : R2, L q0 = c
  · obtain ⟨q0, h0⟩ := hne
    have hs : {q : R2 | u * q 0 + v * q 1 = c} = (AffineSubspace.mk' q0 (LinearMap.ker L) : Set R2) := by
      ext q
      simp only [mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        LinearMap.mem_ker, map_sub, h0, ← hL]
      constructor <;> intro h <;> linarith
    rw [hs]
    refine Measure.addHaar_affineSubspace _ _ fun htop => ?_
    have hd := congrArg AffineSubspace.direction htop
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hd
    have hz : ∀ q : R2, L q = 0 := fun q => by
      have : q ∈ LinearMap.ker L := by rw [hd]; trivial
      exact this
    have h1 := hz ![1, 0]
    have h2 := hz ![0, 1]
    rw [hL] at h1 h2
    simp at h1 h2
    rcases h with h | h
    · exact h h1
    · exact h h2
  · convert measure_empty (μ := (volume : Measure R2))
    ext q
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hne ⟨q, by rw [hL]; exact h⟩

/-- **The edges of the cells have no area**, so the rule for them changes the area of no tile. -/
theorem volume_edges {N : ℕ} (hN : 0 < N) :
    volume (Cyl ∩ proj ⁻¹' {q | (∃ m : ℤ, (N : ℝ) * (aC q + 1 / 2) = m) ∨
      ∃ m : ℤ, (N : ℝ) * (bC q + 1 / 2) = m}) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp := pi_pos
  set T : Set R2 := {q | (∃ m : ℤ, (N : ℝ) * (aC q + 1 / 2) = m) ∨
      ∃ m : ℤ, (N : ℝ) * (bC q + 1 / 2) = m} with hT
  have hsub : T = (⋃ m : ℤ, {q : R2 | (1 : ℝ) * q 0 + 1 * q 1 = π / 2 * (m / N - 1 / 2)}) ∪
      ⋃ m : ℤ, {q : R2 | (1 : ℝ) * q 0 + (-1) * q 1 = π / 2 * (m / N - 1 / 2)} := by
    ext q
    simp only [hT, mem_ofPred_eq, mem_union, mem_iUnion, aC, bC]
    refine or_congr (exists_congr fun m => ?_) (exists_congr fun m => ?_)
    · constructor
      · intro h; rw [← h]; field_simp; ring
      · intro h
        rw [show q 0 + q 1 = π / 2 * (m / N - 1 / 2) by linarith]; field_simp; ring
    · constructor
      · intro h; rw [← h]; field_simp; ring
      · intro h
        rw [show q 0 - q 1 = π / 2 * (m / N - 1 / 2) by linarith]; field_simp; ring
  have hm : ∀ u v c : ℝ, MeasurableSet {q : R2 | u * q 0 + v * q 1 = c} := fun u v c =>
    measurableSet_eq_fun (((measurable_coord 0).const_mul u).add ((measurable_coord 1).const_mul v))
      measurable_const
  have hTm : MeasurableSet T := by
    rw [hsub]
    exact (MeasurableSet.iUnion fun m => hm _ _ _).union (MeasurableSet.iUnion fun m => hm _ _ _)
  have h0 : volume T = 0 := by
    rw [hsub, measure_union_null_iff, measure_iUnion_null_iff, measure_iUnion_null_iff]
    exact ⟨fun m => volume_line _ _ _ (.inl one_ne_zero), fun m => volume_line _ _ _ (.inl one_ne_zero)⟩
  rw [volume_cyl_preimage hTm, measure_mono_null inter_subset_left h0, mul_zero]

end

end Geodesy.HEALPix
