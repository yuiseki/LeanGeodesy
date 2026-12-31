import LeanGeodesy.HEALPix.Face
import LeanGeodesy.Tiles.Scheme
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The equal-area tiles, held against what a tile specification has to settle

A point is given by its longitude, any real number, and `z`, the sine of its latitude, from `-1` to
`1`.  `SamePlace` says when two of them are one place of the sphere: longitudes a whole number of
turns apart, or the same pole.

* `faceScheme_sound`: with the rule `x` from its lower edge, `y` to its upper edge, **the tiles
  settle everything but the poles**.
* `looseScheme_not_covers`, `looseScheme_not_single`: **with both lower edges kept and both upper
  edges left out they do not**: some places have no tile and some have two.
* `sphereScheme_sound`: with each pole given to a tile of its own by hand, **they settle
  everything**.
-/

namespace Geodesy.HEALPix

open Real Set Tiles

noncomputable section

/-- Two ways to write one place. -/
def SamePlace (p q : R2) : Prop := p 1 = q 1 ∧ (|p 1| = 1 ∨ ∃ n : ℤ, q 0 = p 0 + n * (2 * π))

/-- The same place with a longitude in the first turn. -/
def firstTurn (p : R2) : R2 := ![toIcoMod two_pi_pos 0 (p 0), p 1]

theorem firstTurn_mem {p : R2} (h : p ∈ Cyl) : firstTurn p ∈ Dom := by
  have := toIcoMod_mem_Ico two_pi_pos 0 (p 0)
  rw [zero_add] at this
  exact ⟨this.1, this.2, h⟩

theorem firstTurn_eq {p q : R2} (h : p ∈ Cyl) (hpq : SamePlace p q) : firstTurn p = firstTurn q := by
  obtain ⟨h1, h2 | ⟨n, hn⟩⟩ := hpq
  · exact absurd h2 (ne_of_lt h)
  · rw [firstTurn, firstTurn, h1, hn, ← zsmul_eq_mul, toIcoMod_add_zsmul]

/-- The tiles by the rule `0 ≤ x < 1`, `0 < y ≤ 1` in each face. -/
def faceScheme : Scheme R2 (fun k => Fin 12 × Tile k) where
  Mem k t p := firstTurn p ∈ SPix (2 ^ k) t
  up _ t := (t.1, parent t.2)

/-- **Between the poles the rule settles everything.** -/
theorem faceScheme_sound : faceScheme.Sound Cyl SamePlace where
  covers k p hp := by
    have h := firstTurn_mem hp
    rw [← iUnion_spix (N := 2 ^ k) (by positivity)] at h
    exact mem_iUnion.1 h
  single k p _ t t' h h' := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_spix (N := 2 ^ k) (by positivity) hne) h h'
  nested k p _ t h := spix_subset_nest_parent k t.1 t.2 h
  respects p hp q _ hpq k t := by
    show firstTurn p ∈ _ ↔ firstTurn q ∈ _
    rw [firstTurn_eq hp hpq]

/-- The tiles by the rule `0 ≤ x < 1`, `0 ≤ y < 1` in each face. -/
def looseScheme : Scheme R2 (fun k => Fin 12 × Tile k) where
  Mem k t p := ∃ x y : ℝ, ((t.2.1 : ℝ) / 2 ^ k ≤ x ∧ x < (t.2.1 + 1) / 2 ^ k) ∧
    ((t.2.2 : ℝ) / 2 ^ k ≤ y ∧ y < (t.2.2 + 1) / 2 ^ k) ∧ At p t.1 x y
  up _ t := (t.1, parent t.2)

/-- **Some places between the poles have no tile by that rule**: longitude `0`, `z = 0.9`. -/
theorem looseScheme_not_covers : ¬ looseScheme.Covers Cyl := by
  intro h
  obtain ⟨⟨f, i, j⟩, x, y, hx, hy, hp⟩ := h 0 ![((0 : ℤ) : ℝ) * (π / 2), 0.9]
    (by show |(0.9 : ℝ)| < 1; rw [abs_of_pos (by norm_num)]; norm_num)
  have hi : (i : ℕ) = 0 := by simp
  have hj : (j : ℕ) = 0 := by simp
  simp only [hi, hj, Nat.cast_zero, pow_zero, zero_add, div_one] at hx hy
  exact halfOpen_misses (by norm_num) 0 f hx hy hp

/-- **And some have two**: the middle of the edge between two faces of the south cap. -/
theorem looseScheme_not_single : ¬ looseScheme.Single Cyl := by
  intro h
  obtain ⟨hne, hz, n, hn⟩ := halfOpen_overlaps 0 (t := 1 / 2) (by constructor <;> norm_num)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have lo := faceZ_strict (rowFace 2 0) h01 h01 hh h01 (by norm_num)
  rw [halfOpen_overlaps_pole] at lo
  have hi : faceZ (rowFace 2 0) (1 / 2) 0 < 1 := by
    have hr : ringNo (rowFace 2 0) (1 / 2) 0 = 7 / 2 := by
      rw [ringNo, show faceRow (rowFace 2 0) = 2 by decide]; push_cast; ring
    rw [faceZ_eq, hr]; norm_num
  have a := h 0 (inv (facePoint (rowFace 2 0) (1 / 2) 0)) (abs_lt.2 ⟨lo, hi⟩)
    (rowFace 2 0, 0, 0) (eastFace 2 0, 0, 0)
    ⟨1 / 2, 0, by norm_num, by norm_num, at_iff.2 ⟨rfl, 0, by rw [Int.cast_zero, mul_zero, add_zero]; rfl⟩⟩
    ⟨0, 1 / 2, by norm_num, by norm_num, at_iff.2 ⟨hz, n, hn⟩⟩
  exact hne (congrArg Prod.fst a)

/-- The tile in the corner of a face, at every order. -/
def corner (f : Fin 12) (far : Bool) (k : ℕ) : Fin 12 × Tile k :=
  (f, if far then (⟨2 ^ k - 1, Nat.sub_lt (Nat.pow_pos (by decide)) one_pos⟩,
      ⟨2 ^ k - 1, Nat.sub_lt (Nat.pow_pos (by decide)) one_pos⟩)
    else (⟨0, Nat.pow_pos (by decide)⟩, ⟨0, Nat.pow_pos (by decide)⟩))

theorem corner_up (f : Fin 12) (far : Bool) (k : ℕ) : faceScheme.up k (corner f far (k + 1)) = corner f far k := by
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h : 0 < 2 ^ k := Nat.pow_pos (by decide)
  refine Prod.ext rfl ?_
  cases far
  · ext
    · rw [show (faceScheme.up k (corner f false (k + 1))).2 = parent (corner f false (k + 1)).2 from rfl,
        (parent_val _).1]
      show 0 / 2 = 0
      rfl
    · rw [show (faceScheme.up k (corner f false (k + 1))).2 = parent (corner f false (k + 1)).2 from rfl,
        (parent_val _).2]
      show 0 / 2 = 0
      rfl
  · ext
    · rw [show (faceScheme.up k (corner f true (k + 1))).2 = parent (corner f true (k + 1)).2 from rfl,
        (parent_val _).1]
      show (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1
      omega
    · rw [show (faceScheme.up k (corner f true (k + 1))).2 = parent (corner f true (k + 1)).2 from rfl,
        (parent_val _).2]
      show (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1
      omega

/-- The same tiles, with the north pole in the far corner of face `0` and the south pole in the near
corner of face `8`. -/
def sphereScheme : Scheme R2 (fun k => Fin 12 × Tile k) :=
  (faceScheme.extend {p | p 1 = 1} (corner 0 true)).extend {p | p 1 = -1} (corner 8 false)

/-- **With the poles given away by hand, the tiles settle everything on the sphere**: every place is
in one tile of each order, however it is written, and in the tiles above that one. -/
theorem sphereScheme_sound : sphereScheme.Sound {p | |p 1| ≤ 1} SamePlace := by
  have h := (faceScheme_sound.extend {p | p 1 = 1} (corner 0 true) (corner_up 0 true)
    (fun p q h => by simp only [mem_ofPred_eq, h.1])).extend {p | p 1 = -1} (corner 8 false)
    (corner_up 8 false) (fun p q h => by simp only [mem_ofPred_eq, h.1])
  have e : ({p : R2 | |p 1| ≤ 1}) = Cyl ∪ {p | p 1 = 1} ∪ {p | p 1 = -1} := by
    ext p
    simp only [Cyl, mem_union, mem_ofPred_eq, le_iff_lt_or_eq, abs_eq (zero_le_one' ℝ), or_assoc]
  rw [e]; exact h

end

end Geodesy.HEALPix
