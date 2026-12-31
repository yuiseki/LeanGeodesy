import LeanGeodesy.VectorTile.Commands
import LeanGeodesy.VectorTile.Drop

/-!
# How many points a line and a ring must have

The specification of vector tiles asks for a sequence of commands with minimum counts: a feature of
points has at least one point, a line has a `LineTo` with a count above `0`, a ring one with a count
above `1`.  It also forbids steps of length zero, and a ring whose last point is its first again.

* `pointsForm_iff`, `sequence_iff`, `sequence_write`: **the numbers written have the form asked for
  exactly when every line and ring has enough points**, and every sequence of that form comes from
  such lines or rings.
* `line_enough`: after leaving out repeated points a line can be written exactly when two of its
  points differ.
* `ring_tidy`: **a ring whose area is not zero can always be written**: leaving out repeated points
  keeps the area, and at least three points stay.
* `enough_flat`: three points are not enough for an area; `rounded_short`: a triangle with an area,
  rounded, may have only two different points.
-/

namespace Geodesy.VectorTile

open Elevation (zigzag unzigzag zigzag_unzigzag)

/-! ### The form of the sequence -/

theorem steps_length (c : Pt) (ps : List Pt) : (steps c ps).length = 2 * ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => simp only [steps, List.length_cons, ih]; ring

/-- Any `2 n` numbers are the steps through `n` points. -/
theorem exists_steps (n : ℕ) (c : Pt) (l : List ℕ) (h : l.length = 2 * n) :
    ∃ ps : List Pt, ps.length = n ∧ steps c ps = l := by
  induction n generalizing c l with
  | zero => exact ⟨[], rfl, (List.eq_nil_of_length_eq_zero (by simpa using h)).symm⟩
  | succ n ih =>
    match l, h with
    | a :: b :: l, h =>
      obtain ⟨ps, h1, h2⟩ := ih (c.1 + unzigzag a, c.2 + unzigzag b) l (by simp at h; omega)
      exact ⟨(c.1 + unzigzag a, c.2 + unzigzag b) :: ps, by simp [h1], by simp [steps, zigzag_unzigzag, h2]⟩
    | [_], h => simp at h; omega
    | [], h => simp at h

/-- The form of a feature of points: one `MoveTo` with a count above `0`. -/
def PointsForm (l : List ℕ) : Prop := ∃ n s, 0 < n ∧ s.length = 2 * n ∧ l = command 1 n :: s

/-- **A feature of points has the form asked for exactly when it has a point.** -/
theorem pointsForm_iff (ps : List Pt) : PointsForm (writePoints ps) ↔ ps ≠ [] := by
  constructor
  · rintro ⟨n, s, h0, h1, h2⟩ rfl
    have := (List.cons.inj h2).1
    simp only [command, List.length_nil] at this
    omega
  · exact fun h => ⟨_, _, List.length_pos_iff.2 h, steps_length _ _, rfl⟩

/-- The least count of `LineTo`: `1` for a line, `2` for a ring. -/
def least (close : Bool) : ℕ := if close then 2 else 1

/-- **The form of lines or rings**: `MoveTo` once, `LineTo` with at least the least count, and for a
ring `ClosePath` once; again and again. -/
inductive Sequence (close : Bool) : List ℕ → Prop
  | nil : Sequence close []
  | cons {a b n : ℕ} {s l : List ℕ} (hs : s.length = 2 * n) (hn : least close ≤ n)
      (hl : Sequence close l) : Sequence close
        (command 1 1 :: a :: b :: command 2 n :: (s ++ ((if close then [command 7 1] else []) ++ l)))

/-- A line or a ring has enough points. -/
def Enough (close : Bool) (r : Path) : Prop := least close ≤ r.2.length

/-- **A sequence has the form asked for exactly when it is written from lines or rings with enough
points.** -/
theorem sequence_iff (close : Bool) (c : Pt) (l : List ℕ) :
    Sequence close l ↔ ∃ rs : List Path, (∀ r ∈ rs, Enough close r) ∧ writePaths close c rs = l := by
  constructor
  · intro h
    induction h generalizing c with
    | nil => exact ⟨[], by simp, rfl⟩
    | @cons a b n s l hs hn _ ih =>
      obtain ⟨as, h1, h2⟩ := exists_steps 1 c [a, b] rfl
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h1
      obtain ⟨ps, rfl, rfl⟩ := exists_steps n p s hs
      obtain ⟨rs, h3, h4⟩ := ih (ps.getLastD p)
      refine ⟨(p, ps) :: rs, List.forall_mem_cons.2 ⟨hn, h3⟩, ?_⟩
      rw [writePaths, h2, h4]
      rfl
  · rintro ⟨rs, h, rfl⟩
    induction rs generalizing c with
    | nil => exact .nil
    | cons r rs ih =>
      obtain ⟨p, ps⟩ := r
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      exact .cons (steps_length p ps) h1 (ih _ h2)

/-- **What is written has the form asked for exactly when every line or ring has enough points.** -/
theorem sequence_write (close : Bool) (c : Pt) (rs : List Path) :
    Sequence close (writePaths close c rs) ↔ ∀ r ∈ rs, Enough close r := by
  rw [sequence_iff close c]
  refine ⟨?_, fun h => ⟨rs, h, rfl⟩⟩
  rintro ⟨rs', h, he⟩
  have h1 := readPaths_writePaths close rs (rs.length + rs'.length) (by omega) c
  have h2 := readPaths_writePaths close rs' (rs.length + rs'.length) (by omega) c
  rw [he, h1] at h2
  rwa [Option.some.inj h2]

/-! ### Leaving out repeated points -/

/-- **A step is zero exactly when a point is repeated.** -/
theorem step_zero_iff (c p : Pt) : steps c [p] = [0, 0] ↔ p = c := by
  have h : ∀ v : ℤ, zigzag v = 0 ↔ v = 0 := fun v => by unfold zigzag; split <;> omega
  simp only [steps, List.cons.injEq, and_true, h, Prod.ext_iff]
  omega

/-- The points that differ from the one before. -/
def skip : Pt → List Pt → List Pt
  | _, [] => []
  | c, p :: ps => if p = c then skip c ps else p :: skip p ps

/-- No point is repeated any more. -/
theorem skip_chain (c : Pt) (ps : List Pt) : (c :: skip c ps).IsChain (· ≠ ·) := by
  induction ps generalizing c with
  | nil => simp [skip]
  | cons p ps ih =>
    rw [skip]
    split_ifs with h
    · exact ih c
    · exact List.isChain_cons_cons.2 ⟨fun e => h e.symm, ih p⟩

/-- **A line can be written exactly when two of its points differ.** -/
theorem line_enough (a : Pt) (ps : List Pt) : Enough false (a, skip a ps) ↔ ∃ p ∈ ps, p ≠ a := by
  induction ps with
  | nil => simp [Enough, least, skip]
  | cons p ps ih =>
    by_cases h : p = a
    · simpa [skip, h] using ih
    · simp [Enough, least, skip, h]

/-- The point with fractions. -/
def toQ (p : Pt) : ℚ × ℚ := (p.1, p.2)

/-- Twice the area of a ring in tile units. -/
def pathArea (r : Path) : ℚ := ringArea ((r.1 :: r.2).map toQ)

/-- One term of the area. -/
def term (e : Pt × Pt) : ℚ := e.1.1 * e.2.2 - e.2.1 * e.1.2

theorem pathArea_eq (r : Path) : pathArea r = ((way r.1 (r.2 ++ [r.1])).map term).sum := by
  rw [pathArea, ringArea, edges_map, List.map_map]
  rfl

theorem term_self (p : Pt) : term (p, p) = 0 := by simp [term]

theorem skip_sum (c : Pt) (ps m : List Pt) :
    ((way c (skip c ps ++ m)).map term).sum = ((way c (ps ++ m)).map term).sum := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    rw [skip]
    split_ifs with h
    · subst h
      rw [ih, List.cons_append, way, List.map_cons, List.sum_cons, term_self, zero_add]
    · simp only [List.cons_append, way, List.map_cons, List.sum_cons, ih]

/-- Leave out repeated points, and the last one when it is the first again. -/
def tidy (r : Path) : Path :=
  (r.1, if (skip r.1 r.2).getLast? = some r.1 then (skip r.1 r.2).dropLast else skip r.1 r.2)

/-- **A ring whose area is not zero can always be written.**  Leaving out repeated points keeps the
area; at least three points stay, no two in a row are the same, and the last is not the first. -/
theorem ring_tidy (r : Path) (h : pathArea r ≠ 0) :
    pathArea (tidy r) = pathArea r ∧ Enough true (tidy r) ∧
      ((tidy r).1 :: (tidy r).2).IsChain (· ≠ ·) ∧ (tidy r).2.getLast? ≠ some (tidy r).1 := by
  obtain ⟨a, ps⟩ := r
  have hs : pathArea (a, skip a ps) = pathArea (a, ps) := by
    rw [pathArea_eq, pathArea_eq]; exact skip_sum a ps [a]
  have hc := skip_chain a ps
  have key : pathArea (tidy (a, ps)) = pathArea (a, ps) ∧
      ((tidy (a, ps)).1 :: (tidy (a, ps)).2).IsChain (· ≠ ·) ∧
        (tidy (a, ps)).2.getLast? ≠ some (tidy (a, ps)).1 := by
    unfold tidy
    dsimp only
    split_ifs with hl
    · obtain ⟨qs, hq⟩ := List.getLast?_eq_some_iff.1 hl
      rw [hq] at hs hc ⊢
      rw [List.dropLast_concat]
      refine ⟨?_, (List.isChain_append.1 (show List.IsChain (· ≠ ·) ((a :: qs) ++ [a]) from hc)).1, fun e => ?_⟩
      · rw [← hs, pathArea_eq, pathArea_eq]
        have e := way_append a (qs ++ [a]) [a]
        simp only at e ⊢
        rw [e, List.map_append, List.sum_append]
        simp [way, term_self]
      · obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 e
        have := (List.isChain_append.1 (show List.IsChain (· ≠ ·) ((a :: (t ++ [a])) ++ [a]) from hc)).2.2 a
          (by rw [← List.cons_append, List.getLast?_concat]; rfl) a (by simp)
        exact this rfl
    · exact ⟨hs, hc, hl⟩
  refine ⟨key.1, ?_, key.2⟩
  by_contra hn
  have h1 := key.1
  generalize tidy (a, ps) = t at h1 hn
  obtain ⟨b, qs⟩ := t
  refine h (h1.symm.trans ?_)
  rw [pathArea_eq]
  match qs, hn with
  | [], _ => simp [way, term_self]
  | [q], _ => simp only [way, term, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]; ring
  | _ :: _ :: _, hn => exact absurd (show 2 ≤ _ by simp) hn

/-- **Rings with an area can be written together.** -/
theorem rings_written (c : Pt) (rs : List Path) (h : ∀ r ∈ rs, pathArea r ≠ 0) :
    Sequence true (writePaths true c (rs.map tidy)) := by
  rw [sequence_write]
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  exact (ring_tidy q (h q hq)).2.1

/-- **Three points are not enough for an area**: the form is right, the area is zero. -/
theorem enough_flat : Enough true ((0, 0), [(1, 0), (2, 0)]) ∧ pathArea ((0, 0), [(1, 0), (2, 0)]) = 0 := by
  constructor
  · simp [Enough, least]
  · norm_num [pathArea_eq, way, term]

/-- **A triangle with an area may have too few points when it is rounded**: the corners `(0, 0)`,
`(4, 0)`, `(4, 0.4)` become two points, and a ring of two points does not have the form. -/
theorem rounded_short : side ((0, 0) : ℚ × ℚ) (4, 0) (4, 2 / 5) ≠ 0 ∧
    [((0, 0) : ℚ × ℚ), (4, 0), (4, 2 / 5)].map snapQ = [(0, 0), (4, 0), (4, 0)] ∧
    tidy ((0, 0), [(4, 0), (4, 0)]) = ((0, 0), [(4, 0)]) ∧
    ¬ Sequence true (writePaths true (0, 0) [((0, 0), [(4, 0)])]) := by
  refine ⟨by norm_num [side], ?_, by decide, ?_⟩
  · have h : round (2 / 5 : ℚ) = 0 := by rw [round_eq]; norm_num
    simp [snapQ, h]
  · rw [sequence_write]
    simp [Enough, least]

end Geodesy.VectorTile
