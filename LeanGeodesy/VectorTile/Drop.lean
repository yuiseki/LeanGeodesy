import LeanGeodesy.VectorTile.Cover

/-!
# Leaving out areas that rounding turned over

After rounding, a ring may have no area or run the wrong way.  A writer may leave it out.  Does that
make a gap?

* `keep_covers`: **no gap at `p`, when no area left out goes round `p` the right way.**
* `drop_triangles_no_gap`: **for triangles that is always so**: those without area and those turned
  over can be left out, and a point inside the moved outline is still in one that is kept.
* `drop_triangles_count`: at `p` the kept triangles are one for each turn of the outline and one more
  for each triangle turned over there, so what is left behind is overlap and never a gap.
* `drop_quad_gap`: **with four corners it fails.**  A convex area crosses itself after rounding; its
  signed area is negative, and yet it alone covers a point.
* `drop_filling_gap`: the same with an area that fills the hole of another one.

So the sign of the area is enough to judge a triangle, but not a ring with more corners.
-/

namespace Geodesy.VectorTile

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- How often an area with holes goes round `p`: all its rings together. -/
def turnsAll (p : K × K) (rings : List (List (K × K))) : ℤ := (rings.map (turns p)).sum

/-- A sum over a list is the sum over the kept and over the others. -/
theorem sum_keep_drop {ι : Type*} (keep : ι → Bool) (g : ι → ℤ) (l : List ι) :
    ((l.filter keep).map g).sum + ((l.filter fun i => !keep i).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : keep i <;> simp [h, ← ih] <;> ring

/-- **Leaving out areas makes no gap at `p`, when none of them goes round `p` the right way.**  The
areas may have holes; `areas` lists the rings of each. -/
theorem keep_covers {areas : List (List (List (K × K)))} {outline : List (K × K)}
    (h : Fits areas.flatten outline) (f : K × K → K × K) (keep : List (List (K × K)) → Bool)
    (p : K × K) (hd : ∀ a ∈ areas, keep a = false → turnsAll p (a.map (List.map f)) ≤ 0)
    (hp : 0 < turns p (outline.map f)) :
    ∃ a ∈ areas, keep a = true ∧ 0 < turnsAll p (a.map (List.map f)) := by
  by_contra hc
  push Not at hc
  have e : (areas.map fun a => turnsAll p (a.map (List.map f))).sum = turns p (outline.map f) := by
    rw [← (h.map f).turns_eq p]
    clear h hd hc
    induction areas with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.map_append, List.map_append,
        List.sum_append, turnsAll]
  have h0 : ∀ a ∈ areas, turnsAll p (a.map (List.map f)) ≤ 0 := fun a ha => by
    cases hk : keep a
    · exact hd a ha hk
    · exact hc a ha hk
  have : (areas.map fun a => turnsAll p (a.map (List.map f))).sum ≤ 0 := by
    clear h hd hc e
    induction areas with
    | nil => exact le_rfl
    | cons a as ih =>
      have h1 := h0 a List.mem_cons_self
      have h2 := ih fun b hb => h0 b (List.mem_cons_of_mem _ hb)
      rw [List.map_cons, List.sum_cons]
      omega
  omega

/-- A triangle without area or turned over goes round no point the right way. -/
theorem turns_triangle_turned (p a b c : K × K) (h : side a b c ≤ 0) :
    turns p [a, b, c] = 0 ∨ turns p [a, b, c] = -1 := by
  have h' : 0 ≤ side a c b := by
    have : side a c b = -side a b c := by unfold side; ring
    rw [this]; exact neg_nonneg.2 h
  have := turns_triangle p a c b h'
  rw [turns_three_reverse] at this
  omega

/-- The corners of a triangle after moving. -/
def moved (f : K × K → K × K) (t : (K × K) × (K × K) × (K × K)) : List (K × K) :=
  [f t.1, f t.2.1, f t.2.2]

/-- The triangle still runs the right way after moving. -/
def upright (f : K × K → K × K) (t : (K × K) × (K × K) × (K × K)) : Bool :=
  decide (0 < side (f t.1) (f t.2.1) (f t.2.2))

/-- **At each point the kept triangles are one for each turn of the outline, and one more for each
triangle that is turned over there.** -/
theorem drop_triangles_count {ts : List ((K × K) × (K × K) × (K × K))} {outline : List (K × K)}
    (h : Fits (ts.map fun t => [t.1, t.2.1, t.2.2]) outline) (f : K × K → K × K) (p : K × K) :
    (((ts.filter (upright f)).filter fun t => turns p (moved f t) = 1).length : ℤ) =
      turns p (outline.map f) +
        ((ts.filter fun t => !upright f t).filter fun t => turns p (moved f t) = -1).length := by
  have e : (ts.map fun t => turns p (moved f t)).sum = turns p (outline.map f) := by
    rw [← (h.map f).turns_eq p, List.map_map, List.map_map]; rfl
  rw [← sum_keep_drop (upright f)] at e
  have k1 : ∀ l : List ((K × K) × (K × K) × (K × K)), (∀ t ∈ l, upright f t = true) →
      (l.map fun t => turns p (moved f t)).sum =
        ((l.filter fun t => turns p (moved f t) = 1).length : ℤ) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      have ht := of_decide_eq_true (hl t List.mem_cons_self)
      have := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      rcases turns_triangle p _ _ _ ht.le with q | q <;> change turns p (moved f t) = _ at q
      · simp [q, this]
      · simp [q, this]; ring
  have k2 : ∀ l : List ((K × K) × (K × K) × (K × K)), (∀ t ∈ l, upright f t = false) →
      (l.map fun t => turns p (moved f t)).sum =
        -((l.filter fun t => turns p (moved f t) = -1).length : ℤ) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      have ht := not_lt.1 (of_decide_eq_false (hl t List.mem_cons_self))
      have := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      rcases turns_triangle_turned p _ _ _ ht with q | q <;> change turns p (moved f t) = _ at q
      · simp [q, this]
      · simp [q, this]
  rw [k1 _ fun t ht => (List.mem_filter.1 ht).2,
    k2 _ fun t ht => by simpa using (List.mem_filter.1 ht).2] at e
  omega

/-- **Triangles without area or turned over can be left out**: a point that the moved outline goes
round is still in a triangle that is kept. -/
theorem drop_triangles_no_gap {ts : List ((K × K) × (K × K) × (K × K))} {outline : List (K × K)}
    (h : Fits (ts.map fun t => [t.1, t.2.1, t.2.2]) outline) (f : K × K → K × K) (p : K × K)
    (hp : 0 < turns p (outline.map f)) :
    ∃ t ∈ ts, 0 < side (f t.1) (f t.2.1) (f t.2.2) ∧ turns p [f t.1, f t.2.1, f t.2.2] = 1 := by
  have h1 := drop_triangles_count h f p
  obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (l := (ts.filter (upright f)).filter
    fun t => turns p (moved f t) = 1) (by omega)
  obtain ⟨h2, h3⟩ := List.mem_filter.1 ht
  obtain ⟨h4, h5⟩ := List.mem_filter.1 h2
  exact ⟨t, h4, of_decide_eq_true h5, of_decide_eq_true h3⟩

/-! ### More than three corners -/

/-- Twice the signed area of a ring. -/
def ringArea (r : List (K × K)) : K := ((edges r).map fun e => e.1.1 * e.2.2 - e.2.1 * e.1.2).sum

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- For a triangle it is what `side` says. -/
theorem ringArea_three (a b c : K × K) : ringArea [a, b, c] = side a b c := by
  simp only [ringArea, edges, way, side, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **With four corners, leaving out what has no positive area may make a gap.**  Four areas fit
together, and `q`, the first, is convex.  Rounding makes `q` cross itself: its area becomes `-1`, that
of the others stays positive.  But the point `(1/2, 1)` is inside the rounded outline and in no other
area than `q`. -/
theorem drop_quad_gap :
    let q : List (ℚ × ℚ) := [(0, 0), (22 / 5, 18 / 5), (33 / 5, 109 / 20), (0, 1)]
    let others : List (List (ℚ × ℚ)) := [[(0, 0), (8, 0), (22 / 5, 18 / 5)],
      [(8, 0), (8, 6), (33 / 5, 109 / 20), (22 / 5, 18 / 5)],
      [(8, 6), (0, 6), (0, 1), (33 / 5, 109 / 20)]]
    let outline : List (ℚ × ℚ) := [(0, 0), (8, 0), (8, 6), (0, 6), (0, 1)]
    let p : ℚ × ℚ := (1 / 2, 1)
    Fits (q :: others) outline ∧
    (0 < side (0, 0) (22 / 5, 18 / 5) ((33 / 5, 109 / 20) : ℚ × ℚ) ∧
      0 < side (22 / 5, 18 / 5) (33 / 5, 109 / 20) ((0, 1) : ℚ × ℚ) ∧
      0 < side (33 / 5, 109 / 20) (0, 1) ((0, 0) : ℚ × ℚ) ∧
      0 < side (0, 1) (0, 0) ((22 / 5, 18 / 5) : ℚ × ℚ)) ∧
    ringArea (q.map snapQ) = -1 ∧ (∀ r ∈ others, 0 < ringArea (r.map snapQ)) ∧
    turns p (outline.map snapQ) = 1 ∧ turns p (q.map snapQ) = 1 ∧
    ∀ r ∈ others, turns p (r.map snapQ) = 0 := by
  refine ⟨⟨([((0, 0), (22 / 5, 18 / 5)), ((22 / 5, 18 / 5), (33 / 5, 109 / 20)),
    ((33 / 5, 109 / 20), (0, 1)), ((8, 0), (22 / 5, 18 / 5)),
    ((8, 6), (33 / 5, 109 / 20))] : List ((ℚ × ℚ) × ℚ × ℚ)), ?_⟩, ?_⟩ <;> decide +kernel

/-- **The same with a hole and the area that fills it.**  The outer ring does not move and has area
`160`.  The area in its hole gets area `-1` and is left out; the point `(3/2, 2)` is in the hole and so
in nothing any more. -/
theorem drop_filling_gap :
    let outer : List (ℚ × ℚ) := [(0, 0), (10, 0), (10, 8), (0, 8)]
    let filling : List (ℚ × ℚ) := [(1, 1), (27 / 5, 23 / 5), (38 / 5, 129 / 20), (1, 2)]
    let hole : List (ℚ × ℚ) := [(1, 2), (38 / 5, 129 / 20), (27 / 5, 23 / 5), (1, 1)]
    let p : ℚ × ℚ := (3 / 2, 2)
    Fits [outer, hole, filling] outer ∧
    0 < ringArea filling ∧ ringArea (filling.map snapQ) = -1 ∧
    ringArea (outer.map snapQ) = 160 ∧ turns p (outer.map snapQ) = 1 ∧
    turnsAll p ([outer, hole].map (List.map snapQ)) = 0 ∧ turns p (filling.map snapQ) = 1 := by
  refine ⟨⟨([((1, 1), (27 / 5, 23 / 5)), ((27 / 5, 23 / 5), (38 / 5, 129 / 20)),
    ((38 / 5, 129 / 20), (1, 2)), ((1, 2), (1, 1))] : List ((ℚ × ℚ) × ℚ × ℚ)), ?_⟩, ?_⟩ <;>
    decide +kernel

end Geodesy.VectorTile
