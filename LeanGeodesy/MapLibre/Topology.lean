import Mathlib.Data.List.Basic
import Mathlib.Tactic.Common

/-!
# The shapes in a MapLibre tile

A MapLibre tile keeps the shapes of a layer in columns: the kind of each shape, how many parts a
collection has, how many rings a polygon has, how many vertices a line or a ring has, and then all
vertices.  A length is left out where it can only be one, and the vertex counts of lines move from one
column to another when the layer has a polygon.

* `decode_encode`: **the columns give the shapes back**, for any mixture of the six kinds.
* `encode_decode`: **what a reader accepts was written that way**: each list of shapes has one form, so
  nothing in the columns is left over or can be read twice.
* `decode_map`: **moving the vertices does not change what is an outer ring and what is a hole.**  The
  reader takes the first ring as the outer one and does not look at the vertices.  In MVT the sign of
  the area decides, and rounding may turn a hole into a polygon (`VectorTile.hole_to_polygon`).

A column that is absent and a column without entries are the same here.
-/

namespace Geodesy.MapLibre

variable {α β V W : Type*}

/-! ### Taking lists apart -/

/-- The first `n` entries and the rest. -/
def takeN (n : ℕ) (l : List α) : Option (List α × List α) :=
  if n ≤ l.length then some (l.take n, l.drop n) else none

theorem takeN_append (a b : List α) : takeN a.length (a ++ b) = some (a, b) := by simp [takeN]

theorem takeN_some {n : ℕ} {l a b : List α} (h : takeN n l = some (a, b)) : l = a ++ b ∧ a.length = n := by
  rw [takeN] at h
  split_ifs at h with hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨(List.take_append_drop n l).symm, by rw [List.length_take]; omega⟩

/-- Pieces of the given lengths, and the rest. -/
def split : List ℕ → List α → Option (List (List α) × List α)
  | [], l => some ([], l)
  | n :: ns, l => (takeN n l).bind fun r => (split ns r.2).map fun s => (r.1 :: s.1, s.2)

theorem split_flatten (ls : List (List α)) (r : List α) :
    split (ls.map List.length) (ls.flatten ++ r) = some (ls, r) := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [split, takeN_append, ih]

theorem split_some {ns : List ℕ} {l : List α} {ls : List (List α)} {r : List α}
    (h : split ns l = some (ls, r)) : l = ls.flatten ++ r ∧ ls.map List.length = ns := by
  induction ns generalizing l ls with
  | nil => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp
  | cons n ns ih =>
    obtain ⟨⟨a, b⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨c, d⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    obtain ⟨rfl, rfl⟩ := takeN_some h1
    obtain ⟨h5, rfl⟩ := ih h3
    dsimp only at h5
    subst h5
    simp

/-! ### Shapes -/

/-- The six kinds.  A ring is kept without its closing vertex. -/
inductive Shape (V : Type*)
  | point (v : V)
  | line (l : List V)
  | polygon (rings : List (List V))
  | points (l : List V)
  | lines (ls : List (List V))
  | polygons (ps : List (List (List V)))

/-- The number of the kind. -/
def Shape.kind : Shape V → ℕ
  | .point _ => 0
  | .line _ => 1
  | .polygon _ => 2
  | .points _ => 3
  | .lines _ => 4
  | .polygons _ => 5

/-- A polygon has at least one ring. -/
def Shape.Proper : Shape V → Prop
  | .polygon rs => rs ≠ []
  | .polygons ps => ∀ p ∈ ps, p ≠ []
  | _ => True

/-- Move the vertices. -/
def Shape.map (f : V → W) : Shape V → Shape W
  | .point v => .point (f v)
  | .line l => .line (l.map f)
  | .polygon rs => .polygon (rs.map (List.map f))
  | .points l => .points (l.map f)
  | .lines ls => .lines (ls.map (List.map f))
  | .polygons ps => .polygons (ps.map (List.map (List.map f)))

/-- The columns below the kinds: lengths of collections, parts and rings, and the vertices. -/
@[ext] structure Columns (V : Type*) where
  geometries : List ℕ
  parts : List ℕ
  rings : List ℕ
  vertices : List V

/-- Nothing. -/
def Columns.empty : Columns V := ⟨[], [], [], []⟩

/-- One after the other. -/
def Columns.add (a b : Columns V) : Columns V :=
  ⟨a.geometries ++ b.geometries, a.parts ++ b.parts, a.rings ++ b.rings, a.vertices ++ b.vertices⟩

/-- Move the vertices. -/
def Columns.map (f : V → W) (c : Columns V) : Columns W := ⟨c.geometries, c.parts, c.rings, c.vertices.map f⟩

/-- Vertex counts of lines: with the rings when the layer has a polygon, else with the parts. -/
def lineLengths (poly : Bool) (ns : List ℕ) (g : List ℕ) (v : List V) : Columns V :=
  if poly then ⟨g, [], ns, v⟩ else ⟨g, ns, [], v⟩

/-- What one shape adds to the columns. -/
def Shape.columns (poly : Bool) : Shape V → Columns V
  | .point v => ⟨[], [], [], [v]⟩
  | .line l => lineLengths poly [l.length] [] l
  | .polygon rs => ⟨[], [rs.length], rs.map List.length, rs.flatten⟩
  | .points l => ⟨[l.length], [], [], l⟩
  | .lines ls => lineLengths poly (ls.map List.length) [ls.length] ls.flatten
  | .polygons ps => ⟨[ps.length], ps.map List.length, ps.flatten.map List.length, ps.flatten.flatten⟩

/-- Is there a polygon among the kinds? -/
def hasPolygon (kinds : List ℕ) : Bool := kinds.any fun k => k = 2 || k = 5

/-- **Write the shapes of a layer**: the kinds, and the columns. -/
def encode (gs : List (Shape V)) : List ℕ × Columns V :=
  let ks := gs.map Shape.kind
  (ks, gs.foldr (fun g c => (g.columns (hasPolygon ks)).add c) .empty)

/-! ### Reading -/

/-- The first length. -/
def pop : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | n :: l => some (n, l)

/-- `n` vertex counts of lines. -/
def takeLines (poly : Bool) (n : ℕ) (c : Columns V) : Option (List ℕ × Columns V) :=
  if poly then (takeN n c.rings).map fun r => (r.1, { c with rings := r.2 })
  else (takeN n c.parts).map fun r => (r.1, { c with parts := r.2 })

/-- Read a shape of the given kind. -/
def readShape (poly : Bool) (k : ℕ) (c : Columns V) : Option (Shape V × Columns V) :=
  match k with
  | 0 => match c.vertices with
    | [] => none
    | v :: vs => some (.point v, { c with vertices := vs })
  | 1 => (takeLines poly 1 c).bind fun r => (split r.1 r.2.vertices).bind fun s =>
      match s.1 with
      | [l] => some (.line l, { r.2 with vertices := s.2 })
      | _ => none
  | 2 => (pop c.parts).bind fun p => if p.1 = 0 then none else
      (takeN p.1 c.rings).bind fun r => (split r.1 c.vertices).map fun s =>
        (.polygon s.1, ⟨c.geometries, p.2, r.2, s.2⟩)
  | 3 => (pop c.geometries).bind fun g => (takeN g.1 c.vertices).map fun s =>
      (.points s.1, { c with geometries := g.2, vertices := s.2 })
  | 4 => (pop c.geometries).bind fun g => (takeLines poly g.1 c).bind fun r =>
      (split r.1 r.2.vertices).map fun s => (.lines s.1, { r.2 with geometries := g.2, vertices := s.2 })
  | 5 => (pop c.geometries).bind fun g => (takeN g.1 c.parts).bind fun p => if 0 ∈ p.1 then none else
      (split p.1 c.rings).bind fun r => (split r.1.flatten c.vertices).bind fun s =>
        (split p.1 s.1).map fun t => (.polygons t.1, ⟨g.2, p.2, r.2, s.2⟩)
  | _ => none

/-- Read shapes of the given kinds, until nothing is left. -/
def readShapes (poly : Bool) : List ℕ → Columns V → Option (List (Shape V))
  | [], ⟨[], [], [], []⟩ => some []
  | [], _ => none
  | k :: ks, c => (readShape poly k c).bind fun r => (readShapes poly ks r.2).map (r.1 :: ·)

/-- **Read the shapes of a layer.** -/
def decode (c : List ℕ × Columns V) : Option (List (Shape V)) := readShapes (hasPolygon c.1) c.1 c.2

theorem split_lengths (ps : List (List (List α))) (r : List ℕ) :
    split (ps.map List.length) (ps.flatten.map List.length ++ r) =
      some (ps.map (List.map List.length), r) := by
  have := split_flatten (ps.map (List.map List.length)) r
  rwa [List.map_map, ← List.map_flatten, show List.length ∘ List.map List.length =
    (List.length : List (List α) → ℕ) from funext fun x => by simp] at this

theorem readShape_columns (poly : Bool) (g : Shape V) (hg : g.Proper) (c : Columns V) :
    readShape poly g.kind ((g.columns poly).add c) = some (g, c) := by
  cases g with
  | point v => rfl
  | line l =>
    have h := split_flatten [l] c.vertices
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at h
    cases poly <;> simp [Shape.kind, readShape, Shape.columns, lineLengths, Columns.add, takeLines, takeN, h]
  | polygon rs =>
    have h1 := takeN_append (rs.map List.length) c.rings
    rw [List.length_map] at h1
    have h0 : rs.length ≠ 0 := fun h => hg (List.eq_nil_of_length_eq_zero h)
    simp [Shape.kind, readShape, Shape.columns, Columns.add, pop, h0, h1, split_flatten]
  | points l => simp [Shape.kind, readShape, Shape.columns, Columns.add, pop, takeN_append]
  | lines ls =>
    have h1 := fun r => takeN_append (ls.map List.length) r
    simp only [List.length_map] at h1
    cases poly <;> simp [Shape.kind, readShape, Shape.columns, lineLengths, Columns.add, takeLines, pop, h1,
      split_flatten]
  | polygons ps =>
    have h1 := takeN_append (ps.map List.length) c.parts
    rw [List.length_map] at h1
    have h0 : 0 ∉ ps.map List.length := by
      intro h
      obtain ⟨p, hp, h⟩ := List.mem_map.1 h
      exact hg p hp (List.eq_nil_of_length_eq_zero h)
    have h2 := split_flatten ps ([] : List (List V))
    rw [List.append_nil] at h2
    have h3 : ((ps.map (List.map List.length)).flatten : List ℕ) = ps.flatten.map List.length :=
      List.map_flatten.symm
    simp only [Shape.kind, readShape, Shape.columns, Columns.add, pop, List.cons_append, List.nil_append,
      Option.bind_some, h1, h0, ↓reduceIte, split_lengths, h3, split_flatten, h2, Option.map_some]

/-- **The columns give the shapes back**, for any mixture of kinds. -/
theorem decode_encode (gs : List (Shape V)) (h : ∀ g ∈ gs, g.Proper) : decode (encode gs) = some gs := by
  rw [decode, encode]
  dsimp only
  generalize hasPolygon _ = poly
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rw [List.map_cons, List.foldr_cons, readShapes, readShape_columns poly g h1]
    simp [ih h2]

theorem takeLines_some {poly : Bool} {n : ℕ} {c d : Columns V} {ns : List ℕ}
    (h : takeLines poly n c = some (ns, d)) : ns.length = n ∧ c.geometries = d.geometries ∧
      c.vertices = d.vertices ∧ c.parts = (if poly then [] else ns) ++ d.parts ∧
        c.rings = (if poly then ns else []) ++ d.rings := by
  cases poly
  all_goals
    obtain ⟨⟨a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨h3, h4⟩ := takeN_some h1
    simp [h3, h4]

theorem pop_some {l m : List ℕ} {n : ℕ} (h : pop l = some (n, m)) : l = n :: m := by
  cases l with
  | nil => simp [pop] at h
  | cons a l => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl

/-- A shape that is read has the kind asked for, and its columns were in front. -/
theorem readShape_some {poly : Bool} {k : ℕ} {c d : Columns V} {g : Shape V}
    (h : readShape poly k c = some (g, d)) : g.kind = k ∧ g.Proper ∧ c = (g.columns poly).add d := by
  obtain ⟨cg, cp, cr, cv⟩ := c
  unfold readShape at h
  split at h
  · dsimp only at h
    cases cv with
    | nil => simp at h
    | cons v vs => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, trivial, rfl⟩
  · obtain ⟨⟨ns, e⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ls, vs⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, a, b, c, d'⟩ := takeLines_some h1
    obtain ⟨s1, s2⟩ := split_some h2
    dsimp only at h a b c d' s1
    split at h
    · next _ l =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨rfl, trivial, ?_⟩
      subst s2 a c d' b
      cases poly <;> simp [Shape.columns, lineLengths, Columns.add, s1]
    · simp at h
  · obtain ⟨⟨n, p⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with h0
    obtain ⟨⟨ls, r⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨rs, vs⟩, h3, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have a := pop_some h1
    obtain ⟨b, b'⟩ := takeN_some h2
    obtain ⟨s1, s2⟩ := split_some h3
    dsimp only at a b b' s1 s2 h0
    subst a b s1 s2 b'
    refine ⟨rfl, fun e => h0 (by simp [show rs = [] from e]), by simp [Shape.columns, Columns.add]⟩
  · obtain ⟨⟨n, p⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨l, vs⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have a := pop_some h1
    obtain ⟨b, b'⟩ := takeN_some h2
    dsimp only at a b b'
    subst a b b'
    exact ⟨rfl, trivial, by simp [Shape.columns, Columns.add]⟩
  · obtain ⟨⟨n, p⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ns, e⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ls, vs⟩, h3, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have a := pop_some h1
    obtain ⟨z, a', b, c, d'⟩ := takeLines_some h2
    obtain ⟨s1, s2⟩ := split_some h3
    dsimp only at a a' b c d' s1 s2 z
    refine ⟨rfl, trivial, ?_⟩
    subst s2 a c d' b
    rw [List.length_map] at z
    cases poly <;> simp [Shape.columns, lineLengths, Columns.add, s1, z]
  · obtain ⟨⟨n, p⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ns, q⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with h0
    obtain ⟨⟨rs, r⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ls, vs⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ps, o⟩, h5, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have a := pop_some h1
    obtain ⟨b, b'⟩ := takeN_some h2
    obtain ⟨s1, s2⟩ := split_some h3
    obtain ⟨t1, t2⟩ := split_some h4
    obtain ⟨u1, u2⟩ := split_some h5
    dsimp only at a b b' s1 s2 t1 t2 u1 u2 h0
    -- nothing is left over when the rings are put into polygons
    have ho : o = [] := by
      have e1 := congrArg List.length u1
      have e2 := congrArg List.length t2
      have e3 := congrArg List.sum (s2.trans u2.symm)
      rw [List.length_append, List.length_flatten] at e1
      rw [List.length_map, List.length_flatten] at e2
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst ho
    rw [List.append_nil] at u1
    subst a b s1 t1 u1
    refine ⟨rfl, fun p hp e => h0 ?_, ?_⟩
    · rw [← u2]; exact List.mem_map.2 ⟨p, hp, by simp [e]⟩
    · have hn : ps.length = n := by rw [← b', ← u2, List.length_map]
      simp only [Shape.columns, Columns.add, u2, hn, t2, List.cons_append, List.nil_append]
  · simp at h

/-- **What a reader accepts was written that way.**  A list of shapes has one form. -/
theorem encode_decode {c : List ℕ × Columns V} {gs : List (Shape V)} (h : decode c = some gs) :
    encode gs = c ∧ ∀ g ∈ gs, g.Proper := by
  obtain ⟨ks, c⟩ := c
  rw [decode] at h
  dsimp only at h
  suffices ∀ poly, readShapes poly ks c = some gs → gs.map Shape.kind = ks ∧ (∀ g ∈ gs, g.Proper) ∧
      gs.foldr (fun g c => (g.columns poly).add c) .empty = c by
    obtain ⟨h1, h2, h3⟩ := this _ h
    refine ⟨?_, h2⟩
    rw [encode, h1]
    exact Prod.ext rfl h3
  clear h
  intro poly h
  induction ks generalizing c gs with
  | nil =>
    unfold readShapes at h
    split at h
    · cases Option.some.inj h; exact ⟨rfl, by simp, rfl⟩
    · simp at h
    · next h' => simp at h'
  | cons k ks ih =>
    rw [readShapes] at h
    obtain ⟨⟨g, d⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨gs, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a1, a2, a3⟩ := readShape_some h1
    obtain ⟨b1, b2, b3⟩ := ih _ h2
    exact ⟨by simp [a1, b1], List.forall_mem_cons.2 ⟨a2, b2⟩, by rw [List.foldr_cons, b3, a3]⟩

/-! ### Moving the vertices -/

theorem Shape.columns_map (poly : Bool) (f : V → W) (g : Shape V) :
    (g.map f).columns poly = (g.columns poly).map f := by
  cases g <;> cases poly <;>
    simp [Shape.map, Shape.columns, lineLengths, Columns.map, Function.comp_def, List.map_flatten]

theorem encode_map (f : V → W) (gs : List (Shape V)) :
    encode (gs.map (Shape.map f)) = ((encode gs).1, (encode gs).2.map f) := by
  have hk : (gs.map (Shape.map f)).map Shape.kind = gs.map Shape.kind := by
    rw [List.map_map]; exact List.map_congr_left fun g _ => by cases g <;> rfl
  rw [encode, encode, hk]
  refine Prod.ext rfl ?_
  dsimp only
  generalize hasPolygon _ = poly
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have := ih (by simpa using (List.cons.inj hk).2)
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, this, Shape.columns_map]
    simp [Columns.add, Columns.map]

theorem Shape.Proper.map {g : Shape V} (h : g.Proper) (f : V → W) : (g.map f).Proper := by
  cases g <;> simp_all [Shape.Proper, Shape.map]

/-- **Moving the vertices does not change which ring is a hole.**  Whatever is done to the vertices, by
rounding for example, the reader gives the same shapes with the vertices moved. -/
theorem decode_map (f : V → W) {c : List ℕ × Columns V} {gs : List (Shape V)} (h : decode c = some gs) :
    decode (c.1, c.2.map f) = some (gs.map (Shape.map f)) := by
  obtain ⟨rfl, h2⟩ := encode_decode h
  rw [← encode_map]
  refine decode_encode _ fun g hg => ?_
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact (h2 g' hg').map f

/-! ### The examples of the specification -/

/-- A point, three polygons in one, and a polygon: only the collection has its length written. -/
theorem threshold_example (a b c d e : V) :
    (encode [.point a, .polygons [[[b]], [[c]], [[d]]], .polygon [[e]]]).2.geometries = [3] := rfl

/-- A point, a line and a polygon: the line has its length among the rings. -/
theorem mixed_example (a : V) (l r : List V) : encode [.point a, .line l, .polygon [r]] =
    ([0, 1, 2], ⟨[], [1], [l.length, r.length], a :: (l ++ r)⟩) := by
  simp [encode, Shape.kind, hasPolygon, Shape.columns, lineLengths, Columns.add, Columns.empty]

/-- Without the polygon it is among the parts. -/
theorem line_example (l : List V) : encode [.line l] = ([1], ⟨[], [l.length], [], l⟩) := by
  simp [encode, Shape.kind, hasPolygon, Shape.columns, lineLengths, Columns.add, Columns.empty]

end Geodesy.MapLibre
