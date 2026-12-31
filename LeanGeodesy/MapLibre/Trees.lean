import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Triangle trees of MapLibre tiles, version 2

Version 2 stores triangles as trees of neighbours.  Each triangle has a symbol of two bits, which says across
which of its two free edges a child lies, and each tree has a cycle: the two ends of the edge where its first
triangle is entered, and then one corner for each triangle.

* `readForest_of`: the symbols and the cycles give the trees back, and so the triangles.
* `readForest_sound`: whatever the reader accepts was written from some trees, so nothing is accepted by
  accident.
* `visit_eq`: the steps in the text of the format, which look up each corner by its place, give the triangles.
* `sum_edges`: the cycle is the outline of the triangles.  Edges inside the tree cancel.
* `exists_forest`: every list of triangles can be stored.

The format is experimental and may change.
-/

namespace Geodesy.MapLibre

/-- A tree of triangles, or nothing.  Each triangle has a corner; the other two come from its parent. -/
inductive TriTree (α : Type*)
  | nil
  | node (first : TriTree α) (corner : α) (second : TriTree α)

namespace TriTree

variable {α : Type*}

/-- How many triangles there are. -/
def size : TriTree α → ℕ
  | nil => 0
  | node l _ r => l.size + r.size + 1

/-- Whether there is a triangle. -/
def some? : TriTree α → Bool
  | nil => false
  | node _ _ _ => true

/-- The symbols, each triangle before its children. -/
def symbols : TriTree α → List ℕ
  | nil => []
  | node l _ r => (l.some?.toNat + 2 * r.some?.toNat) :: (l.symbols ++ r.symbols)

/-- The corners, each between those of its children. -/
def corners : TriTree α → List α
  | nil => []
  | node l a r => l.corners ++ a :: r.corners

/-- The triangles when the first is entered from `p` to `q`. -/
def triangles (p q : α) : TriTree α → List (α × α × α)
  | nil => []
  | node l a r => (p, q, a) :: (l.triangles a q ++ r.triangles p a)

/-- Forget the corners. -/
def shape : TriTree α → TriTree Unit
  | nil => nil
  | node l _ r => node l.shape () r.shape

theorem length_symbols (t : TriTree α) : t.symbols.length = t.size := by
  induction t with
  | nil => rfl
  | node l a r hl hr => simp [symbols, size, hl, hr]

theorem length_corners (t : TriTree α) : t.corners.length = t.size := by
  induction t with
  | nil => rfl
  | node l a r hl hr => simp [corners, size, hl, hr]; omega

theorem length_triangles (t : TriTree α) (p q : α) : (t.triangles p q).length = t.size := by
  induction t generalizing p q with
  | nil => rfl
  | node l a r hl hr => simp [triangles, size, hl, hr]

theorem some?_shape (t : TriTree α) : t.shape.some? = t.some? := by cases t <;> rfl

theorem size_shape (t : TriTree α) : t.shape.size = t.size := by
  induction t with
  | nil => rfl
  | node l a r hl hr => simp [shape, size, hl, hr]

theorem symbols_shape (t : TriTree α) : t.shape.symbols = t.symbols := by
  induction t with
  | nil => rfl
  | node l a r hl hr => simp [shape, symbols, hl, hr, some?_shape]

/-! ### Reading a tree -/

/-- Read the symbols of a tree if there is one.  The first number bounds the depth. -/
def readShape : ℕ → Bool → List ℕ → Option (TriTree Unit × List ℕ)
  | _, false, ss => some (nil, ss)
  | 0, true, _ => none
  | _ + 1, true, [] => none
  | n + 1, true, s :: ss => if s ≤ 3 then
      (readShape n (s % 2 == 1) ss).bind fun l => (readShape n (s / 2 == 1) l.2).map fun r =>
        (node l.1 () r.1, r.2)
    else none

theorem readShape_symbols (t : TriTree Unit) (n : ℕ) (hn : t.size ≤ n) (rest : List ℕ) :
    readShape n t.some? (t.symbols ++ rest) = some (t, rest) := by
  induction t generalizing n rest with
  | nil => cases n <;> rfl
  | node l a r hl hr =>
    obtain _ | n := n
    · simp [size] at hn
    · simp only [size] at hn
      have h1 : ((l.some?.toNat + 2 * r.some?.toNat) % 2 == 1) = l.some? := by
        cases l.some? <;> cases r.some? <;> rfl
      have h2 : ((l.some?.toNat + 2 * r.some?.toNat) / 2 == 1) = r.some? := by
        cases l.some? <;> cases r.some? <;> rfl
      have h3 : l.some?.toNat + 2 * r.some?.toNat ≤ 3 := by
        cases l.some? <;> cases r.some? <;> decide
      rw [symbols, List.cons_append, show (node l a r).some? = true from rfl, readShape,
        ite_eq_left h3, h1, h2, List.append_assoc, hl n (by omega), Option.bind_some]
      dsimp only
      rw [hr n (by omega)]
      rfl

theorem readShape_sound {n : ℕ} {b : Bool} {ss : List ℕ} {t : TriTree Unit} {rest : List ℕ}
    (h : readShape n b ss = some (t, rest)) : t.some? = b ∧ ss = t.symbols ++ rest := by
  induction n generalizing b ss t rest with
  | zero =>
    cases b
    · simp only [readShape, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · simp [readShape] at h
  | succ n ih =>
    cases b
    · simp only [readShape, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · cases ss with
      | nil => simp [readShape] at h
      | cons s ss =>
        simp only [readShape] at h
        split at h
        · rename_i hs
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨l, u⟩, h1, ⟨r, v⟩, h2, rfl, rfl⟩ := h
          obtain ⟨h3, h4⟩ := ih h1
          obtain ⟨h5, h6⟩ := ih h2
          dsimp only at h3 h4 h5 h6 ⊢
          refine ⟨rfl, ?_⟩
          rw [symbols, h3, h5, h4, h6]
          have : s = (s % 2 == 1).toNat + 2 * (s / 2 == 1).toNat := by
            interval_cases s <;> rfl
          simp only [List.cons_append, List.append_assoc]
          exact congrArg (· :: _) this
        · exact absurd h (by simp)

/-- Give the triangles their corners, from the front of a list. -/
def fill : TriTree Unit → List α → Option (TriTree α × List α)
  | nil, cs => some (nil, cs)
  | node l _ r, cs => (fill l cs).bind fun x => match x.2 with
      | [] => none
      | a :: cs => (fill r cs).map fun y => (node x.1 a y.1, y.2)

theorem fill_corners (t : TriTree α) (rest : List α) :
    fill t.shape (t.corners ++ rest) = some (t, rest) := by
  induction t generalizing rest with
  | nil => rfl
  | node l a r hl hr => simp [shape, corners, fill, hl, hr]

theorem fill_sound {s : TriTree Unit} {cs rest : List α} {t : TriTree α} (h : fill s cs = some (t, rest)) :
    t.shape = s ∧ cs = t.corners ++ rest := by
  induction s generalizing cs rest t with
  | nil =>
    simp only [fill, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | node l u r hl hr =>
    simp only [fill, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, us⟩, h1, h2⟩ := h
    cases us with
    | nil => simp at h2
    | cons a us =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
      obtain ⟨⟨y, vs⟩, h3, rfl, rfl⟩ := h2
      obtain ⟨h4, h5⟩ := hl h1
      obtain ⟨h6, h7⟩ := hr h3
      dsimp only at h4 h5 h6 h7 ⊢
      exact ⟨by rw [shape, h4, h6], by rw [h5, h7, corners]; simp⟩

/-! ### The steps in the text of the format -/

/-- Visit a triangle: its corner is at the place `lo` plus the size of its first child. -/
def visit [Inhabited α] (cs : List α) : ℕ → α → α → TriTree Unit → List (α × α × α)
  | _, _, _, nil => []
  | lo, p, q, node l _ r =>
    let a := cs.getD (lo + l.size) default
    (p, q, a) :: (visit cs lo a q l ++ visit cs (lo + l.size + 1) p a r)

/-- **The steps of the format give the triangles.** -/
theorem visit_eq [Inhabited α] (t : TriTree α) (before rest : List α) (p q : α) :
    visit (before ++ t.corners ++ rest) before.length p q t.shape = t.triangles p q := by
  induction t generalizing before rest p q with
  | nil => rfl
  | node l a r hl hr =>
    have h1 : (before ++ (l.corners ++ a :: r.corners) ++ rest).getD (before.length + l.shape.size) default = a := by
      rw [size_shape, ← length_corners, List.getD_eq_getElem?_getD]
      simp
    simp only [shape, corners, visit, triangles, h1]
    have h2 := hl before (a :: r.corners ++ rest) a q
    have h3 := hr (before ++ l.corners ++ [a]) rest p a
    rw [show (before ++ l.corners ++ [a]).length = before.length + l.shape.size + 1 by
      simp [length_corners, size_shape]; omega] at h3
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2 h3 ⊢
    rw [h2, h3]

/-! ### The outline -/

/-- The sum of a weight along a path from `p` through a list to `q`. -/
def along {M : Type*} [AddCommGroup M] (w : α → α → M) (p : α) : List α → α → M
  | [], q => w p q
  | a :: l, q => w p a + along w a l q

theorem along_append {M : Type*} [AddCommGroup M] (w : α → α → M) (p a q : α) (l m : List α) :
    along w p (l ++ a :: m) q = along w p l a + along w a m q := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, along, ih, add_assoc]

/-- The sum of a weight over the three edges of a triangle. -/
def around {M : Type*} [AddCommGroup M] (w : α → α → M) (t : α × α × α) : M :=
  w t.1 t.2.1 + w t.2.1 t.2.2 + w t.2.2 t.1

/-- **The cycle is the outline of the triangles**: for a weight that changes its sign with the direction of an
edge, the sum over the edges of all triangles is the sum along the cycle.  With `x₁ y₂ - x₂ y₁` as the weight
this says that the areas agree. -/
theorem sum_edges {M : Type*} [AddCommGroup M] (w : α → α → M) (hw : ∀ a b, w a b = -w b a)
    (t : TriTree α) (p q : α) :
    ((t.triangles p q).map (around w)).sum = w p q + along w q t.corners p := by
  induction t generalizing p q with
  | nil => simp [triangles, corners, along, hw q p]
  | node l a r hl hr =>
    simp only [triangles, corners, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hl, hr,
      along_append, around]
    rw [hw a q, hw p a]
    abel

end TriTree

/-! ### Several trees -/

/-- A tree with the edge where it is entered. -/
structure Rooted (α : Type*) where
  start : α
  stop : α
  first : TriTree α
  corner : α
  second : TriTree α

namespace Rooted

variable {α : Type*}

/-- The tree. -/
def tree (t : Rooted α) : TriTree α := .node t.first t.corner t.second

/-- Its cycle: the edge and then the corners. -/
def cycle (t : Rooted α) : List α := t.start :: t.stop :: t.tree.corners

/-- Its triangles. -/
def triangles (t : Rooted α) : List (α × α × α) := t.tree.triangles t.start t.stop

/-- A tree of `n` triangles has `n + 2` entries in its cycle. -/
theorem length_cycle (t : Rooted α) : t.cycle.length = t.triangles.length + 2 := by
  simp [cycle, triangles, TriTree.length_corners, TriTree.length_triangles]

end Rooted

variable {α : Type*}

/-- Read a tree from the symbols and the cycles. -/
def readRooted (ss : List ℕ) (cs : List α) : Option (Rooted α × List ℕ × List α) :=
  (TriTree.readShape ss.length true ss).bind fun x => match cs with
    | p :: q :: cs => (TriTree.fill x.1 cs).bind fun y => match y.1 with
        | .nil => none
        | .node l a r => some (⟨p, q, l, a, r⟩, x.2, y.2)
    | _ => none

theorem readRooted_of (t : Rooted α) (ss : List ℕ) (cs : List α) :
    readRooted (t.tree.symbols ++ ss) (t.cycle ++ cs) = some (t, ss, cs) := by
  have h := TriTree.readShape_symbols t.tree.shape (t.tree.symbols ++ ss).length
    (by rw [TriTree.size_shape, List.length_append, TriTree.length_symbols]; omega) ss
  rw [TriTree.symbols_shape, TriTree.some?_shape] at h
  rw [readRooted, show true = t.tree.some? from rfl, h, Option.bind_some]
  simp only [Rooted.cycle, List.cons_append]
  rw [TriTree.fill_corners, Option.bind_some]
  rfl

theorem readRooted_sound {ss ss' : List ℕ} {cs cs' : List α} {t : Rooted α}
    (h : readRooted ss cs = some (t, ss', cs')) : ss = t.tree.symbols ++ ss' ∧ cs = t.cycle ++ cs' := by
  simp only [readRooted, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s, u⟩, h1, h2⟩ := h
  match cs, h2 with
  | p :: q :: cs, h2 =>
    simp only [Option.bind_eq_some_iff] at h2
    obtain ⟨⟨y, v⟩, h3, h4⟩ := h2
    cases y with
    | nil => simp at h4
    | node l a r =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl⟩ := h4
      obtain ⟨h5, h6⟩ := TriTree.fill_sound h3
      obtain ⟨-, h7⟩ := TriTree.readShape_sound h1
      refine ⟨?_, by rw [h6]; rfl⟩
      rw [h7, ← h5, TriTree.symbols_shape]; rfl

/-- Read trees until the symbols end.  The cycles must end with them.  The first number bounds the steps. -/
def readTrees : ℕ → List ℕ → List α → Option (List (Rooted α))
  | _, [], cs => if cs.isEmpty then some [] else none
  | 0, _ :: _, _ => none
  | n + 1, s :: ss, cs => (readRooted (s :: ss) cs).bind fun x => (readTrees n x.2.1 x.2.2).map (x.1 :: ·)

/-- Read all trees. -/
def readForest (ss : List ℕ) (cs : List α) : Option (List (Rooted α)) := readTrees ss.length ss cs

theorem readTrees_of (ts : List (Rooted α)) (n : ℕ) (hn : (ts.flatMap fun t => t.tree.symbols).length ≤ n) :
    readTrees n (ts.flatMap fun t => t.tree.symbols) (ts.flatMap Rooted.cycle) = some ts := by
  induction ts generalizing n with
  | nil => cases n <;> rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    rw [List.flatMap_cons, List.length_append] at hn
    have h1 : t.tree.symbols = _ :: (t.first.symbols ++ t.second.symbols) := rfl
    have h2 := readRooted_of t (ts.flatMap fun t => t.tree.symbols) (ts.flatMap Rooted.cycle)
    rw [h1, List.length_cons] at hn
    obtain _ | n := n
    · omega
    · rw [h1, List.cons_append] at h2 ⊢
      rw [readTrees, h2, Option.bind_some]
      rw [ih n (by omega)]; rfl

/-- **The trees are read back.** -/
theorem readForest_of (ts : List (Rooted α)) :
    readForest (ts.flatMap fun t => t.tree.symbols) (ts.flatMap Rooted.cycle) = some ts :=
  readTrees_of ts _ le_rfl

/-- **Whatever is accepted was written from the trees that are read.** -/
theorem readForest_sound {ss : List ℕ} {cs : List α} {ts : List (Rooted α)} (h : readForest ss cs = some ts) :
    ss = ts.flatMap (fun t => t.tree.symbols) ∧ cs = ts.flatMap Rooted.cycle := by
  rw [readForest] at h
  generalize ss.length = n at h
  induction n generalizing ss cs ts with
  | zero =>
    cases ss with
    | nil => cases cs <;> simp_all [readTrees]
    | cons s ss => simp [readTrees] at h
  | succ n ih =>
    cases ss with
    | nil => cases cs <;> simp_all [readTrees]
    | cons s ss =>
      simp only [readTrees, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨t, u, v⟩, h1, us, h2, rfl⟩ := h
      obtain ⟨h3, h4⟩ := readRooted_sound h1
      obtain ⟨h5, h6⟩ := ih h2
      dsimp only at h5 h6
      rw [List.flatMap_cons, List.flatMap_cons, ← h5, ← h6]
      exact ⟨h3, h4⟩

/-- **Every list of triangles can be stored**, if only with each triangle as a tree of its own. -/
theorem exists_forest (l : List (α × α × α)) : ∃ ts : List (Rooted α), ts.flatMap Rooted.triangles = l := by
  refine ⟨l.map fun t => ⟨t.1, t.2.1, .nil, t.2.2, .nil⟩, ?_⟩
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl

/-- The example in the text of the format: a triangle, a polygon with a hole, and a triangle. -/
example : (readForest [0, 2, 1, 1, 2, 1, 0, 0] [0, 2, 1, 3, 6, 8, 7, 6, 3, 5, 4, 9, 11, 10]).map
    (·.flatMap Rooted.triangles) = some [(0, 2, 1), (3, 6, 8), (3, 8, 4), (4, 8, 5), (5, 8, 7), (5, 7, 3),
      (3, 7, 6), (9, 11, 10)] := by rfl

end Geodesy.MapLibre
