import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# What a tile specification has to settle

A tile specification says which points belong to which tile, zoom by zoom.  This file states what
that takes, without a word about projections or files, so that a specification can be held against
it.  `Scheme` is what a specification says; it may say it badly.

1. `Covers`: every point of the domain is in a tile.
2. `Single`: and in one only.
3. `Nested`: the tile above holds the points of the tiles below it.
4. `Respects`: a point that can be written in two ways (180 degrees west and east) is in one tile.

`Sound` is all four.

* `ofRule_sound`: **a rule that computes one tile for each point settles the first two by itself**,
  so a specification should give a rule and not only intervals.
* `Sound.exists_rule`: every sound specification is such a rule.
* `Sound.mem_ancestor`: the four laws reach over any number of zooms.
* `exists_border`: **no specification escapes the question of borders**: on a connected domain with
  two tiles there is a point with points of another tile as near as one likes.  This is the
  well-known fact that a locally constant function on a connected set is constant.  It says nothing
  about rounding in programs; it says that the places near a border do not go away.
-/

namespace Geodesy.Tiles

/-- Which tile holds which point, and which tile is above which. -/
structure Scheme (P : Type*) (T : ℕ → Type*) where
  /-- The specification puts the point into the tile. -/
  Mem : (z : ℕ) → T z → P → Prop
  /-- The tile above. -/
  up : (z : ℕ) → T (z + 1) → T z

namespace Scheme

variable {P : Type*} {T : ℕ → Type*} (S : Scheme P T) (D : Set P) (r : P → P → Prop)

/-- Every point is in a tile, at every zoom. -/
def Covers : Prop := ∀ z, ∀ p ∈ D, ∃ t, S.Mem z t p

/-- No point is in two tiles of a zoom. -/
def Single : Prop := ∀ z, ∀ p ∈ D, ∀ t t', S.Mem z t p → S.Mem z t' p → t = t'

/-- A point of a tile is a point of the tile above. -/
def Nested : Prop := ∀ z, ∀ p ∈ D, ∀ t, S.Mem (z + 1) t p → S.Mem z (S.up z t) p

/-- Two ways to write a point lead to the same tiles. -/
def Respects : Prop := ∀ p ∈ D, ∀ q ∈ D, r p q → ∀ z t, S.Mem z t p ↔ S.Mem z t q

/-- **What a tile specification has to settle.** -/
structure Sound : Prop where
  covers : S.Covers D
  single : S.Single D
  nested : S.Nested D
  respects : S.Respects D r

/-- The specification given by a rule that computes the tile of a point. -/
def ofRule (f : (z : ℕ) → P → T z) (up : (z : ℕ) → T (z + 1) → T z) : Scheme P T where
  Mem z t p := f z p = t
  up := up

/-- **A rule settles by itself that every point has one tile.**  What is left to check is that it
goes with the tiles above and with the ways to write a point. -/
theorem ofRule_sound {f : (z : ℕ) → P → T z} {up : (z : ℕ) → T (z + 1) → T z}
    (hup : ∀ z, ∀ p ∈ D, up z (f (z + 1) p) = f z p)
    (hr : ∀ p ∈ D, ∀ q ∈ D, r p q → ∀ z, f z p = f z q) : (ofRule f up).Sound D r where
  covers z p _ := ⟨f z p, rfl⟩
  single _ _ _ _ _ h h' := h.symm.trans h'
  nested z p hp t h := by
    show f z p = up z t
    rw [← hup z p hp, show f (z + 1) p = t from h]
  respects p hp q hq h z t := by
    show f z p = t ↔ f z q = t
    rw [hr p hp q hq h z]

variable {S D r}

/-- **Every sound specification is a rule.** -/
theorem Sound.exists_rule (h : S.Sound D r) : ∃ f : (z : ℕ) → D → T z,
    (∀ z (p : D) t, S.Mem z t p ↔ f z p = t) ∧ (∀ z p, S.up z (f (z + 1) p) = f z p) ∧
      ∀ p q : D, r p q → ∀ z, f z p = f z q := by
  choose f hf using fun z (p : D) => h.covers z p p.2
  have key : ∀ z (p : D) t, S.Mem z t p ↔ f z p = t := fun z p t =>
    ⟨fun ht => h.single z p p.2 _ _ (hf z p) ht, fun e => e ▸ hf z p⟩
  refine ⟨f, key, fun z p => ?_, fun p q hpq z => ?_⟩
  · exact ((key z p _).1 (h.nested z p p.2 _ (hf (z + 1) p))).symm
  · exact (key z p _).1 ((h.respects p p.2 q q.2 hpq z _).2 (hf z q))

/-- The tile `k` zooms above. -/
def ancestor (S : Scheme P T) {z : ℕ} : (k : ℕ) → T (z + k) → T z
  | 0, t => t
  | k + 1, t => S.ancestor k (S.up (z + k) t)

/-- **The points of a tile are points of all tiles above it.** -/
theorem Nested.mem_ancestor (h : S.Nested D) {z : ℕ} (k : ℕ) {t : T (z + k)} {p : P} (hp : p ∈ D)
    (ht : S.Mem (z + k) t p) : S.Mem z (S.ancestor k t) p := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ih (h _ p hp _ ht)

/-- **Two tiles that share a point are above one another**, at any two zooms: tiles never overlap
in part. -/
theorem Sound.eq_ancestor (h : S.Sound D r) {z : ℕ} (k : ℕ) {t : T (z + k)} {s : T z} {p : P}
    (hp : p ∈ D) (ht : S.Mem (z + k) t p) (hs : S.Mem z s p) : S.ancestor k t = s :=
  h.single z p hp _ _ (h.nested.mem_ancestor k hp ht) hs

/-- The same tiles under other names. -/
def relabel {T' : ℕ → Type*} (S : Scheme P T) (e : ∀ z, T z ≃ T' z) : Scheme P T' where
  Mem z t p := S.Mem z ((e z).symm t) p
  up z t := e z (S.up z ((e (z + 1)).symm t))

/-- **Other names for the tiles change nothing**, when the tile above is named the same way. -/
theorem Sound.relabel {T' : ℕ → Type*} (h : S.Sound D r) (e : ∀ z, T z ≃ T' z) :
    (S.relabel e).Sound D r where
  covers z p hp := (h.covers z p hp).imp' (e z) fun t ht => by
    show S.Mem z ((e z).symm (e z t)) p
    rwa [Equiv.symm_apply_apply]
  single z p hp t t' ht ht' := (e z).symm.injective (h.single z p hp _ _ ht ht')
  nested z p hp t ht := by
    show S.Mem z ((e z).symm (e z _)) p
    rw [Equiv.symm_apply_apply]
    exact h.nested z p hp _ ht
  respects p hp q hq hpq z t := h.respects p hp q hq hpq z _

/-- The points of `E` put into one tile of each zoom. -/
def extend (S : Scheme P T) (E : Set P) (b : ∀ z, T z) : Scheme P T where
  Mem z t p := (p ∈ E ∧ t = b z) ∨ (p ∉ E ∧ S.Mem z t p)
  up := S.up

/-- **Points left out can be added by hand**, each group to one branch of tiles: how a
specification settles the poles. -/
theorem Sound.extend (h : S.Sound D r) (E : Set P) (b : ∀ z, T z) (hb : ∀ z, S.up z (b (z + 1)) = b z)
    (hr : ∀ p q, r p q → (p ∈ E ↔ q ∈ E)) : (S.extend E b).Sound (D ∪ E) r where
  covers z p hp := by
    by_cases hE : p ∈ E
    · exact ⟨b z, .inl ⟨hE, rfl⟩⟩
    · obtain ⟨t, ht⟩ := h.covers z p (hp.resolve_right hE)
      exact ⟨t, .inr ⟨hE, ht⟩⟩
  single z p hp t t' := by
    rintro (⟨h1, rfl⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact h4.symm
    · exact absurd h1 h3
    · exact absurd h3 h1
    · exact h.single z p (hp.resolve_right h1) t t' h2 h4
  nested z p hp t := by
    rintro (⟨h1, rfl⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨h1, hb z⟩
    · exact .inr ⟨h1, h.nested z p (hp.resolve_right h1) t h2⟩
  respects p hp q hq hpq z t := by
    have e := hr p q hpq
    by_cases hE : p ∈ E
    · exact or_congr (and_congr_left' e) (iff_of_false (fun x => x.1 hE) fun x => x.1 (e.1 hE))
    · have hE' : q ∉ E := fun x => hE (e.2 x)
      exact or_congr (and_congr_left' e) (and_congr (not_congr e)
        (h.respects p (hp.resolve_right hE) q (hq.resolve_right hE') hpq z t))

/-- Two rules for the same tiles give the same specification only when they agree at every point. -/
theorem ofRule_eq_iff {f g : (z : ℕ) → P → T z} {up : (z : ℕ) → T (z + 1) → T z} :
    (∀ z t p, (ofRule f up).Mem z t p ↔ (ofRule g up).Mem z t p) ↔ ∀ z p, f z p = g z p :=
  ⟨fun h z p => ((h z (g z p) p).2 rfl), fun h z t p => by
    show f z p = t ↔ g z p = t
    rw [h z p]⟩

/-- **There is always a border**: when a rule uses two tiles on a connected domain, some point has
points of another tile in every neighbourhood. -/
theorem exists_border [TopologicalSpace P] {D : Set P} (hD : IsPreconnected D) {A : Type*}
    (f : P → A) {a b : P} (ha : a ∈ D) (hb : b ∈ D) (hab : f a ≠ f b) :
    ∃ p ∈ D, ∀ U ∈ nhds p, ∃ q ∈ U, q ∈ D ∧ f q ≠ f p := by
  by_contra hc
  push Not at hc
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine hab (IsPreconnected.constant hD (f := f) (fun p hp => ?_) ha hb)
  obtain ⟨U, hU, h⟩ := hc p hp
  rw [ContinuousWithinAt, nhds_discrete, Filter.tendsto_pure]
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with q hq hqD
  exact h q hq hqD

end Scheme

/-! ### Numbers for tiles -/

/-- No two tiles of any zooms have the same number. -/
def NumbersApart {T : ℕ → Type*} (num : (z : ℕ) → T z → ℕ) : Prop :=
  ∀ z z' (t : T z) (t' : T z'), num z t = num z' t' → (⟨z, t⟩ : Σ z, T z) = ⟨z', t'⟩

/-- The numbers of all tiles up to the zoom `Z` are below `N`. -/
def NumbersFit {T : ℕ → Type*} (num : (z : ℕ) → T z → ℕ) (Z N : ℕ) : Prop :=
  ∀ z ≤ Z, ∀ t : T z, num z t < N

end Geodesy.Tiles
