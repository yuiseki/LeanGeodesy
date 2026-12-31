import LeanGeodesy.Tiles.Directory

/-!
# Looking a tile up by halving, through leaf directories

`Tiles.Directory` says what a look-up should find.  This file is about the steps the published
readers of PMTiles take: halve the list of entries, and when the entry found has run `0`, go on in
the leaf directory it points to.

* `halved_eq_lastFrom`: **halving finds the last entry that does not begin after the tile**, when the
  tile numbers go up.
* `lookup_iff`: so without leaves the reader finds what the entries say, when no run is `0` and none
  reaches into the next entry.
* `follow_iff`: **through leaves of any depth the reader finds what the tile entries below say**, when
  the directories are placed well (`Placed`): what is below an entry does not begin before it and does
  not reach into the next entry.
* `follow_leaves`: **a directory cut into leaves gives the same answers**, when each pointer has the
  number of the first tile of its leaf, as the specification has it.
* `leaf_late`: a pointer with a larger number than that loses a tile; `leaf_overlap`: so does a leaf
  whose last run reaches into the next leaf; `follow_self`: a leaf that points to itself gives no
  answer at any depth.

A directory is a list of entries here, and `dir` gives the directory at an offset and a length.
Reading it from bytes is `decodeDir_encodeDir`; compression is left out.
-/

namespace Geodesy.Tiles

/-! ### Halving a list of entries -/

/-- The number of the `j`-th entry. -/
def idAt (es : List Entry) (j : ℕ) : ℕ := (es[j]?.map Entry.id).getD 0

/-- The entry at which halving ends. -/
def halved (es : List Entry) (i : ℕ) : Option Entry :=
  match search (idAt es) i 0 es.length with
  | 0 => none
  | n + 1 => es[n]?

/-- **Halving finds the last entry that does not begin after `i`**, when the numbers go up. -/
theorem halved_eq_lastFrom {es : List Entry} (h : es.Pairwise fun e e' => e.id < e'.id) (i : ℕ) :
    halved es i = lastFrom es i := by
  have hid : ∀ j (hj : j < es.length), idAt es j = es[j].id := fun j hj => by
    rw [idAt, List.getElem?_eq_getElem hj]; rfl
  have hf : StrictMonoOn (idAt es) (Set.Iio es.length) := fun j hj k hk hjk => by
    rw [hid j hj, hid k hk]
    exact List.pairwise_iff_getElem.1 h j k hj hk hjk
  obtain ⟨-, h1, h2, h3⟩ := search_spec hf i 0 (Nat.zero_le _) (by simp)
  rw [halved]
  generalize search (idAt es) i 0 es.length = s at h1 h2 h3
  have e : es.filter (fun e => e.id ≤ i) = es.take s := by
    conv_lhs => rw [← List.take_append_drop s es]
    rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [List.length_drop] at hj
      have := h3 (s + j) (by omega) (by omega)
      rw [hid _ (by omega)] at this
      rw [List.getElem_drop]
      simpa using this
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [List.length_take] at hj
      have := h2 j (by omega)
      rw [hid _ (by omega)] at this
      rw [List.getElem_take]
      simpa using this
  rw [lastFrom, e]
  cases s with
  | zero => simp
  | succ n => rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left h1, Nat.add_sub_cancel,
      List.getElem?_take_of_lt (Nat.lt_succ_self n)]

/-- **What the published readers do in one directory**: halve, and take the entry when it points to a
leaf (run `0`) or its run reaches the tile. -/
def lookup (es : List Entry) (i : ℕ) : Option Entry :=
  (halved es i).filter fun e => e.run = 0 ∨ i < e.id + e.run

/-- Entries that do not reach into each other and are not empty have numbers that go up. -/
theorem Apart.increasing {es : List Entry} (h : Apart es) (h0 : ∀ e ∈ es, 0 < e.run) :
    es.Pairwise fun e e' => e.id < e'.id :=
  List.Pairwise.imp_of_mem (fun {a b} ha _ hab => by have := h0 a ha; omega) h

/-- Without leaves it is `find`. -/
theorem lookup_eq_find {es : List Entry} (h : es.Pairwise fun e e' => e.id < e'.id)
    (h0 : ∀ e ∈ es, 0 < e.run) (i : ℕ) : lookup es i = find es i := by
  rw [lookup, find, halved_eq_lastFrom h]
  cases hl : lastFrom es i with
  | none => rfl
  | some e =>
    have he : e ∈ es := (List.mem_filter.1 (List.mem_of_getLast? hl)).1
    have := h0 e he
    simp [Option.filter_some, this.ne']

/-- **Without leaves the reader finds what the entries say.** -/
theorem lookup_iff {es : List Entry} (h : Apart es) (h0 : ∀ e ∈ es, 0 < e.run) (i : ℕ) (e : Entry) :
    lookup es i = some e ↔ e ∈ es ∧ e.Holds i := by
  rw [lookup_eq_find (h.increasing h0) h0, find_iff h]

/-! ### Through leaves -/

variable (dir : ℕ × ℕ → Option (List Entry))

/-- **What the published readers do**: look up, and go on in the leaf when there is one, through at
most `d` directories. -/
def follow : ℕ → List Entry → ℕ → Option Entry
  | 0, _, _ => none
  | d + 1, es, i => (lookup es i).bind fun e =>
      if e.run = 0 then (dir (e.offset, e.length)).bind fun l => follow d l i else some e

/-- All entries for tiles in at most `d` directories, one below the other. -/
def contents : ℕ → List Entry → List Entry
  | 0, _ => []
  | d + 1, es => es.flatMap fun e =>
      if e.run = 0 then (dir (e.offset, e.length)).elim [] (contents d) else [e]

/-- The entries for tiles at or below one entry. -/
def below (d : ℕ) (e : Entry) : List Entry :=
  if e.run = 0 then (dir (e.offset, e.length)).elim [] (contents dir d) else [e]

/-- **The directories are placed well**: the numbers go up, what is below an entry does not begin
before it and does not reach into the next one, and so on in the leaves. -/
def Placed : ℕ → List Entry → Prop
  | 0, _ => True
  | d + 1, es => (es.Pairwise fun e e' => e.id < e'.id ∧ ∀ c ∈ below dir d e, c.id + c.run ≤ e'.id) ∧
      ∀ e ∈ es, (∀ c ∈ below dir d e, e.id ≤ c.id) ∧
        (e.run = 0 → ∀ l, dir (e.offset, e.length) = some l → Placed d l)

variable {dir}

/-- **Through leaves of any depth the reader finds what the tile entries say.** -/
theorem follow_iff {d : ℕ} {es : List Entry} (h : Placed dir d es) (i : ℕ) (e : Entry) :
    follow dir d es i = some e ↔ e ∈ contents dir d es ∧ e.Holds i := by
  induction d generalizing es with
  | zero => simp [follow, contents]
  | succ d ih =>
    obtain ⟨hp, hb⟩ := h
    have hup : es.Pairwise fun e e' => e.id < e'.id := hp.imp fun h => h.1
    have hc : e ∈ contents dir (d + 1) es ↔ ∃ e₁ ∈ es, e ∈ below dir d e₁ := List.mem_flatMap
    -- in the entry that was found, both sides agree
    have key : ∀ e₁ ∈ es, (if e₁.run = 0 then (dir (e₁.offset, e₁.length)).bind fun l => follow dir d l i
        else some e₁) = some e → e₁.run = 0 ∨ i < e₁.id + e₁.run → e₁.id ≤ i →
        e ∈ below dir d e₁ ∧ e.Holds i := by
      intro e₁ h₁ hf hr hi
      by_cases h0 : e₁.run = 0
      · rw [ite_eq_left h0, Option.bind_eq_some_iff] at hf
        obtain ⟨l, hl, hf⟩ := hf
        have := (ih ((hb e₁ h₁).2 h0 l hl)).1 hf
        rw [below, ite_eq_left h0, hl]
        exact this
      · rw [ite_eq_right h0, Option.some.injEq] at hf
        subst hf
        rw [below, ite_eq_right h0]
        exact ⟨List.mem_singleton_self _, hi, hr.resolve_left h0⟩
    rw [follow, lookup, halved_eq_lastFrom hup, hc]
    constructor
    · intro hf
      obtain ⟨e₁, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨h3, h4⟩ := Option.filter_eq_some_iff.1 h1
      obtain ⟨h5, h6⟩ := List.mem_filter.1 (List.mem_of_getLast? h3)
      obtain ⟨h7, h8⟩ := key e₁ h5 h2 (by simpa using h4) (by simpa using h6)
      exact ⟨⟨e₁, h5, h7⟩, h8⟩
    · rintro ⟨⟨e₁, h₁, h2⟩, h3, h4⟩
      have h5 : e₁.id ≤ i := ((hb e₁ h₁).1 e h2).trans h3
      have hl : lastFrom es i = some e₁ := by
        obtain ⟨l, r, rfl⟩ := List.append_of_mem h₁
        have hr : r.filter (fun e => e.id ≤ i) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e' he'
          have := ((List.pairwise_cons.1 (List.pairwise_append.1 hp).2.1).1 e' he').2 e h2
          simp only [decide_eq_true_eq, not_le]
          omega
        rw [lastFrom, List.filter_append, List.filter_cons, ite_eq_left (by simpa using h5), hr,
          List.getLast?_concat]
      rw [hl]
      by_cases h0 : e₁.run = 0
      · rw [below, ite_eq_left h0] at h2
        cases hd : dir (e₁.offset, e₁.length) with
        | none => rw [hd] at h2; simp at h2
        | some l =>
          rw [hd] at h2
          have := (ih ((hb e₁ h₁).2 h0 l hd)).2 ⟨h2, h3, h4⟩
          simp [Option.filter_some, h0, hd, this]
      · rw [below, ite_eq_right h0, List.mem_singleton] at h2
        subst h2
        simp [Option.filter_some, h0, h4]

/-- **A directory cut into leaves gives the same answers.**  `root` has one pointer for each leaf, with
the number of the first tile of that leaf; `dir` finds the leaves. -/
theorem follow_leaves {root : List Entry} {cs : List (List Entry)}
    (hroot : List.Forall₂ (fun e c => e.run = 0 ∧ dir (e.offset, e.length) = some c ∧
      c.head?.map Entry.id = some e.id) root cs)
    (h : Apart cs.flatten) (h0 : ∀ e ∈ cs.flatten, 0 < e.run) (i : ℕ) :
    follow dir 2 root i = find cs.flatten i := by
  have h1 : ∀ c : List Entry, (∀ e ∈ c, 0 < e.run) → contents dir 1 c = c := by
    intro c hc
    rw [contents]
    induction c with
    | nil => rfl
    | cons e c ih =>
      rw [List.flatMap_cons, ih fun e he => hc e (List.mem_cons_of_mem _ he),
        ite_eq_right (hc e List.mem_cons_self).ne']
      rfl
  have h2 : contents dir 2 root = cs.flatten ∧ Placed dir 2 root := by
    induction hroot with
    | nil => exact ⟨rfl, List.Pairwise.nil, by simp⟩
    | @cons e c root cs hc hr ih =>
      obtain ⟨e0, hd, hh⟩ := hc
      rw [List.flatten_cons] at h h0
      have hA := List.pairwise_append.1 h
      have c0 : ∀ e ∈ c, 0 < e.run := fun e he => h0 e (List.mem_append_left _ he)
      obtain ⟨ih1, ih2, ih3⟩ := ih hA.2.1 fun e he => h0 e (List.mem_append_right _ he)
      have hbe : below dir 1 e = c := by rw [below, ite_eq_left e0, hd]; exact h1 c c0
      obtain ⟨x, t, rfl⟩ : ∃ x t, c = x :: t := by
        cases c with
        | nil => simp at hh
        | cons x t => exact ⟨x, t, rfl⟩
      have hx : x.id = e.id := by simpa using hh
      have hge : ∀ y ∈ x :: t, e.id ≤ y.id := by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx.ge
        · have := (List.pairwise_cons.1 hA.1).1 y hy
          omega
      -- a later pointer has the number of a later tile
      have hlater : ∀ e' ∈ root, ∃ y ∈ cs.flatten, y.id = e'.id := by
        clear ih ih1 ih2 ih3 hA h h0
        induction hr with
        | nil => simp
        | @cons e' c' root cs hc' _ ih =>
          intro e'' he''
          rcases List.mem_cons.1 he'' with rfl | he''
          · obtain ⟨-, -, hh'⟩ := hc'
            obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.1 hh'
            exact ⟨y, List.mem_append_left _ (List.mem_of_mem_head? hy), hy'⟩
          · obtain ⟨y, hy, hy'⟩ := ih e'' he''
            exact ⟨y, List.mem_append_right _ hy, hy'⟩
      refine ⟨?_, List.pairwise_cons.2 ⟨fun e' he' => ?_, ih2⟩, fun e' he' => ?_⟩
      · rw [List.flatten_cons, ← ih1]
        show below dir 1 e ++ contents dir 2 root = _
        rw [hbe]
      · obtain ⟨y, hy, hy'⟩ := hlater e' he'
        have k := fun z hz => hA.2.2 z hz y hy
        rw [hbe]
        refine ⟨?_, fun z hz => by have := k z hz; omega⟩
        have := k x List.mem_cons_self
        have := c0 x List.mem_cons_self
        omega
      · rcases List.mem_cons.1 he' with rfl | he'
        · refine ⟨by rw [hbe]; exact hge, fun _ l hl => ?_⟩
          rw [hd, Option.some.injEq] at hl
          subst hl
          have b1 : ∀ y ∈ x :: t, below dir 0 y = [y] := fun y hy => by
            rw [below, ite_eq_right (c0 y hy).ne']
          refine ⟨List.Pairwise.imp_of_mem (fun {a b} ha _ hab => ?_) hA.1, fun y hy => ?_⟩
          · have := c0 a ha
            rw [b1 a ha]
            exact ⟨by omega, fun z hz => by rw [List.mem_singleton.1 hz]; exact hab⟩
          · rw [b1 y hy]
            exact ⟨fun z hz => by rw [List.mem_singleton.1 hz], fun h => absurd h (c0 y hy).ne'⟩
        · exact ih3 e' he'
  refine Option.ext fun e => ?_
  rw [follow_iff h2.2, h2.1, find_iff h]

/-! ### Leaves placed badly -/

/-- **A pointer with a larger number than its first tile loses that tile.**  The leaf holds `5` and
`6`, the pointer says `6`. -/
theorem leaf_late :
    let leaf : List Entry := [⟨5, 0, 1, 1⟩, ⟨6, 1, 1, 1⟩]
    let dir : ℕ × ℕ → Option (List Entry) := fun _ => some leaf
    find leaf 5 = some ⟨5, 0, 1, 1⟩ ∧ follow dir 2 [⟨6, 0, 9, 0⟩] 5 = none ∧
      follow dir 2 [⟨5, 0, 9, 0⟩] 5 = some ⟨5, 0, 1, 1⟩ := by
  decide +kernel

/-- **A run that reaches into the next leaf loses a tile**: `5, 6, 7` in one leaf, `6` in the next, and
`7` is not found. -/
theorem leaf_overlap :
    let dir : ℕ × ℕ → Option (List Entry) := fun p =>
      if p.1 = 0 then some [⟨5, 100, 10, 3⟩] else some [⟨6, 200, 10, 1⟩]
    (Entry.Holds ⟨5, 100, 10, 3⟩ 7) ∧ follow dir 2 [⟨5, 0, 9, 0⟩, ⟨6, 9, 9, 0⟩] 7 = none := by
  refine ⟨⟨by decide, by decide⟩, by decide +kernel⟩

/-- **A leaf that points to itself gives no answer**, however deep a reader goes. -/
theorem follow_self (d i : ℕ) :
    follow (fun _ => some [⟨0, 0, 1, 0⟩]) d [⟨0, 0, 1, 0⟩] i = none := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : lookup [⟨0, 0, 1, 0⟩] i = some ⟨0, 0, 1, 0⟩ := by
      rw [lookup, halved_eq_lastFrom (List.pairwise_singleton _ _)]
      simp [lastFrom]
    rw [follow, h]
    simpa using ih

end Geodesy.Tiles
