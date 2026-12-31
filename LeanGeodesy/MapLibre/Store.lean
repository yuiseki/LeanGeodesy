import LeanGeodesy.MapLibre.Layer2

/-!
# Every layer of version 2 can be written

`Two.readBody_of` says that a layer is read back from any of its bytes.  Here is the other half.

* `Two.exists_body`: **every good layer has bytes**, when its numbers fit into 32 bits.

So the conditions on the bytes do not contradict each other.
-/

namespace Geodesy.MapLibre.Two

open Elevation (writeVarint)

/-- The numbers have at most 32 bits. -/
def Small (l : List ℕ) : Prop := ∀ n ∈ l, n < 2 ^ 32

theorem exists_ints {b : ℕ} (signed : Bool) {ext : ℕ} (he : ext < 4) (implied : Option ℕ)
    (l : List (BitVec (8 * b))) : ∃ w, IsInts signed ext implied l w :=
  ⟨_, .raw, true, _, he, nofun, rfl, rfl⟩

theorem exists_nats {ext : ℕ} (he : ext < 4) (implied : Option ℕ) {l : List ℕ} (h : Small l) :
    ∃ w, IsNats ext implied l w := by
  obtain ⟨w, hw⟩ := exists_ints false he implied (l.map (BitVec.ofNat (8 * 4)))
  refine ⟨w, _, ?_, hw⟩
  rw [List.map_map]
  exact (List.map_congr_left fun n hn => by
    rw [Function.comp_apply, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (h n hn)).trans (List.map_id l)

theorem exists_field (l : List Bool) : ∃ w, IsField false l w := ⟨pack l, holdsBits_pack l⟩

theorem exists_bools (implied : Option ℕ) (l : List Bool) : ∃ w, IsBools implied l w := by
  obtain ⟨w, hw⟩ := exists_field l
  exact ⟨_, false, true, w, nofun, hw, rfl⟩

theorem exists_dict {ext : ℕ} (he : ext < 4) (implied : Option ℕ) (later : ℕ → Option ℕ) {l : List (List ℕ)}
    (h : Small (l.map List.length)) : ∃ w, IsDict false ext implied later l w := by
  obtain ⟨w, hw⟩ := exists_nats he implied h
  exact ⟨_, false, _, _, w, hw, ⟨rfl, [], rfl, (List.append_nil _).symm⟩, rfl⟩

theorem exists_strings (implied : Option ℕ) {l : List (List ℕ)} (h : Small (l.map List.length)) :
    ∃ w, IsStrings implied l w := by
  obtain ⟨w, hw⟩ := exists_dict (ext := 0) (by decide) implied some h
  exact ⟨w, false, Or.inl hw⟩

/-- The values are of the kind of the column, and strings are not too long. -/
def Values.Sized : Kind → Values → Prop
  | .bool, .bits _ | .int8, .words8 _ | .uint8, .words8 _ | .int32, .words32 _ | .uint32, .words32 _
  | .id32, .words32 _ | .float32, .words32 _ | .int64, .words64 _ | .uint64, .words64 _ | .id64, .words64 _
  | .float64, .words64 _ => True
  | .text, .strings l => Small (l.map List.length)
  | _, _ => False

theorem exists_values (implied : Option ℕ) {k : Kind} {d : Values} (h : d.Sized k) :
    ∃ w, IsValues implied k d w := by
  cases k <;> cases d <;> simp only [Values.Sized] at h
  case bool.bits l => exact exists_bools implied l
  case float32.words32 l => exact ⟨_, true, nofun, Or.inl ⟨true, rfl⟩⟩
  case float64.words64 l => exact ⟨_, true, nofun, Or.inl ⟨true, rfl⟩⟩
  case text.strings l => exact exists_strings implied h
  all_goals exact exists_ints _ (by decide) implied _

theorem exists_presence (shared : List (List Bool)) (p : Option (List Bool)) : ∃ c w, IsPresence shared c p
    w := by
  cases p with
  | none => exact ⟨0, [], rfl, rfl⟩
  | some p =>
    obtain ⟨w, hw⟩ := exists_field p
    exact ⟨1, w, Or.inl ⟨false, rfl, hw⟩⟩

theorem exists_own (implied : Option ℕ) (p : Option (List Bool)) : ∃ w, IsOwn implied p w := by
  cases p with
  | none => exact ⟨[], rfl⟩
  | some p => exact exists_bools implied p

mutual

/-- All numbers in a nested value fit. -/
def Tree.Sized : Tree → Prop
  | .leaf _ k d => d.Sized k
  | .fields _ fs => fs.Sized
  | .list _ ns t => Small ns ∧ t.Sized
  | .map _ ns ks t => Small ns ∧ Small (ks.map List.length) ∧ t.Sized

/-- The same for all fields. -/
def Fields.Sized : Fields → Prop
  | .nil => True
  | .cons _ t fs => t.Sized ∧ fs.Sized

end

mutual

theorem Tree.exists_is : (t : Tree) → (implied : Option ℕ) → t.Sized → ∃ w, t.Is implied w
  | .leaf p k d, implied, h => by
    rw [Tree.Sized] at h
    obtain ⟨v, hv⟩ := exists_own implied p
    obtain ⟨x, hx⟩ := exists_values (pass implied p) h
    exact ⟨_, by rw [Tree.Is]; exact ⟨v, x, hv, hx, rfl⟩⟩
  | .fields p fs, implied, h => by
    rw [Tree.Sized] at h
    obtain ⟨v, hv⟩ := exists_own implied p
    obtain ⟨x, hx⟩ := fs.exists_are (pass implied p) h
    exact ⟨_, by rw [Tree.Is]; exact ⟨v, x, hv, hx, rfl⟩⟩
  | .list p ns t, _, h => by
    rw [Tree.Sized] at h
    obtain ⟨v, hv⟩ := exists_own none p
    obtain ⟨x, hx⟩ := exists_nats (ext := 0) (by decide) none h.1
    obtain ⟨y, hy⟩ := t.exists_is none h.2
    exact ⟨_, by rw [Tree.Is]; exact ⟨v, x, y, hv, hx, hy, rfl⟩⟩
  | .map p ns ks t, _, h => by
    rw [Tree.Sized] at h
    obtain ⟨v, hv⟩ := exists_own none p
    obtain ⟨x, hx⟩ := exists_nats (ext := 0) (by decide) none h.1
    obtain ⟨z, hz⟩ := exists_strings none h.2.1
    obtain ⟨y, hy⟩ := t.exists_is none h.2.2
    exact ⟨_, by rw [Tree.Is]; exact ⟨v, x, z, y, hv, hx, hz, hy, rfl⟩⟩

theorem Fields.exists_are : (fs : Fields) → (implied : Option ℕ) → fs.Sized → ∃ w, fs.Are implied w
  | .nil, _, _ => ⟨[], by rw [Fields.Are]⟩
  | .cons a t fs, implied, h => by
    rw [Fields.Sized] at h
    obtain ⟨x, hx⟩ := t.exists_is implied h.1
    obtain ⟨y, hy⟩ := fs.exists_are implied h.2
    exact ⟨_, by rw [Fields.Are]; exact ⟨x, y, hx, hy, rfl⟩⟩

end

/-! ### Columns -/

/-- All numbers in a column fit, and it is a column that the format knows: numbers of the features have no name, and
a nested value has fields, entries or keys and at most eight levels. -/
def Column.Sized : Column → Prop
  | .values k a _ d => d.Sized k ∧ (k.isId = true → a = [])
  | .shared _ its => (its.flatMap Item.strings).length < 2 ^ 32 ∧ Small ((its.flatMap Item.strings).map
      List.length)
  | .nested _ _ t => t.present = none ∧ 12 ≤ t.code ∧ t.depth ≤ 8 ∧ t.Sized

theorem fits_length {n m : ℕ} {p : Option (List Bool)} (h : FitsBits n m p) : ∀ l ∈ p, l.length = n := by
  cases p with
  | none => simp
  | some p => simpa using h.1

theorem exists_all {α : Type*} {P : α → List ℕ → Prop} {l : List α} (h : ∀ a ∈ l, ∃ w, P a w) :
    ∃ ws, List.Forall₂ P l ws := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨w, hw⟩ := h1
    obtain ⟨ws, hws⟩ := ih h2
    exact ⟨w :: ws, .cons hw hws⟩

/-- Every entry of a list that is in the dictionary has a code. -/
theorem exists_codes {α : Type*} [DecidableEq α] {dict l : List α} (h : ∀ a ∈ l, a ∈ dict) :
    ∃ codes, (∀ n ∈ codes, n < dict.length) ∧ lookupAll dict codes = some l := by
  refine ⟨_, ?_, lookup_dictionary dict l h⟩
  intro n hn
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
  exact List.idxOf_lt_length_iff.2 (h a ha)

theorem exists_column (shared : List (List Bool)) {n : ℕ} {c : Column} (hf : c.Fits n) (hs : c.Sized) :
    ∃ w, IsColumn shared n c w := by
  cases c with
  | values k a p d =>
    obtain ⟨c, v, hv⟩ := exists_presence shared p
    obtain ⟨x, hx⟩ := exists_values (some (countOf n p)) hs.1
    exact ⟨_, c, v, x, hv, fits_length hf.1, hs.2, hx, rfl⟩
  | nested a p t =>
    obtain ⟨c, v, hv⟩ := exists_presence shared p
    obtain ⟨x, hx⟩ := t.exists_is (some (countOf n p)) hs.2.2.2
    exact ⟨_, c, v, x, hv, fits_length hf.1, hs.1, hs.2.1, hs.2.2.1, hx, rfl⟩
  | shared a its =>
    obtain ⟨x, hx⟩ := exists_dict (ext := 0) (by decide) none (fun _ => none) hs.2
    have h : ∀ i ∈ its, ∃ w, IsItem shared n (its.flatMap Item.strings) i w := by
      intro i hi
      obtain ⟨c, v, hv⟩ := exists_presence shared i.present
      have h1 : ∀ s ∈ i.strings, s ∈ its.flatMap Item.strings := fun s hs => List.mem_flatMap.2 ⟨i, hi, hs⟩
      obtain ⟨codes, h2, h3⟩ := exists_codes h1
      obtain ⟨y, hy⟩ := exists_nats (ext := 1) (by decide) (some (countOf n i.present))
        (l := codes) fun m hm => (h2 m hm).trans hs.1
      exact ⟨_, c, _, v, y, hv, fits_length (hf.2 i hi).1, hy, h3, rfl⟩
    obtain ⟨ws, hws⟩ := exists_all h
    exact ⟨_, false, _, x, ws, hx, hws, rfl⟩

/-- All numbers in a measure fit; `solid` says that the layer has triangles in space. -/
def Measure.Sized (n : ℕ) (solid : Bool) (m : Measure) : Prop :=
  m.data.Sized m.kind ∧ m.kind.isId = false ∧ (solid = false → m.triangles = false) ∧ ∀ l ∈ m.present,
      l.length = n

theorem exists_measure (shared : List (List Bool)) {n : ℕ} {solid : Bool} {m : Measure} (h : m.Sized n solid) :
    ∃ w, IsMeasure shared n solid m w := by
  obtain ⟨c, v, hv⟩ := exists_presence shared m.present
  obtain ⟨x, hx⟩ := exists_values none h.1
  exact ⟨_, c, v, x, hv, h.2.2.2, h.2.1, h.2.2.1, hx, rfl⟩

/-! ### Shapes -/

/-- How many vertices a run has. -/
def pieceSize : Piece → ℕ
  | .points n | .ring n | .line n => n

theorem length_stepsFrom (h : Header) (ps : List Piece) (i : ℕ) (run : Option ℕ) (slots : ℕ) :
    (stepsFrom h i run slots ps).length = (ps.map pieceSize).sum := by
  induction ps generalizing i run slots with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [stepsFrom, Piece.steps, ih, pieceSize]

theorem size_pieces {V : Type*} (g : Shape V) : ((pieces g).map pieceSize).sum = (Shape.vertices g).length := by
  cases g <;> simp [pieces, pieceSize, Shape.vertices, List.length_flatten, Function.comp_def]

theorem encode_vertices {V : Type*} (gs : List (Shape V)) : (encode gs).2.vertices = gs.flatMap
    Shape.vertices := by
  rw [encode]
  dsimp only
  generalize hasPolygon _ = poly
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldr_cons, List.flatMap_cons, Columns.add]
    dsimp only
    rw [ih]
    cases g <;> cases poly <;> simp [Shape.columns, lineLengths, Shape.vertices]

/-- The byte about heights is one that the format knows, and without it all vertices are on the ground plane. -/
def Level (axis : Option ℕ) (vs : List Place) : Prop :=
  (∀ a ∈ axis, a < 16) ∧ (axis = none → ∀ v ∈ vs, v.2.2 = 0)

theorem exists_vertices (implied : Option ℕ) {f : ℕ → Option (List Piece)} {axis : Option ℕ} {vs : List Place}
    {ps : List Piece} (h1 : f vs.length = some ps) (h2 : vs.length = (ps.map pieceSize).sum) (h3 : Level
        axis vs) :
    ∃ w, IsVertices implied f axis vs w := by
  let h : Header := ⟨false, 0, false, false, false⟩
  obtain ⟨p, hp⟩ := exists_predicted h rfl rfl axis.isSome ps vs (by rw [length_stepsFrom, h2])
    (fun e => h3.2 (by cases axis <;> simp_all)) (fun _ => (0, 0, 0)) (fun _ => by decide)
  exact ⟨_, h, true, ps, p, nofun, by decide, h3.1, h1, hp, rfl⟩

/-- The triangles have small numbers. -/
def SmallMesh (ts : Mesh) : Prop := Small (ts.map List.length) ∧ Corners (· < 2 ^ 32) ts.flatten

theorem exists_triangles (n : ℕ) {ts : Mesh} (h : SmallMesh ts) : ∃ w, IsTriangles n ts w := by
  let fs : List (Rooted ℕ) := ts.flatten.map fun t => ⟨t.1, t.2.1, .nil, t.2.2, .nil⟩
  have h1 : ∀ l : List (ℕ × ℕ × ℕ), Corners (· < 2 ^ 32) l →
      (l.map fun t => (⟨t.1, t.2.1, .nil, t.2.2, .nil⟩ : Rooted ℕ)).flatMap Rooted.triangles = l ∧
      Small ((l.map fun t => (⟨t.1, t.2.1, .nil, t.2.2, .nil⟩ : Rooted ℕ)).flatMap fun t => t.tree.symbols) ∧
      Small ((l.map fun t => (⟨t.1, t.2.1, .nil, t.2.2, .nil⟩ : Rooted ℕ)).flatMap Rooted.cycle) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, by simp [Small], by simp [Small]⟩
    | cons t l ih =>
      intro hl
      obtain ⟨a1, a2⟩ := List.forall_mem_cons.1 hl
      obtain ⟨b1, b2, b3⟩ := ih a2
      refine ⟨by rw [List.map_cons, List.flatMap_cons, b1]; rfl, ?_, ?_⟩
      · rw [List.map_cons, List.flatMap_cons]
        refine List.forall_mem_append.2 ⟨?_, b2⟩
        simp [Rooted.tree, TriTree.symbols, TriTree.some?]
      · rw [List.map_cons, List.flatMap_cons]
        refine List.forall_mem_append.2 ⟨?_, b3⟩
        simp only [Rooted.cycle, Rooted.tree, TriTree.corners, List.nil_append, List.forall_mem_cons]
        exact ⟨a1.1, a1.2.1, a1.2.2, by simp⟩
  obtain ⟨c1, c2, c3⟩ := h1 _ h.2
  obtain ⟨x, hx⟩ := exists_nats (ext := 0) (by decide) (some n) h.1
  obtain ⟨y, hy⟩ := exists_nats (ext := 0) (by decide) (some n) c2
  obtain ⟨z, hz⟩ := exists_nats (ext := 0) (by decide) (some n) c3
  exact ⟨_, fs, x, y, z, c1, hx, hy, hz, rfl⟩

/-- All numbers of the shapes fit, a polygon has a ring, and triangles in space have heights. -/
def Geometry.Sized (axis : Option ℕ) : Geometry → Prop
  | .shapes gs m => (∀ g ∈ gs, g.Proper) ∧ Small (encode gs).2.geometries ∧ Small (encode gs).2.parts ∧
      Small (encode gs).2.rings ∧ (∀ ts ∈ m, SmallMesh ts) ∧ Level axis (encode gs).2.vertices
  | .areas _ vs ts => SmallMesh ts ∧ Level axis vs
  | .solids gs ts => Small (gs.map List.length) ∧ SmallMesh ts ∧ axis.isSome = true ∧ ∀ a ∈ axis, a < 16

/-- A layout for the shapes. -/
def Geometry.layout : Geometry → ℕ
  | .shapes _ none => 10
  | .shapes _ (some _) => 13
  | .areas _ _ _ => 12
  | .solids _ _ => 14

theorem exists_geometry {axis : Option ℕ} {g : Geometry} (hg : g.Good) (h : g.Sized axis) :
    ∃ c w, c < 8 ∧ IsGeometry g.count c g.layout axis g w := by
  have k7 : ∀ ks : List ℕ, (∀ k ∈ ks, k < 7) → Small ks := fun ks h k hk => (h k hk).trans (by decide)
  cases g with
  | shapes gs m =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨x₀, a₀⟩ := exists_nats (ext := 0) (by decide) (some gs.length) (k7 (encode gs).1 fun k hk => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hk
      cases g <;> simp [Shape.kind])
    obtain ⟨x₁, a₁⟩ := exists_nats (ext := 0) (by decide) (some gs.length) h2
    obtain ⟨x₂, a₂⟩ := exists_nats (ext := 0) (by decide) (some gs.length) h3
    obtain ⟨x₃, a₃⟩ := exists_nats (ext := 0) (by decide) (some gs.length) h4
    have h7 : (encode gs).2.vertices.length = ((gs.flatMap pieces).map pieceSize).sum := by
      rw [encode_vertices]
      clear * -
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.map_append, List.sum_append, ih,
            size_pieces]
    obtain ⟨x₅, a₅⟩ := exists_vertices (some gs.length) (pieces_encode h1) h7 h6
    have hk : ∀ g : Shape Place, Needs (true, true, true) g.kind := fun g => by simp [Needs]
    have hl : (encode gs).1.length = gs.length := by simp [encode]
    have key : ∀ (m : Option Mesh) (l : ℕ) (x₄ : List ℕ), lengthsOf l = (true, true, true) → (l < 12 && l %
        2 == 1) = false →
        (if m.isSome then l = 13 else l < 12) → (match m with
          | none => x₄ = []
          | some ts => IsTriangles gs.length ts x₄) →
        IsGeometry gs.length 0 l axis (.shapes gs m) (x₀ ++ (x₁ ++ (x₂ ++ (x₃ ++ (x₄ ++ x₅))))) := by
      intro m l x₄ e1 e2 e3 e4
      refine ⟨h1, ?_, by decide, e3, x₀, x₁, x₂, x₃, x₄, x₅, Or.inr ⟨rfl, hl, a₀⟩, ?_⟩
      · rw [e1]; exact fun g _ => hk g
      · rw [e1, e2]; exact ⟨a₁, a₂, a₃, e4, a₅, rfl⟩
    cases m with
    | none => exact ⟨0, _, by decide, key none 10 [] (by decide) (by decide) (by simp) rfl⟩
    | some ts =>
      obtain ⟨x₄, a₄⟩ := exists_triangles gs.length (h5 ts rfl)
      exact ⟨0, _, by decide, key (some ts) 13 x₄ (by decide) (by decide) (by simp) a₄⟩
  | areas ks vs ts =>
    obtain ⟨x₀, a₀⟩ := exists_nats (ext := 0) (by decide) (some ks.length) (k7 ks fun k hk => by
      rcases hg.2.1 k hk with rfl | rfl <;> decide)
    obtain ⟨x₁, a₁⟩ := exists_triangles ks.length h.1
    obtain ⟨x₂, a₂⟩ := exists_vertices (some ks.length) (f := fun k => some [.points k]) rfl (by simp
        [pieceSize]) h.2
    exact ⟨0, _, by decide, rfl, by decide, x₀, x₁, x₂, Or.inr ⟨rfl, rfl, a₀⟩, a₁, a₂, rfl⟩
  | solids gs ts =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨x₀, a₀⟩ := exists_nats (ext := 0) (by decide) (some gs.length) h1
    obtain ⟨x₁, a₁⟩ := exists_triangles gs.length h2
    obtain ⟨x₂, a₂⟩ := exists_vertices (some gs.length) (f := solidPieces (gs.map List.length)) (vs := gs.flatten)
      (axis := axis) (ite_eq_left List.length_flatten.symm)
      (by rw [List.length_flatten, List.map_map, show pieceSize ∘ Piece.points = id from rfl, List.map_id])
      ⟨h4, fun e => by rw [e] at h3; simp at h3⟩
    exact ⟨7, _, by decide, rfl, rfl, h3, x₀, x₁, x₂, a₀, a₁, a₂, rfl⟩

/-! ### The layer -/

/-- All numbers of a layer fit.  Areas of which only the triangles are kept have no measures. -/
def Layer.Sized (L : Layer) : Prop :=
  L.grid < 16 ∧ L.geometry.count < 2 ^ 31 ∧ L.columns.length < 2 ^ 32 ∧ L.measures.length < 2 ^ 32 ∧
    L.geometry.Sized L.axis ∧ (L.measures ≠ [] → L.geometry.layout ≠ 12) ∧ (∀ c ∈ L.columns, c.Sized) ∧
      ∀ m ∈ L.measures, m.Sized L.geometry.count (L.geometry.layout == 14)

/-- **Every good layer has bytes.** -/
theorem exists_body {L : Layer} (hg : L.Good) (hs : L.Sized) : ∃ w, IsBody L w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  obtain ⟨c, g, hc, h9⟩ := exists_geometry hg.2.1 h5
  obtain ⟨k, hk⟩ : ∃ k, IsCounts L.columns.length L.measures.length k := by
    unfold IsCounts
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, h3, h4, rfl⟩
  obtain ⟨cs, hcs⟩ := exists_all fun c hc => exists_column [] (hg.2.2.2.2.1 c hc) (h7 c hc)
  obtain ⟨ms, hms⟩ := exists_all fun m hm => exists_measure [] (h8 m hm)
  have hl : L.geometry.layout < 16 ∧ L.geometry.layout ≠ 0 ∧ L.geometry.layout ≠ 1 := by
    unfold Geometry.layout; split <;> decide
  exact ⟨_, hg, c, _, false, [], [], g, k, cs, ms, ⟨h1, hc, hl.1, h2⟩, fun h => ⟨hl.2.1, hl.2.2, h6 h⟩,
    ⟨by decide, nofun, by simp⟩, .nil, h9, hk, hcs, hms, rfl⟩

/-- **A good layer can be written and read back.** -/
theorem exists_readBody {L : Layer} (hg : L.Good) (hs : L.Sized) : ∃ w, readBody w = some L :=
  (exists_body hg hs).imp fun _ => readBody_of

end Geodesy.MapLibre.Two
