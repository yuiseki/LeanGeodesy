import LeanGeodesy.Tiles.AxisRules
import LeanGeodesy.Tiles.RowTable
import LeanGeodesy.Tiles.Scheme
import LeanGeodesy.Tiles.TileOfPoint

/-!
# The tiles of Web Mercator, held against what a tile specification has to settle

A place is a longitude, any real number of radians, and a latitude.  Its tile is found from
`across = λ / 2π + 1/2` and `down = 1/2 - mercatorY φ / 2π`, both `0` to `1` in the square world.

* `edgeScheme_covers`, `edgeScheme_not_single`: **tiles given by their edges alone share the points
  between them.**
* `floorScheme_not_covers`: **rounding down leaves out the meridian of 180 degrees** and the southern
  edge.
* `cutScheme_not_respects`: **putting what is outside into the last tile gives 180 degrees west and
  180 degrees east different tiles**, though they are one meridian.
* `worldScheme_sound`: **going round the world across and staying inside down settles all four**,
  when two ways to write a place differ by whole turns of longitude (`SameTurn`).  What is north or
  south of the square goes into the first or last row by the rule, not because it is drawn there.
* `worldTile_pole`: **the poles are not settled**: a pole has every longitude, and gets different tiles
  for different ones.  Web Mercator does not show the poles, so this matters only to a program that is
  asked for them.
* `worldScheme_south_sound`: and so it does with the rows counted from the south.
* `worldTile_eq_tileOfPoint`: on the half-open square it is the tile of `Tiles.TileOfPoint`, so
  nothing changes for the points that had a tile.
-/

namespace Geodesy.Tiles

open Real Projection

noncomputable section

/-- A longitude in radians, any real number, and a latitude. -/
abbrev Place := ℝ × ℝ

/-- The part of the world to the west of the place. -/
def across (p : Place) : ℝ := p.1 / (2 * π) + 1 / 2

/-- The part of the square world to the north of the place. -/
def down (p : Place) : ℝ := 1 / 2 - mercatorY p.2 / (2 * π)

/-- One place written twice: longitudes a whole number of turns apart. -/
def SameTurn (p q : Place) : Prop := p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n * (2 * π)

theorem across_turn (p : Place) (n : ℤ) (φ : ℝ) : across (p.1 + n * (2 * π), φ) = across p + n := by
  have := pi_pos
  unfold across; field_simp; ring

/-- The latitudes of the square world. -/
def Square : Set Place := {p | 0 ≤ across p ∧ across p ≤ 1 ∧ 0 ≤ down p ∧ down p ≤ 1}

/-- The tile with two whole numbers in range. -/
def mkTile (z : ℕ) (a b : ℤ) (ha : 0 ≤ a ∧ a < 2 ^ z) (hb : 0 ≤ b ∧ b < 2 ^ z) : Tile z :=
  (⟨a.toNat, by zify; rw [Int.toNat_of_nonneg ha.1]; exact ha.2⟩,
    ⟨b.toNat, by zify; rw [Int.toNat_of_nonneg hb.1]; exact hb.2⟩)

theorem mkTile_congr {z : ℕ} {a b a' b' : ℤ} {ha hb ha' hb'} (h : a = a') (h' : b = b') :
    mkTile z a b ha hb = mkTile z a' b' ha' hb' := by subst h h'; rfl

theorem parent_mkTile {z : ℕ} {a b a' b' : ℤ} {ha hb ha' hb'} (h : a / 2 = a') (h' : b / 2 = b') :
    parent (mkTile (z + 1) a b ha hb) = mkTile z a' b' ha' hb' := by
  subst h h'
  ext
  · show a.toNat / 2 = (a / 2).toNat
    omega
  · show b.toNat / 2 = (b / 2).toNat
    omega

/-! ### Rules that leave something open -/

/-- Tiles given by their edges, all four kept. -/
def edgeScheme : Scheme Place Tile where
  Mem z t p := ((t.1 : ℝ) ≤ across p * 2 ^ z ∧ across p * 2 ^ z ≤ t.1 + 1) ∧
    ((t.2 : ℝ) ≤ down p * 2 ^ z ∧ down p * 2 ^ z ≤ t.2 + 1)
  up _ := parent

/-- Tiles by rounding down. -/
def floorScheme : Scheme Place Tile where
  Mem z t p := floorIx z (across p) = t.1 ∧ floorIx z (down p) = t.2
  up _ := parent

/-- Tiles by rounding down and staying inside. -/
def cutScheme : Scheme Place Tile :=
  .ofRule (fun z p => mkTile z (cutIx z (across p)) (cutIx z (down p)) (cutIx_mem z _) (cutIx_mem z _))
    fun _ => parent

theorem cut_between {z : ℕ} {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ((cutIx z u).toNat : ℝ) ≤ u * 2 ^ z ∧ u * 2 ^ z ≤ (cutIx z u).toNat + 1 := by
  have hc := cutIx_mem z u
  have e : ((cutIx z u).toNat : ℝ) = (cutIx z u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc.1
  rw [e]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [cutIx_eq h0 h1]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have h : cutIx z 1 = 2 ^ z - 1 := by
      have h1 : (⌊(1 : ℝ) * 2 ^ z⌋ : ℤ) = 2 ^ z := floorIx_one z
      have : (0 : ℤ) < 2 ^ z := by positivity
      unfold cutIx; rw [h1]; omega
    rw [h]; push_cast; constructor <;> linarith

/-- With their edges the tiles cover the square. -/
theorem edgeScheme_covers : edgeScheme.Covers Square := fun z p hp =>
  ⟨mkTile z (cutIx z (across p)) (cutIx z (down p)) (cutIx_mem z _) (cutIx_mem z _),
    cut_between hp.1 hp.2.1, cut_between hp.2.2.1 hp.2.2.2⟩

theorem origin_across : across (0, 0) = 1 / 2 := by simp [across]
theorem origin_down : down (0, 0) = 1 / 2 := by simp [down, mercatorY]

/-- **But longitude `0`, latitude `0` is in more than one.** -/
theorem edgeScheme_not_single : ¬ edgeScheme.Single Square := by
  intro h
  have hs : ((0, 0) : Place) ∈ Square := by
    simp only [Square, Set.mem_ofPred_eq, origin_across, origin_down]; norm_num
  have := h 1 (0, 0) hs (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) (⟨1, by norm_num⟩, ⟨0, by norm_num⟩)
    (by simp only [edgeScheme, origin_across, origin_down]; norm_num)
    (by simp only [edgeScheme, origin_across, origin_down]; norm_num)
  simp at this

theorem east_across : across (π, 0) = 1 := by
  have := pi_pos
  unfold across; field_simp; norm_num

theorem west_across : across (-π, 0) = 0 := by
  have := pi_pos
  unfold across; field_simp; norm_num

theorem down_equator (l : ℝ) : down (l, 0) = 1 / 2 := by simp [down, mercatorY]

/-- **Rounding down gives longitude 180 degrees no tile**, at any zoom. -/
theorem floorScheme_misses (z : ℕ) (t : Tile z) : ¬ floorScheme.Mem z t (π, 0) := by
  rintro ⟨h, -⟩
  rw [east_across, floorIx_one] at h
  have := t.1.2
  have : ((t.1 : ℕ) : ℤ) < 2 ^ z := by exact_mod_cast this
  omega

theorem floorScheme_not_covers : ¬ floorScheme.Covers Square := by
  intro h
  obtain ⟨t, ht⟩ := h 0 (π, 0) (by
    simp only [Square, Set.mem_ofPred_eq, east_across, down_equator]; norm_num)
  exact floorScheme_misses 0 t ht

/-- **Staying inside parts the meridian of 180 degrees in two.** -/
theorem cutScheme_not_respects : ¬ cutScheme.Respects Square SameTurn := by
  intro h
  have e := (h (-π, 0) (by simp only [Square, Set.mem_ofPred_eq, west_across, down_equator]; norm_num)
    (π, 0) (by simp only [Square, Set.mem_ofPred_eq, east_across, down_equator]; norm_num)
    ⟨rfl, 1, by push_cast; ring⟩ 1 _).1 rfl
  have e1 := congrArg (fun t : Tile 1 => ((t.1 : ℕ) : ℤ)) e
  simp only [mkTile, east_across, west_across] at e1
  rw [Int.toNat_of_nonneg (cutIx_mem 1 _).1, Int.toNat_of_nonneg (cutIx_mem 1 _).1] at e1
  exact cutIx_seam le_rfl e1.symm

/-! ### A rule that settles the four, for longitudes a turn apart -/

/-- **The tile of a place**: round the world across, inside the square down. -/
def worldTile (z : ℕ) (p : Place) : Tile z :=
  mkTile z (wrapIx z (across p)) (cutIx z (down p)) (wrapIx_mem z _) (cutIx_mem z _)

/-- The tiles by that rule. -/
def worldScheme : Scheme Place Tile := .ofRule worldTile fun _ => parent

/-- **It settles all four**, for any set of places, when only whole turns count as the same place. -/
theorem worldScheme_sound (D : Set Place) : worldScheme.Sound D SameTurn :=
  Scheme.ofRule_sound D SameTurn (fun z _ _ => parent_mkTile (wrapIx_half z _) (cutIx_half z _))
    fun p _ q _ ⟨h, n, hn⟩ z => by
      obtain ⟨l, φ⟩ := q
      simp only at h hn
      subst hn h
      exact mkTile_congr (by rw [across_turn, wrapIx_add_int]) rfl

/-- **At a pole the tile depends on the longitude**, though all longitudes are one place there. -/
theorem worldTile_pole : worldTile 1 (-(π / 2), π / 2) ≠ worldTile 1 (π / 2, π / 2) := by
  have hp := Real.pi_pos
  have a1 : across (-(π / 2), π / 2) = 1 / 4 := by unfold across; field_simp; norm_num
  have a2 : across (π / 2, π / 2) = 3 / 4 := by unfold across; field_simp; norm_num
  have w1 : wrapIx 1 (1 / 4) = 0 := by
    rw [wrapIx_eq (by norm_num) (by norm_num), floorIx, Int.floor_eq_iff]; norm_num
  have w2 : wrapIx 1 (3 / 4) = 1 := by
    rw [wrapIx_eq (by norm_num) (by norm_num), floorIx, Int.floor_eq_iff]; norm_num
  intro h
  have h1 : (wrapIx 1 (across (-(π / 2), π / 2))).toNat = (wrapIx 1 (across (π / 2, π / 2))).toNat :=
    congrArg (fun t : Tile 1 => (t.1 : ℕ)) h
  rw [a1, a2, w1, w2] at h1
  exact absurd h1 (by decide)

/-- **And so it does with rows counted from the south**, when they are the same rows turned round. -/
theorem worldScheme_south_sound (D : Set Place) :
    (worldScheme.relabel flipEquiv).Sound D SameTurn := (worldScheme_sound D).relabel flipEquiv

/-- The tile above, in those numbers, is found by halving too. -/
theorem worldScheme_south_up (z : ℕ) (t : Tile (z + 1)) :
    (worldScheme.relabel flipEquiv).up z t = parent t := by
  show flipEquiv z (parent ((flipEquiv (z + 1)).symm t)) = parent t
  rw [← parent_flipEquiv, Equiv.apply_symm_apply]

/-- **Nothing changes for the points that had a tile.** -/
theorem worldTile_eq_tileOfPoint (z : ℕ) (p : Place)
    (hx : -halfExtent ≤ webMercatorRadius * p.1 ∧ webMercatorRadius * p.1 < halfExtent)
    (hy : -halfExtent < webMercatorY p.2 ∧ webMercatorY p.2 ≤ halfExtent) :
    worldTile z p = tileOfPoint z hx hy := by
  have ha := webMercatorRadius_pos
  have hp := pi_pos
  have hH := halfExtent_pos
  have ex : (webMercatorRadius * p.1 + halfExtent) / (2 * halfExtent) = across p := by
    unfold halfExtent across; field_simp
  have ey : (halfExtent - webMercatorY p.2) / (2 * halfExtent) = down p := by
    unfold halfExtent webMercatorY down; field_simp
  have x0 : 0 ≤ across p := by rw [← ex]; exact div_nonneg (by linarith [hx.1]) (by linarith)
  have x1 : across p < 1 := by rw [← ex, div_lt_one (by linarith)]; linarith [hx.2]
  have y0 : 0 ≤ down p := by rw [← ey]; exact div_nonneg (by linarith [hy.2]) (by linarith)
  have y1 : down p < 1 := by rw [← ey, div_lt_one (by linarith)]; linarith [hy.1]
  ext
  · show (wrapIx z (across p)).toNat = tileX z _
    rw [wrapIx_eq x0 x1, tileX, tileIndex, pixelX, ex, worldPixels, floorIx, Int.floor_toNat]
    congr 1; ring
  · show (cutIx z (down p)).toNat = tileY z _
    rw [cutIx_eq y0 y1, tileY, tileIndex, pixelY, ey, worldPixels, floorIx, Int.floor_toNat]
    congr 1; ring

end

end Geodesy.Tiles
