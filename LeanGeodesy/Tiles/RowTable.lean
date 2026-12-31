import LeanGeodesy.Tiles.Quadtree
import Mathlib.Data.List.Pairwise
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Tiles in a table, with rows counted from the south

An MBTiles file is a table of rows `(zoom, column, row, data)`; rows of tiles are counted from the
south, while web addresses count them from the north.

* `flipRow_flipRow`, `flipRow_div_two`, `flipEquiv`: turning the count round is its own inverse and
  goes with the tile above, so it is only another name for the same tile.
* `reads_unique_iff`: **every read has one answer exactly when no two rows with different data have
  the same three numbers.**  The table alone does not see to that: `two_answers`.
* `reads_of_keyed`: with a unique index on the three numbers it holds.
-/

namespace Geodesy.Tiles

/-- The row counted from the other end. -/
def flipRow (z y : ℕ) : ℕ := 2 ^ z - 1 - y

/-- The example of the MBTiles specification. -/
theorem flipRow_example : flipRow 11 791 = 1256 := by decide

theorem flipRow_lt (z y : ℕ) : flipRow z y < 2 ^ z := by
  have : 0 < 2 ^ z := Nat.pow_pos (by decide)
  unfold flipRow; omega

theorem flipRow_flipRow {z y : ℕ} (h : y < 2 ^ z) : flipRow z (flipRow z y) = y := by
  unfold flipRow; omega

/-- **Turning round goes with the tile above.** -/
theorem flipRow_div_two {z y : ℕ} (h : y < 2 ^ (z + 1)) : flipRow (z + 1) y / 2 = flipRow z (y / 2) := by
  have e : 2 ^ (z + 1) = 2 * 2 ^ z := by ring
  unfold flipRow; omega

/-- The same tile, with its row counted from the other end. -/
def flipEquiv (z : ℕ) : Tile z ≃ Tile z where
  toFun t := (t.1, ⟨flipRow z t.2, flipRow_lt z _⟩)
  invFun t := (t.1, ⟨flipRow z t.2, flipRow_lt z _⟩)
  left_inv t := by ext <;> simp [flipRow_flipRow t.2.2]
  right_inv t := by ext <;> simp [flipRow_flipRow t.2.2]

/-- **The tile above, in the numbers of the south, is the tile above.** -/
theorem parent_flipEquiv (z : ℕ) (t : Tile (z + 1)) :
    parent (flipEquiv (z + 1) t) = flipEquiv z (parent t) := by
  ext
  · rfl
  · exact flipRow_div_two t.2.2

/-! ### The table -/

/-- A row of the table: zoom, column, row, and the data. -/
structure TileRow (B : Type*) where
  zoom : ℕ
  col : ℕ
  row : ℕ
  data : B

variable {B : Type*}

/-- The three numbers a tile is looked up by. -/
def TileRow.key (r : TileRow B) : ℕ × ℕ × ℕ := (r.zoom, r.col, r.row)

/-- The table answers `b` when asked for `k`. -/
def Reads (T : List (TileRow B)) (k : ℕ × ℕ × ℕ) (b : B) : Prop := ∃ r ∈ T, r.key = k ∧ r.data = b

/-- **When every read has one answer.** -/
theorem reads_unique_iff (T : List (TileRow B)) :
    (∀ k b b', Reads T k b → Reads T k b' → b = b') ↔
      ∀ r ∈ T, ∀ r' ∈ T, r.key = r'.key → r.data = r'.data := by
  constructor
  · intro h r hr r' hr' e
    exact h r.key _ _ ⟨r, hr, rfl, rfl⟩ ⟨r', hr', e.symm, rfl⟩
  · rintro h k _ _ ⟨r, hr, rfl, rfl⟩ ⟨r', hr', e, rfl⟩
    exact h r hr r' hr' e.symm

/-- **A unique index is enough.** -/
theorem reads_of_keyed {T : List (TileRow B)} (h : (T.map TileRow.key).Nodup) (k : ℕ × ℕ × ℕ)
    (b b' : B) (h1 : Reads T k b) (h2 : Reads T k b') : b = b' :=
  (reads_unique_iff T).2 (fun _ hr _ hr' e => congrArg _ (List.inj_on_of_nodup_map h hr hr' e)) k b b' h1 h2

/-- **Without it a table may answer twice.** -/
theorem two_answers {b b' : B} (h : b ≠ b') :
    ∃ (T : List (TileRow B)) (k : ℕ × ℕ × ℕ), Reads T k b ∧ Reads T k b' ∧ b ≠ b' :=
  ⟨[⟨0, 0, 0, b⟩, ⟨0, 0, 0, b'⟩], (0, 0, 0), ⟨_, List.mem_cons_self, rfl, rfl⟩,
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩, h⟩

end Geodesy.Tiles
