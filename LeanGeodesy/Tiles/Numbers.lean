import LeanGeodesy.Tiles.Directory
import LeanGeodesy.Tiles.Parts
import LeanGeodesy.Tiles.Scheme
import Mathlib.Algebra.Order.Round

/-!
# Numbers for tiles, and positions in whole numbers

* `pmtiles_numbersApart`, `twelveFace_numbersApart`, `uniq_numbersApart`: no two tiles of any zooms share a number.
* `pmtiles_numbersFit`, `twelveFace_numbersFit`, `uniq_numbersFit`: how large the
  numbers get.
* `uniq_eq_twelveFaceId`: the HEALPix number is the count from `0`, plus `4`.
* `pmtilesId_surjective`: every whole number is the number of a tile, so no number is wasted.
* `round_position`, `floor_position`: **a position kept as a whole number of `10^-7` degrees** is off
  by at most half a unit when rounded and by less than one when cut, so two writers may differ by one
  unit when the specification does not say which.
* `position_int32`: it fits in 32 bits with a sign.
-/

namespace Geodesy.Tiles

theorem pmtiles_numbersApart :
    NumbersApart (T := Tile) fun z t => pmtilesId z t.1 t.2 := by
  intro z z' t t' h
  obtain ⟨rfl, h1, h2⟩ := pmtilesId_injective t.1.2 t.2.2 t'.1.2 t'.2.2 h
  rw [show t = t' from Prod.ext (Fin.ext h1) (Fin.ext h2)]

theorem twelveFace_numbersApart :
    NumbersApart (T := fun z => Fin 12 × Tile z) fun z t => twelveFaceId t.1 z t.2.1 t.2.2 := by
  intro z z' t t' h
  obtain ⟨h0, rfl, h1, h2⟩ := twelveFaceId_injective t.1.2 t.2.1.2 t.2.2.2 t'.1.2 t'.2.1.2 t'.2.2.2 h
  rw [show t = t' from Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))]

/-- **Down to zoom `31` the numbers of PMTiles fit in 64 bits, down to `26` in a double.** -/
theorem pmtiles_numbersFit :
    NumbersFit (T := Tile) (fun z t => pmtilesId z t.1 t.2) 31 (2 ^ 64) ∧
      NumbersFit (T := Tile) (fun z t => pmtilesId z t.1 t.2) 26 (2 ^ 53) :=
  ⟨fun _ hz t => (pmtilesId_lt hz t.1.2 t.2.2).trans_le ((count_le_64_iff 31).2 le_rfl),
    fun _ hz t => (pmtilesId_lt hz t.1.2 t.2.2).trans_le ((count_le_53_iff 26).2 le_rfl)⟩

theorem twelveFace_numbersFit :
    NumbersFit (T := fun z => Fin 12 × Tile z) (fun z t => twelveFaceId t.1 z t.2.1 t.2.2) 28 (2 ^ 60) :=
  fun _ hz t => twelveFaceId_lt hz t.1.2 t.2.1.2 t.2.2.2

/-- **The number HEALPix and EqualTiles use** is `4` more than the count from `0`. -/
theorem uniq_eq_twelveFaceId (f z x y : ℕ) :
    uniq z (f * 4 ^ z + morton z x y) = twelveFaceId f z x y + 4 := by
  have : 0 < 4 ^ z := by positivity
  rw [uniq, twelveFaceId]
  omega

/-- **No two tiles of any orders share it.** -/
theorem uniq_numbersApart :
    NumbersApart (T := fun z => Fin 12 × Tile z) fun z t =>
      uniq z (t.1 * 4 ^ z + morton z t.2.1 t.2.2) := by
  intro z z' t t' h
  simp only [uniq_eq_twelveFaceId, Nat.add_right_cancel_iff] at h
  exact twelveFace_numbersApart _ _ _ _ h

/-- **Down to order `24` it fits in a double**, as the text of EqualTiles says. -/
theorem uniq_numbersFit :
    NumbersFit (T := fun z => Fin 12 × Tile z)
      (fun z t => uniq z (t.1 * 4 ^ z + morton z t.2.1 t.2.2)) 24 (2 ^ 53) := by
  intro z hz t
  refine uniq_lt hz ?_
  have h1 := morton_lt z t.2.1 t.2.2 t.2.1.2 t.2.2.2
  have h2 : (t.1 : ℕ) * 4 ^ z ≤ 11 * 4 ^ z := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Every whole number is the number of a tile.** -/
theorem pmtilesId_surjective (i : ℕ) : ∃ z, ∃ t : Tile z, pmtilesId z t.1 t.2 = i := by
  obtain ⟨z, f, d, hf, hd, h⟩ := exists_globalId one_pos i
  obtain rfl : f = 0 := by omega
  obtain ⟨h1, h2⟩ := hilbertD_lt z d hd
  exact ⟨z, (⟨_, h1⟩, ⟨_, h2⟩), by
    show globalId 1 z 0 (hilbertE z (hilbertD z d)) = i
    rw [hilbertE_hilbertD z d hd, h]⟩

/-! ### Positions -/

/-- Rounded, a position is off by at most half a unit. -/
theorem round_position (x : ℝ) : |x - round (x * 10 ^ 7) / 10 ^ 7| ≤ 1 / 2 / 10 ^ 7 := by
  have h := abs_sub_round (x * 10 ^ 7)
  have e : x - round (x * 10 ^ 7) / 10 ^ 7 = (x * 10 ^ 7 - round (x * 10 ^ 7)) / 10 ^ 7 := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 7)]
  gcongr

/-- Cut down, it is off by less than one unit. -/
theorem floor_position (x : ℝ) : 0 ≤ x - ⌊x * 10 ^ 7⌋ / 10 ^ 7 ∧ x - ⌊x * 10 ^ 7⌋ / 10 ^ 7 < 1 / 10 ^ 7 := by
  have h1 := Int.floor_le (x * 10 ^ 7)
  have h2 := Int.lt_floor_add_one (x * 10 ^ 7)
  have e : x - ⌊x * 10 ^ 7⌋ / 10 ^ 7 = (x * 10 ^ 7 - ⌊x * 10 ^ 7⌋) / 10 ^ 7 := by field_simp
  rw [e]
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · gcongr; linarith

/-- **Longitudes to 180 degrees fit in 32 bits with a sign.** -/
theorem position_int32 {x : ℝ} (h : |x| ≤ 180) :
    -2 ^ 31 ≤ round (x * 10 ^ 7) ∧ round (x * 10 ^ 7) < 2 ^ 31 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a := round_le_add_half (x * 10 ^ 7)
  have b := sub_half_lt_round (x * 10 ^ 7)
  generalize round (x * 10 ^ 7) = r at a b ⊢
  constructor
  · have : ((-2 ^ 31 : ℤ) : ℝ) < r := by push_cast; linarith
    exact_mod_cast this.le
  · have : (r : ℝ) < ((2 ^ 31 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

end Geodesy.Tiles
