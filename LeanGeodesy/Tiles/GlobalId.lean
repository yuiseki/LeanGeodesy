import LeanGeodesy.Tiles.Hilbert
import LeanGeodesy.Tiles.Morton3D

/-!
# One number for a tile of any zoom

An archive that holds all zooms numbers the tiles through: first those of zoom `0`, then those of
zoom `1`, and so on.  With `n` faces and an order `d < 4^z` of the tiles of a face, the tile has the
number `offset n z + f 4^z + d`.  PMTiles has one face and the Hilbert order.  With the
twelve HEALPix faces and the Morton order the same count starts at `0`; the number HEALPix itself
uses, and EqualTiles after it, is `4` larger (`Tiles.Parts.uniq`, `uniq_eq_twelveFaceId`).

* `globalId_injective`: no two tiles have the same number.
* `exists_globalId`: every number is a tile, so there are no gaps.
* `offset_eq`, `offset_twelve`: the closed forms `n (4^z - 1) / 3` and `4 (4^z - 1)`.
* `globalId_div_four`: the number of the parent.
* `pmtilesId_injective`, `twelveFaceId_injective`: one face and twelve.
-/

namespace Geodesy.Tiles

/-- How many tiles the zooms before `z` have. -/
def offset (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | z + 1 => offset n z + n * 4 ^ z

theorem three_mul_offset (n z : ℕ) : 3 * offset n z + n = n * 4 ^ z := by
  induction z with
  | zero => simp [offset]
  | succ z ih => rw [offset, pow_succ]; linarith

theorem offset_eq (n z : ℕ) : offset n z = n * (4 ^ z - 1) / 3 := by
  have h := three_mul_offset n z
  rw [Nat.mul_sub, mul_one]
  omega

/-- The offset for the twelve faces of HEALPix. -/
theorem offset_twelve (z : ℕ) : offset 12 z = 4 * (4 ^ z - 1) := by
  have h := three_mul_offset 12 z
  omega

theorem offset_mono (n : ℕ) : Monotone (offset n) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- The number of the tile `d` of the face `f` at zoom `z`. -/
def globalId (n z f d : ℕ) : ℕ := offset n z + f * 4 ^ z + d

/-- The tiles of a zoom fill the stretch between two offsets. -/
theorem globalId_mem {n z f d : ℕ} (hf : f < n) (hd : d < 4 ^ z) :
    offset n z ≤ globalId n z f d ∧ globalId n z f d < offset n (z + 1) := by
  have h : (f + 1) * 4 ^ z ≤ n * 4 ^ z := Nat.mul_le_mul_right _ hf
  rw [globalId, offset]
  constructor
  · omega
  · linarith

/-- **No number is used twice**, not even at different zooms. -/
theorem globalId_injective {n z f d z' f' d' : ℕ} (hf : f < n) (hd : d < 4 ^ z) (hf' : f' < n)
    (hd' : d' < 4 ^ z') (h : globalId n z f d = globalId n z' f' d') :
    z = z' ∧ f = f' ∧ d = d' := by
  obtain ⟨a, b⟩ := globalId_mem hf hd
  obtain ⟨a', b'⟩ := globalId_mem hf' hd'
  have hz : z = z' := by
    rcases lt_trichotomy z z' with hlt | rfl | hlt
    · have := offset_mono n (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_eq_add_one] at this
      omega
    · rfl
    · have := offset_mono n (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_eq_add_one] at this
      omega
  subst hz
  have h2 : f * 4 ^ z + d = f' * 4 ^ z + d' := by
    simp only [globalId] at h
    omega
  have hp : 0 < 4 ^ z := by positivity
  have e1 := congrArg (· / 4 ^ z) h2
  have e2 := congrArg (· % 4 ^ z) h2
  simp only [Nat.mul_comm _ (4 ^ z), Nat.mul_add_div hp, Nat.div_eq_of_lt hd,
    Nat.div_eq_of_lt hd', Nat.mul_add_mod, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at e1 e2
  exact ⟨rfl, by omega, e2⟩

/-- **Every number is a tile.** -/
theorem exists_globalId {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ∃ z f d, f < n ∧ d < 4 ^ z ∧ globalId n z f d = i := by
  have hex : ∃ z, i < offset n (z + 1) := by
    refine ⟨i, ?_⟩
    have h := three_mul_offset n (i + 1)
    have h5 : 4 * (i + 1) ≤ 4 ^ (i + 1) := by
      have : i + 1 ≤ 4 ^ i := Nat.lt_pow_self (n := i) (by norm_num : 1 < 4)
      rw [pow_succ]; omega
    have h6 : n * (4 * (i + 1)) ≤ n * 4 ^ (i + 1) := Nat.mul_le_mul_left _ h5
    have h7 : i + 1 ≤ n * (i + 1) := Nat.le_mul_of_pos_left _ hn
    have h8 : n ≤ n * (i + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h9 : n * (4 * (i + 1)) = 4 * (n * (i + 1)) := by ring
    omega
  classical
  set z := Nat.find hex
  have h1 : i < offset n (z + 1) := Nat.find_spec hex
  have h0 : offset n z ≤ i := by
    rcases hz : z with _ | w
    · simp [offset]
    · exact not_lt.1 (Nat.find_min hex (m := w) (by omega))
  have hp : 0 < 4 ^ z := by positivity
  rw [offset] at h1
  refine ⟨z, (i - offset n z) / 4 ^ z, (i - offset n z) % 4 ^ z, ?_, Nat.mod_lt _ hp, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hp]; omega
  · have := Nat.div_add_mod' (i - offset n z) (4 ^ z)
    rw [globalId]; omega

/-- **The parent** has the same face, and in the Hilbert and the Morton order a quarter of the
number within the face. -/
theorem globalId_div_four (n z f d : ℕ) :
    offset n z + (globalId n (z + 1) f d - offset n (z + 1)) / 4 = globalId n z f (d / 4) := by
  rw [globalId, globalId, pow_succ]
  have : f * (4 ^ z * 4) = 4 * (f * 4 ^ z) := by ring
  omega

/-- The number of a tile in a PMTiles archive. -/
def pmtilesId (z x y : ℕ) : ℕ := globalId 1 z 0 (hilbertE z (x, y))

theorem pmtilesId_injective {z x y z' x' y' : ℕ} (hx : x < 2 ^ z) (hy : y < 2 ^ z)
    (hx' : x' < 2 ^ z') (hy' : y' < 2 ^ z') (h : pmtilesId z x y = pmtilesId z' x' y') :
    z = z' ∧ x = x' ∧ y = y' := by
  obtain ⟨rfl, -, h2⟩ := globalId_injective one_pos (hilbertE_lt z (x, y) ⟨hx, hy⟩) one_pos
    (hilbertE_lt z' (x', y') ⟨hx', hy'⟩) h
  have h3 := congrArg (hilbertD z) h2
  rw [hilbertD_hilbertE z (x, y) ⟨hx, hy⟩, hilbertD_hilbertE z (x', y') ⟨hx', hy'⟩] at h3
  exact ⟨rfl, congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- The tiles of all twelve faces counted from `0`, without gaps.  This is not the number in the text of
EqualTiles, which is HEALPix's `4 · 4^k + n` (`uniq`), `4` larger; and its archives hold one face each. -/
def twelveFaceId (f z x y : ℕ) : ℕ := 4 * (4 ^ z - 1) + f * 4 ^ z + morton z x y

theorem twelveFaceId_injective {f z x y f' z' x' y' : ℕ} (hf : f < 12) (hx : x < 2 ^ z)
    (hy : y < 2 ^ z) (hf' : f' < 12) (hx' : x' < 2 ^ z') (hy' : y' < 2 ^ z')
    (h : twelveFaceId f z x y = twelveFaceId f' z' x' y') :
    f = f' ∧ z = z' ∧ x = x' ∧ y = y' := by
  rw [twelveFaceId, twelveFaceId, ← offset_twelve, ← offset_twelve] at h
  obtain ⟨rfl, h1, h2⟩ := globalId_injective hf (morton_lt z x y hx hy) hf'
    (morton_lt z' x' y' hx' hy') h
  have h3 := congrArg (mortonDecode z) h2
  rw [mortonDecode_morton z x y hx hy, mortonDecode_morton z x' y' hx' hy'] at h3
  exact ⟨h1, rfl, congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- Up to zoom `28` the numbers of all twelve faces fit in 64 bits, with room to spare. -/
theorem twelveFaceId_lt {f z x y : ℕ} (hz : z ≤ 28) (hf : f < 12) (hx : x < 2 ^ z)
    (hy : y < 2 ^ z) : twelveFaceId f z x y < 2 ^ 60 := by
  rw [twelveFaceId, ← offset_twelve]
  refine (globalId_mem hf (morton_lt z x y hx hy)).2.trans_le ?_
  refine (offset_mono 12 (Nat.succ_le_succ hz)).trans ?_
  rw [offset_twelve]
  norm_num

end Geodesy.Tiles
