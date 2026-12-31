import LeanGeodesy.HEALPix.EqualArea
import LeanGeodesy.Tiles.Morton

/-!
# HEALPix pixels: equal area, partition, hierarchy, rings

In the diagonal coordinates `a = 2(x + y)/π`, `b = 2(x - y)/π` of the HEALPix
plane, the twelve base pixels are unit squares centred at integer points
`(m, n)` with `|m - n| ≤ 1` (`mem_stair_iff`: the staircase image of the
sphere is exactly the union of these squares). Cutting each square into
`N × N` squares of side `1/N` gives the cells `cell N I J`, indexed by
`I = ⌊N (a + 1/2)⌋`, `J = ⌊N (b + 1/2)⌋`; a cell lies in the image exactly when
`|I / N - J / N| ≤ 1` (`Valid`).

* `volume_cell`: every cell has area `π² / (8 N²)` in the plane.
* `volume_pixel`: the part of the sphere drawn in a valid cell has area
  `4π / (12 N²)`, the same for every pixel: **HEALPix is equal-area**.
* `SPix N x`, for `x = (face, i, j) : Fin 12 × Fin N × Fin N`, with `i` counted to the
  north-east and `j` to the north-west as in HEALPix: the pixel on one
  turn of the sphere (longitudes `[0, 2π)`), the points some `2π`-translate of
  which lies in the canonical cell of `x`.
  - `volume_spix`: each has area `4π / (12 N²)`;
  - `pairwise_disjoint_spix`, `iUnion_spix`: they partition the sphere without
    its poles; `card_pixelId`: there are `12 N²` of them;
  - `sum_volume_spix`: their areas add up to `4π`.
* Hierarchy: each pixel at resolution `2N` lies in the pixel of resolution `N`
  with the same face and halved indices (`spix_subset_parent`). For
  `N = 2^k` the NESTED index `face · 4^k + morton(i, j)` (`nest`, with the
  Morton code of `Tiles.Morton`) is a bijection onto `Fin (12 · 4^k)`
  (`nestEquiv`), and dividing by 4 gives the parent pixel
  (`nest_succ_div_four`, `spix_subset_nest_parent`).
* Rings: the centre of cell `(I, J)` lies in its pixel
  (`inv_cellCenter_mem_pixel`) at `z = zOfY (π (I - J) / (4N))`, which depends
  only on `I - J` (`inv_cellCenter_z`), and different values of `I - J` give
  different latitudes (`ring_z_injective`). The values of `I - J` over the
  valid cells are exactly the `4N - 1` integers strictly between `-2N` and `2N`
  (`exists_valid_iff`, `card_rings`): the pixel centres lie on `4N - 1`
  circles of latitude.
-/

namespace Geodesy.HEALPix

open Real MeasureTheory Set Function

noncomputable section

/-! ### Diagonal coordinates -/

/-- The first diagonal coordinate `2(x + y)/π`. -/
def aC (q : R2) : ℝ := 2 / π * (q 0 + q 1)

/-- The second diagonal coordinate `2(x - y)/π`. -/
def bC (q : R2) : ℝ := 2 / π * (q 0 - q 1)

/-- The plane point with diagonal coordinates `(A, B)`. -/
def diag (A B : ℝ) : R2 := ![π / 4 * (A + B), π / 4 * (A - B)]

theorem aC_diag (A B : ℝ) : aC (diag A B) = A := by
  simp only [aC, diag, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem bC_diag (A B : ℝ) : bC (diag A B) = B := by
  simp only [bC, diag, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem diag_aC_bC (q : R2) : diag (aC q) (bC q) = q := by
  funext i
  fin_cases i
  · show π / 4 * (aC q + bC q) = q 0
    simp only [aC, bC]; field_simp; ring
  · show π / 4 * (aC q - bC q) = q 1
    simp only [aC, bC]; field_simp; ring

/-- The staircase in diagonal coordinates, with the floors of the centred
coordinates. -/
theorem stair_pure (A B : ℝ) :
    (|A - B| ≤ 1 ∨ (|A - B| < 2 ∧ -(2 - |A - B|) ≤ A + B - (2 * ⌊(A + B) / 2⌋ + 1) ∧
      A + B - (2 * ⌊(A + B) / 2⌋ + 1) < 2 - |A - B|)) ↔
      |⌊A + 1 / 2⌋ - ⌊B + 1 / 2⌋| ≤ 1 := by
  set m := ⌊A + 1 / 2⌋ with hm
  set n := ⌊B + 1 / 2⌋ with hn
  set k := ⌊(A + B) / 2⌋ with hk
  have m1 : (m : ℝ) ≤ A + 1 / 2 := Int.floor_le _
  have m2 : A + 1 / 2 < m + 1 := Int.lt_floor_add_one _
  have n1 : (n : ℝ) ≤ B + 1 / 2 := Int.floor_le _
  have n2 : B + 1 / 2 < n + 1 := Int.lt_floor_add_one _
  have k1 : (k : ℝ) ≤ (A + B) / 2 := Int.floor_le _
  have k2 : (A + B) / 2 < k + 1 := Int.lt_floor_add_one _
  constructor
  · rintro (h | ⟨h2, h3, h4⟩)
    · rw [abs_le] at h
      have e1 : (m : ℝ) - n < 2 := by linarith
      have e2 : (m : ℝ) - n > -2 := by linarith
      have f1 : m - n < 2 := by exact_mod_cast e1
      have f2 : m - n > -2 := by exact_mod_cast e2
      exact abs_le.2 ⟨by omega, by omega⟩
    · rcases abs_cases (A - B) with ⟨hab, hpos⟩ | ⟨hab, hneg⟩
      · rw [hab] at h3 h4
        have e1 : (m : ℝ) < k + 2 := by linarith
        have e2 : (n : ℝ) > k - 1 := by linarith
        have e3 : (m : ℝ) - n > -1 := by linarith
        have f1 : m < k + 2 := by exact_mod_cast e1
        have f2 : n > k - 1 := by exact_mod_cast e2
        have f3 : m - n > -1 := by exact_mod_cast e3
        exact abs_le.2 ⟨by omega, by omega⟩
      · rw [hab] at h3 h4
        have e1 : (n : ℝ) < k + 2 := by linarith
        have e2 : (m : ℝ) > k - 1 := by linarith
        have e3 : (n : ℝ) - m > -1 := by linarith
        have f1 : n < k + 2 := by exact_mod_cast e1
        have f2 : m > k - 1 := by exact_mod_cast e2
        have f3 : n - m > -1 := by exact_mod_cast e3
        exact abs_le.2 ⟨by omega, by omega⟩
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    by_cases hD : |A - B| ≤ 1
    · exact Or.inl hD
    · right
      rcases abs_cases (A - B) with ⟨hab, hpos⟩ | ⟨hab, hneg⟩
      · rw [hab] at hD ⊢
        have e1 : (m : ℝ) - n > 0 := by linarith
        have f1 : m - n > 0 := by exact_mod_cast e1
        have hmn : (m : ℝ) = n + 1 := by exact_mod_cast (by omega : m = n + 1)
        have hkn : k = n := by
          rw [hk, Int.floor_eq_iff]; constructor <;> linarith
        rw [hkn]
        refine ⟨by linarith, by linarith, by linarith⟩
      · rw [hab] at hD ⊢
        have e1 : (n : ℝ) - m > 0 := by linarith
        have f1 : n - m > 0 := by exact_mod_cast e1
        have hmn : (n : ℝ) = m + 1 := by exact_mod_cast (by omega : n = m + 1)
        have hkm : k = m := by
          rw [hk, Int.floor_eq_iff]; constructor <;> linarith
        rw [hkm]
        refine ⟨by linarith, by linarith, by linarith⟩

/-- **The image of the sphere is the union of the twelve base squares**: a
plane point is in the staircase exactly when the unit squares containing its
diagonal coordinates are centred at integers `m, n` with `|m - n| ≤ 1`. -/
theorem mem_stair_iff (q : R2) : q ∈ Stair ↔ |⌊aC q + 1 / 2⌋ - ⌊bC q + 1 / 2⌋| ≤ 1 := by
  rw [← stair_pure]
  set A := aC q
  set B := bC q
  have hq : q = diag A B := (diag_aC_bC q).symm
  have hq0 : q 0 = π / 4 * (A + B) := by rw [hq]; rfl
  have hq1 : q 1 = π / 4 * (A - B) := by rw [hq]; rfl
  have hf : facet (q 0) = ⌊(A + B) / 2⌋ := by
    rw [facet, hq0]; congr 1; field_simp; ring
  have hy : |q 1| = π / 4 * |A - B| := by
    rw [hq1, abs_mul, abs_of_pos (by positivity)]
  have hx : q 0 - center (facet (q 0)) = π / 4 * (A + B - (2 * ⌊(A + B) / 2⌋ + 1)) := by
    rw [hf, hq0, center]; ring
  show (|q 1| ≤ π / 4 ∨ (|q 1| < π / 2 ∧ -(π / 2 - |q 1|) ≤ q 0 - center (facet (q 0)) ∧
    q 0 - center (facet (q 0)) < π / 2 - |q 1|)) ↔ _
  rw [hy, hx]
  have hp := pi_pos
  constructor
  · rintro (h | ⟨h2, h3, h4⟩)
    · left; nlinarith
    · right; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro (h | ⟨h2, h3, h4⟩)
    · left; nlinarith
    · right; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Cells -/

/-- `⌊t⌋ = ⌊N t⌋ / N` (floor division). -/
theorem floor_eq_floor_mul_div {N : ℕ} (hN : 0 < N) (t : ℝ) :
    ⌊t⌋ = ⌊(N : ℝ) * t⌋ / (N : ℤ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  set I := ⌊(N : ℝ) * t⌋
  rw [Int.floor_eq_iff]
  have h1 := Int.ediv_mul_le I hNz.ne'
  have h2 : I + 1 ≤ (I / N + 1) * N := Int.lt_ediv_add_one_mul_self I hNz
  have i1 : (I : ℝ) ≤ N * t := Int.floor_le _
  have i2 : (N : ℝ) * t < I + 1 := Int.lt_floor_add_one _
  have c1 : ((I / N : ℤ) : ℝ) * N ≤ I := by exact_mod_cast h1
  have c2 : (I : ℝ) + 1 ≤ (((I / N : ℤ) : ℝ) + 1) * N := by exact_mod_cast h2
  constructor
  · exact le_of_mul_le_mul_right (by linarith) hN'
  · exact lt_of_mul_lt_mul_right (by linarith) hN'.le

/-- The cell indices of a plane point at resolution `N`. -/
def idx (N : ℕ) (q : R2) : ℤ × ℤ := (⌊(N : ℝ) * (aC q + 1 / 2)⌋, ⌊(N : ℝ) * (bC q + 1 / 2)⌋)

/-- The cell `(I, J)` at resolution `N`: a square of side `1/N` in diagonal
coordinates. -/
def cell (N : ℕ) (I J : ℤ) : Set R2 := {q | idx N q = (I, J)}

/-- The cell `(I, J)` lies in one of the twelve base squares. -/
def Valid (N : ℕ) (I J : ℤ) : Prop := |I / (N : ℤ) - J / (N : ℤ)| ≤ 1

/-- A plane point is in the image exactly when its cell is valid. -/
theorem valid_idx_iff {N : ℕ} (hN : 0 < N) (q : R2) :
    Valid N (idx N q).1 (idx N q).2 ↔ q ∈ Stair := by
  rw [mem_stair_iff, Valid, idx, ← floor_eq_floor_mul_div hN, ← floor_eq_floor_mul_div hN]

theorem cell_subset_stair {N : ℕ} (hN : 0 < N) {I J : ℤ} (hv : Valid N I J) :
    cell N I J ⊆ Stair := by
  intro q hq
  have hq' : idx N q = (I, J) := hq
  rw [← valid_idx_iff hN, hq']
  exact hv

theorem measurableSet_cell (N : ℕ) (I J : ℤ) : MeasurableSet (cell N I J) := by
  have ha : Measurable fun q : R2 => ⌊(N : ℝ) * (aC q + 1 / 2)⌋ :=
    (Continuous.measurable (by unfold aC; fun_prop)).floor
  have hb : Measurable fun q : R2 => ⌊(N : ℝ) * (bC q + 1 / 2)⌋ :=
    (Continuous.measurable (by unfold bC; fun_prop)).floor
  have : cell N I J = (fun q : R2 => ⌊(N : ℝ) * (aC q + 1 / 2)⌋) ⁻¹' {I} ∩
      (fun q : R2 => ⌊(N : ℝ) * (bC q + 1 / 2)⌋) ⁻¹' {J} := by
    ext q
    simp [cell, idx, Prod.ext_iff]
  rw [this]
  exact (ha (measurableSet_singleton I)).inter (hb (measurableSet_singleton J))

/-- The linear map from diagonal coordinates to the plane. -/
def diagMap : R2 →L[ℝ] R2 := mat2 (π / 4) (π / 4) (π / 4) (-(π / 4))

theorem diagMap_apply (v : R2) : diagMap v = diag (v 0) (v 1) := by
  funext i
  fin_cases i <;>
    simp [diagMap, diag, mat2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- The cell `(I, J)` in diagonal coordinates. -/
def box (N : ℕ) (I J : ℤ) : Set R2 :=
  Set.univ.pi fun i => Ico (![(I : ℝ) / N - 1 / 2, (J : ℝ) / N - 1 / 2] i)
    (![((I : ℝ) + 1) / N - 1 / 2, ((J : ℝ) + 1) / N - 1 / 2] i)

theorem floor_centred_eq_iff {N : ℕ} (hN : 0 < N) (t : ℝ) (I : ℤ) :
    ⌊(N : ℝ) * (t + 1 / 2)⌋ = I ↔ (I : ℝ) / N - 1 / 2 ≤ t ∧ t < ((I : ℝ) + 1) / N - 1 / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Int.floor_eq_iff, sub_le_iff_le_add, div_le_iff₀ hN', lt_sub_iff_add_lt, lt_div_iff₀ hN']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem cell_eq_image {N : ℕ} (hN : 0 < N) (I J : ℤ) : cell N I J = diagMap '' box N I J := by
  ext q
  constructor
  · intro hq
    have hq' : idx N q = (I, J) := hq
    simp only [idx, Prod.mk.injEq] at hq'
    refine ⟨![aC q, bC q], ?_, ?_⟩
    · simp only [box, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mem_Ico]
      exact ⟨(floor_centred_eq_iff hN _ _).1 hq'.1, (floor_centred_eq_iff hN _ _).1 hq'.2⟩
    · rw [diagMap_apply]
      exact diag_aC_bC q
  · rintro ⟨v, hv, rfl⟩
    simp only [box, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Ico] at hv
    show idx N (diagMap v) = (I, J)
    rw [diagMap_apply, idx, aC_diag, bC_diag, (floor_centred_eq_iff hN _ _).2 hv.1,
      (floor_centred_eq_iff hN _ _).2 hv.2]

/-- **Every cell has area `π² / (8 N²)`** in the plane. -/
theorem volume_cell {N : ℕ} (hN : 0 < N) (I J : ℤ) :
    volume (cell N I J) = ENNReal.ofReal (π ^ 2 / (8 * N ^ 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cell_eq_image hN, ← ContinuousLinearMap.coe_coe,
    Measure.addHaar_image_linearMap volume (diagMap : R2 →ₗ[ℝ] R2)]
  have hdet : LinearMap.det (diagMap : R2 →ₗ[ℝ] R2) = -(π ^ 2 / 8) := by
    show diagMap.det = _
    rw [diagMap, det_mat2]; ring
  have hd : ∀ a : ℝ, (a + 1) / N - 1 / 2 - (a / N - 1 / 2) = 1 / N := by
    intro a; field_simp; ring
  rw [hdet, box, Real.volume_pi_Ico, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_neg, abs_of_pos (by positivity)]
  field_simp

/-! ### Pixels -/

theorem measurableSet_cyl : MeasurableSet Cyl :=
  measurableSet_lt measurable_abs_z measurable_const

/-- The pixel `(I, J)` on the cylinder: the points drawn in the cell. -/
def pixel (N : ℕ) (I J : ℤ) : Set R2 := Cyl ∩ proj ⁻¹' cell N I J

theorem measurableSet_pixel (N : ℕ) (I J : ℤ) : MeasurableSet (pixel N I J) :=
  measurableSet_cyl.inter (measurable_proj (measurableSet_cell N I J))

/-- **HEALPix is equal-area**: every pixel has area `4π / (12 N²)`. -/
theorem volume_pixel {N : ℕ} (hN : 0 < N) {I J : ℤ} (hv : Valid N I J) :
    volume (pixel N I J) = ENNReal.ofReal (4 * π / (12 * N ^ 2)) := by
  rw [pixel, volume_cyl_preimage (measurableSet_cell N I J),
    inter_eq_left.2 (cell_subset_stair hN hv), volume_cell hN,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-! ### Periodicity -/

/-- The translation by `2π n` in longitude. -/
def shift (n : ℤ) : R2 := ![2 * π * n, 0]

theorem facet_add_period (t : ℝ) (n : ℤ) : facet (t + 2 * π * n) = facet t + 4 * n := by
  unfold facet
  rw [show (t + 2 * π * n) / (π / 2) = t / (π / 2) + ((4 * n : ℤ) : ℝ) by
    push_cast; field_simp; ring]
  exact Int.floor_add_intCast _ _

theorem projX_add_period (lam z : ℝ) (n : ℤ) :
    projX (lam + 2 * π * n) z = projX lam z + 2 * π * n := by
  unfold projX
  split_ifs
  · rfl
  · rw [facet_add_period]
    simp only [center]
    push_cast
    ring

theorem proj_add_shift (p : R2) (n : ℤ) : proj (p + shift n) = proj p + shift n := by
  funext i
  fin_cases i
  · show projX (p 0 + 2 * π * n) (p 1 + 0) = projX (p 0) (p 1) + 2 * π * n
    rw [add_zero, projX_add_period]
  · show projY (p 1 + 0) = projY (p 1) + 0
    rw [add_zero, add_zero]

theorem add_shift_mem_cyl (p : R2) (n : ℤ) : p + shift n ∈ Cyl ↔ p ∈ Cyl := by
  show |p 1 + 0| < 1 ↔ |p 1| < 1
  rw [add_zero]

theorem idx_add_shift (N : ℕ) (q : R2) (n : ℤ) :
    idx N (q + shift n) = ((idx N q).1 + 4 * N * n, (idx N q).2 + 4 * N * n) := by
  have ha : (N : ℝ) * (aC (q + shift n) + 1 / 2) = N * (aC q + 1 / 2) + ((4 * N * n : ℤ) : ℝ) := by
    simp only [aC, shift, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; field_simp; ring
  have hb : (N : ℝ) * (bC (q + shift n) + 1 / 2) = N * (bC q + 1 / 2) + ((4 * N * n : ℤ) : ℝ) := by
    simp only [bC, shift, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; field_simp; ring
  simp only [idx, ha, hb, Int.floor_add_intCast]

theorem add_shift_mem_pixel {N : ℕ} {p : R2} {n I J : ℤ} :
    p + shift n ∈ pixel N I J ↔ p ∈ Cyl ∧ idx N (proj p) = (I - 4 * N * n, J - 4 * N * n) := by
  show (p + shift n ∈ Cyl ∧ idx N (proj (p + shift n)) = (I, J)) ↔ _
  rw [add_shift_mem_cyl, proj_add_shift, idx_add_shift, Prod.mk.injEq, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by simp only; linarith, by simp only; linarith⟩
  · rintro ⟨h1, h2, h3⟩
    simp only at h2 h3
    exact ⟨h1, by linarith, by linarith⟩

/-- The band of longitudes `[0, 2π)`. -/
def Band : Set R2 := {p | 0 ≤ p 0 ∧ p 0 < 2 * π}

theorem measurableSet_band : MeasurableSet Band :=
  (measurableSet_le measurable_const (measurable_coord 0)).inter
    (measurableSet_lt (measurable_coord 0) measurable_const)

/-- **One turn of a periodic set**: if the `2π n` translates of `A` are
disjoint, the part of their union in the band `[0, 2π)` has the area of `A`. -/
theorem volume_band_inter_iUnion {A : Set R2} (hA : MeasurableSet A)
    (hd : Pairwise (Disjoint on fun n : ℤ => (fun p => p + shift n) ⁻¹' A)) :
    volume (Band ∩ ⋃ n : ℤ, (fun p => p + shift n) ⁻¹' A) = volume A := by
  have hBm : ∀ n : ℤ, MeasurableSet ((fun p => p + shift n) ⁻¹' A) := fun n =>
    measurable_add_const (shift n) hA
  set C : ℤ → Set R2 := fun n => (fun p => p + -shift n) ⁻¹' Band with hC
  have hCm : ∀ n, MeasurableSet (C n) := fun n => measurable_add_const _ measurableSet_band
  have hstep : ∀ n : ℤ, volume (Band ∩ (fun p => p + shift n) ⁻¹' A) = volume (C n ∩ A) := by
    intro n
    rw [← measure_preimage_add_right volume (shift n) (C n ∩ A)]
    congr 1
    ext p
    simp only [hC, mem_inter_iff, mem_preimage, add_neg_cancel_right]
  have hCd : Pairwise (Disjoint on C) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    intro p hn hm
    simp only [hC, Band, mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, shift,
      Matrix.cons_val_zero] at hn hm
    have hp := pi_pos
    have e1 : (n : ℝ) - m < 1 := by nlinarith
    have e2 : (n : ℝ) - m > -1 := by nlinarith
    have f1 : n - m < 1 := by exact_mod_cast e1
    have f2 : n - m > -1 := by exact_mod_cast e2
    exact hnm (by omega)
  have hCU : (⋃ n, C n) = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨⌊p 0 / (2 * π)⌋, ?_⟩
    have hp : 0 < 2 * π := by positivity
    have f1 := Int.floor_le (p 0 / (2 * π))
    have f2 := Int.lt_floor_add_one (p 0 / (2 * π))
    rw [le_div_iff₀ hp] at f1
    rw [div_lt_iff₀ hp] at f2
    simp only [hC, Band, mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, shift,
      Matrix.cons_val_zero]
    constructor <;> nlinarith
  rw [inter_iUnion, measure_iUnion (fun i j hij => (hd hij).mono inter_subset_right
    inter_subset_right) (fun n => measurableSet_band.inter (hBm n))]
  simp_rw [hstep]
  rw [← measure_iUnion (fun i j hij => (hCd hij).mono inter_subset_left inter_subset_left)
    (fun n => (hCm n).inter hA), ← iUnion_inter, hCU, univ_inter]

/-! ### The `12 N²` pixels of the sphere -/

/-- The first diagonal coordinate of the centre of base pixel `f`: faces `0–3`
are the northern ones, `4–7` the equatorial ones, `8–11` the southern ones. -/
def baseM (f : Fin 12) : ℤ := ((f : ℕ) : ℤ) % 4 + 1 - min (((f : ℕ) : ℤ) / 4) 1

/-- The second diagonal coordinate of the centre of base pixel `f`. -/
def baseN (f : Fin 12) : ℤ := ((f : ℕ) : ℤ) % 4 + max (((f : ℕ) : ℤ) / 4 - 1) 0

/-- The three rows of faces: north (`0–3`), equator (`4–7`), south (`8–11`). -/
theorem base_cases (f : Fin 12) :
    (((f : ℕ) : ℤ) / 4 = 0 ∧ baseM f = ((f : ℕ) : ℤ) % 4 + 1 ∧ baseN f = ((f : ℕ) : ℤ) % 4) ∨
    (((f : ℕ) : ℤ) / 4 = 1 ∧ baseM f = ((f : ℕ) : ℤ) % 4 ∧ baseN f = ((f : ℕ) : ℤ) % 4) ∨
    (((f : ℕ) : ℤ) / 4 = 2 ∧ baseM f = ((f : ℕ) : ℤ) % 4 ∧ baseN f = ((f : ℕ) : ℤ) % 4 + 1) := by
  revert f
  decide

/-- A pixel identifier: the face and the two indices within it. -/
abbrev PixelId (N : ℕ) := Fin 12 × Fin N × Fin N

theorem card_pixelId (N : ℕ) : Fintype.card (PixelId N) = 12 * N ^ 2 := by
  simp [Fintype.card_prod, sq]

/-- The canonical cell of a pixel identifier `(f, i, j)`. The index `i` counts to the north-east,
as the first diagonal coordinate does. The index `j` counts to the north-west, against the second
diagonal coordinate, which grows to the south-east. -/
def canon (N : ℕ) (x : PixelId N) : ℤ × ℤ :=
  (N * baseM x.1 + ((x.2.1 : ℕ) : ℤ), N * baseN x.1 + ((N : ℤ) - 1 - ((x.2.2 : ℕ) : ℤ)))

theorem mul_add_ediv {N : ℕ} (hN : 0 < N) (m : ℤ) {i : ℤ} (h0 : 0 ≤ i) (h1 : i < N) :
    ((N : ℤ) * m + i) / N = m := by
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ hNz, Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem valid_canon {N : ℕ} (hN : 0 < N) (x : PixelId N) : Valid N (canon N x).1 (canon N x).2 := by
  have hi := x.2.1.isLt
  have hj := x.2.2.isLt
  have hf := x.1.isLt
  rw [Valid, canon, mul_add_ediv hN _ (by positivity) (by exact_mod_cast hi),
    mul_add_ediv hN _ (by omega) (by omega), abs_le]
  rcases base_cases x.1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega

theorem mul_add_inj {N : ℕ} (hN : 0 < N) {a b i j : ℤ} (hi0 : 0 ≤ i) (hi1 : i < N) (hj0 : 0 ≤ j)
    (hj1 : j < N) (h : (N : ℤ) * a + i = N * b + j) : a = b ∧ i = j := by
  have h1 := mul_add_ediv hN a hi0 hi1
  have h2 := mul_add_ediv hN b hj0 hj1
  rw [h] at h1
  have hab : a = b := h1.symm.trans h2
  subst hab
  exact ⟨rfl, by linarith⟩

theorem canon_inj {N : ℕ} (hN : 0 < N) {x y : PixelId N} {n m : ℤ}
    (h1 : (canon N x).1 + 4 * N * n = (canon N y).1 + 4 * N * m)
    (h2 : (canon N x).2 + 4 * N * n = (canon N y).2 + 4 * N * m) : x = y := by
  obtain ⟨f, i, j⟩ := x
  obtain ⟨f', i', j'⟩ := y
  simp only [canon] at h1 h2
  have hi := i.isLt; have hj := j.isLt; have hi' := i'.isLt; have hj' := j'.isLt
  obtain ⟨ea, ei⟩ := mul_add_inj hN (a := baseM f + 4 * n) (b := baseM f' + 4 * m)
    (i := ((i : ℕ) : ℤ)) (j := ((i' : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hi) (by positivity) (by exact_mod_cast hi')
    (by linear_combination h1)
  obtain ⟨eb, ej⟩ := mul_add_inj hN (a := baseN f + 4 * n) (b := baseN f' + 4 * m)
    (i := (N : ℤ) - 1 - ((j : ℕ) : ℤ)) (j := (N : ℤ) - 1 - ((j' : ℕ) : ℤ)) (by omega) (by omega)
    (by omega) (by omega)
    (by linear_combination h2)
  have hf := f.isLt
  have hf' := f'.isLt
  have hff : (f : ℕ) = f' := by
    rcases base_cases f with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
    rcases base_cases f' with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;> omega
  have hii : (i : ℕ) = i' := by exact_mod_cast ei
  have hjj : (j : ℕ) = j' := by omega
  rw [Fin.ext hff, Fin.ext hii, Fin.ext hjj]

/-- Every valid cell is a `2π`-translate of exactly one canonical cell. -/
theorem exists_canon {N : ℕ} (hN : 0 < N) {I J : ℤ} (hv : Valid N I J) :
    ∃ x : PixelId N, ∃ t : ℤ, I = (canon N x).1 + 4 * N * t ∧ J = (canon N x).2 + 4 * N * t := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hI : (N : ℤ) * (I / N) + I % N = I := Int.mul_ediv_add_emod I N
  have hJ : (N : ℤ) * (J / N) + J % N = J := Int.mul_ediv_add_emod J N
  have hv' : |I / (N : ℤ) - J / (N : ℤ)| ≤ 1 := hv
  generalize I / (N : ℤ) = m at hI hv'
  generalize J / (N : ℤ) = n at hJ hv'
  have hi0 := Int.emod_nonneg I hNz.ne'
  have hi1 := Int.emod_lt_of_pos I hNz
  have hj0 := Int.emod_nonneg J hNz.ne'
  have hj1 := Int.emod_lt_of_pos J hNz
  rw [abs_le] at hv'
  generalize ht : min m n / 4 = t
  generalize hfz : 4 * (1 - (m - n)) + min m n % 4 = fz
  have hfz0 : 0 ≤ fz := by omega
  have hfz1 : fz < 12 := by omega
  refine ⟨(⟨fz.toNat, by omega⟩, ⟨(I % N).toNat, by omega⟩, ⟨((N : ℤ) - 1 - J % N).toNat, by omega⟩), t, ?_, ?_⟩
  · have hfc : ((fz.toNat : ℕ) : ℤ) = fz := Int.toNat_of_nonneg hfz0
    have hb : baseM ⟨fz.toNat, by omega⟩ = m - 4 * t := by
      rcases base_cases ⟨fz.toNat, by omega⟩ with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        simp only [hfc] at a0 a1 a2 <;> rw [a1] <;>
        rcases (by omega : m - n = -1 ∨ m - n = 0 ∨ m - n = 1) with h | h | h <;>
        first
        | (rw [min_eq_left (by omega)] at ht hfz; omega)
        | (rw [min_eq_right (by omega)] at ht hfz; omega)
    simp only [canon, hb, Int.toNat_of_nonneg hi0]
    linear_combination -hI
  · have hfc : ((fz.toNat : ℕ) : ℤ) = fz := Int.toNat_of_nonneg hfz0
    have hb : baseN ⟨fz.toNat, by omega⟩ = n - 4 * t := by
      rcases base_cases ⟨fz.toNat, by omega⟩ with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        simp only [hfc] at a0 a1 a2 <;> rw [a2] <;>
        rcases (by omega : m - n = -1 ∨ m - n = 0 ∨ m - n = 1) with h | h | h <;>
        first
        | (rw [min_eq_left (by omega)] at ht hfz; omega)
        | (rw [min_eq_right (by omega)] at ht hfz; omega)
    simp only [canon, hb, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (N : ℤ) - 1 - J % N)]
    linear_combination -hJ

/-- **The pixel `x` on the sphere**: the points of one turn of the cylinder
some `2π`-translate of which lies in the canonical cell of `x`. -/
def SPix (N : ℕ) (x : PixelId N) : Set R2 :=
  Dom ∩ ⋃ n : ℤ, (fun p => p + shift n) ⁻¹' pixel N (canon N x).1 (canon N x).2

theorem mem_spix {N : ℕ} {x : PixelId N} {p : R2} :
    p ∈ SPix N x ↔ p ∈ Dom ∧ ∃ n : ℤ, idx N (proj p) =
      ((canon N x).1 - 4 * N * n, (canon N x).2 - 4 * N * n) := by
  simp only [SPix, mem_inter_iff, mem_iUnion, mem_preimage, add_shift_mem_pixel]
  constructor
  · rintro ⟨hD, n, -, h⟩; exact ⟨hD, n, h⟩
  · rintro ⟨hD, n, h⟩; exact ⟨hD, n, dom_subset_cyl hD, h⟩

theorem measurableSet_spix (N : ℕ) (x : PixelId N) : MeasurableSet (SPix N x) :=
  measurableSet_dom.inter (MeasurableSet.iUnion fun n =>
    measurable_add_const (shift n) (measurableSet_pixel N _ _))

theorem dom_eq_band_inter : Dom = Band ∩ Cyl := by
  ext p
  simp only [Dom, Band, Cyl, mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- **Every pixel of the sphere has area `4π / (12 N²)`.** -/
theorem volume_spix {N : ℕ} (hN : 0 < N) (x : PixelId N) :
    volume (SPix N x) = ENNReal.ofReal (4 * π / (12 * N ^ 2)) := by
  set c := canon N x
  have hsub : (⋃ n : ℤ, (fun p => p + shift n) ⁻¹' pixel N c.1 c.2) ⊆ Cyl := by
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.1 hp
    exact (add_shift_mem_cyl p n).1 hn.1
  have hd : Pairwise (Disjoint on fun n : ℤ => (fun p => p + shift n) ⁻¹' pixel N c.1 c.2) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    intro p hn hm
    simp only [mem_preimage, add_shift_mem_pixel] at hn hm
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN
    have e1 := congrArg Prod.fst hn.2
    have e2 := congrArg Prod.fst hm.2
    simp only at e1 e2
    have : (4 * N : ℤ) * n = 4 * N * m := by linarith
    exact hnm (mul_left_cancel₀ (by positivity) this)
  rw [SPix, dom_eq_band_inter, inter_assoc, inter_eq_right.2 hsub,
    volume_band_inter_iUnion (measurableSet_pixel N _ _) hd, volume_pixel hN (valid_canon hN x)]

/-- **Different pixels do not overlap.** -/
theorem pairwise_disjoint_spix {N : ℕ} (hN : 0 < N) : Pairwise (Disjoint on SPix N) := by
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro p hx hy
  obtain ⟨-, n, hn⟩ := mem_spix.1 hx
  obtain ⟨-, m, hm⟩ := mem_spix.1 hy
  rw [hn, Prod.mk.injEq] at hm
  exact hxy (canon_inj hN (n := -n) (m := -m) (by linarith [hm.1]) (by linarith [hm.2]))

/-- **The pixels cover the sphere** (without its poles). -/
theorem iUnion_spix {N : ℕ} (hN : 0 < N) : (⋃ x, SPix N x) = Dom := by
  refine Subset.antisymm (iUnion_subset fun x => inter_subset_left) fun p hp => ?_
  have hv := (valid_idx_iff hN (proj p)).2 (proj_mem_stair (dom_subset_cyl hp))
  obtain ⟨x, t, h1, h2⟩ := exists_canon hN hv
  refine mem_iUnion.2 ⟨x, mem_spix.2 ⟨hp, -t, ?_⟩⟩
  rw [Prod.ext_iff]
  constructor
  · show (idx N (proj p)).1 = _; rw [h1]; ring
  · show (idx N (proj p)).2 = _; rw [h2]; ring

/-- The pixel areas add up to the area of the sphere. -/
theorem sum_volume_spix {N : ℕ} (hN : 0 < N) :
    ∑ x : PixelId N, volume (SPix N x) = ENNReal.ofReal (4 * π) := by
  rw [← volume_dom, ← iUnion_spix hN, measure_iUnion (pairwise_disjoint_spix hN)
    (measurableSet_spix N), tsum_fintype]

/-- The same count done by hand: `12 N²` pixels of area `4π / (12 N²)`. -/
theorem card_mul_pixel_area {N : ℕ} (hN : 0 < N) :
    (Fintype.card (PixelId N) : ℝ) * (4 * π / (12 * N ^ 2)) = 4 * π := by
  rw [card_pixelId]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

/-! ### The hierarchy -/

theorem cell_subset_parent {N : ℕ} (I J : ℤ) : cell (2 * N) I J ⊆ cell N (I / 2) (J / 2) := by
  intro q hq
  have hq' : idx (2 * N) q = (I, J) := hq
  simp only [idx, Prod.mk.injEq] at hq'
  show idx N q = (I / 2, J / 2)
  simp only [idx, Prod.mk.injEq]
  have h2 : (0 : ℕ) < 2 := by norm_num
  constructor
  · rw [floor_eq_floor_mul_div h2, ← hq'.1]; push_cast; ring_nf
  · rw [floor_eq_floor_mul_div h2, ← hq'.2]; push_cast; ring_nf

theorem pixel_subset_parent {N : ℕ} (I J : ℤ) :
    pixel (2 * N) I J ⊆ pixel N (I / 2) (J / 2) :=
  inter_subset_inter_right _ (preimage_mono (cell_subset_parent I J))

/-- **The hierarchy**: the pixel `(f, i, j)` at resolution `2N` lies in the
pixel `(f, i/2, j/2)` at resolution `N`. -/
theorem spix_subset_parent {M N : ℕ} (hM : M = 2 * N) (x : PixelId M) (y : PixelId N)
    (hf : y.1 = x.1) (hi : (y.2.1 : ℕ) = x.2.1 / 2) (hj : (y.2.2 : ℕ) = x.2.2 / 2) :
    SPix M x ⊆ SPix N y := by
  subst hM
  have hc1 : (canon (2 * N) x).1 / 2 = (canon N y).1 := by
    simp only [canon, hf, hi]
    push_cast
    rw [show (2 * (N : ℤ) * baseM x.1 + ((x.2.1 : ℕ) : ℤ)) = ((x.2.1 : ℕ) : ℤ) +
      (N * baseM x.1) * 2 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
    ring
  have hc2 : (canon (2 * N) x).2 / 2 = (canon N y).2 := by
    simp only [canon, hf, hj]
    push_cast
    rw [show (2 * (N : ℤ) * baseN x.1 + (2 * (N : ℤ) - 1 - ((x.2.2 : ℕ) : ℤ))) =
      (2 * (N : ℤ) - 1 - ((x.2.2 : ℕ) : ℤ)) + (N * baseN x.1) * 2 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num)]
    omega
  intro p hp
  refine ⟨hp.1, ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hp.2
  exact mem_iUnion.2 ⟨n, by
    have := pixel_subset_parent (N := N) _ _ hn
    rwa [hc1, hc2] at this⟩

/-- The NESTED index at resolution `2^k`: the face times `4^k` plus the Morton
code of the indices within the face. -/
def nest (k : ℕ) (x : PixelId (2 ^ k)) : ℕ := 4 ^ k * x.1 + Tiles.morton k x.2.1 x.2.2

/-- The NESTED numbering is a bijection onto `Fin (12 · 4^k)`. -/
def nestEquiv (k : ℕ) : PixelId (2 ^ k) ≃ Fin (12 * 4 ^ k) :=
  (Equiv.prodCongr (Equiv.refl _) (Tiles.mortonEquiv k)).trans finProdFinEquiv

theorem nestEquiv_val (k : ℕ) (x : PixelId (2 ^ k)) : (nestEquiv k x : ℕ) = nest k x := by
  simp only [nestEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, finProdFinEquiv_apply_val,
    Prod.map_fst, Prod.map_snd, Equiv.coe_refl, id_eq, Tiles.mortonEquiv_val, nest]
  ring

/-- **Dividing the NESTED index by 4 gives the parent pixel.** -/
theorem nest_succ_div_four (k : ℕ) (x : Fin 12) (t : Tiles.Tile (k + 1)) :
    nest (k + 1) (x, t) / 4 = nest k (x, Tiles.parent t) := by
  simp only [nest, Tiles.parent_val]
  rw [pow_succ, show 4 ^ k * 4 * (x : ℕ) = (4 ^ k * x) * 4 by ring, add_comm,
    Nat.add_mul_div_right _ _ (by norm_num), Tiles.morton_div_four, add_comm]

/-- The pixel with NESTED index `n` at order `k + 1` lies in the pixel with
index `n / 4` at order `k`. -/
theorem spix_subset_nest_parent (k : ℕ) (x : Fin 12) (t : Tiles.Tile (k + 1)) :
    SPix (2 ^ (k + 1)) (x, t) ⊆ SPix (2 ^ k) (x, Tiles.parent t) :=
  spix_subset_parent (pow_succ' 2 k) _ _ rfl (Tiles.parent_val t).1 (Tiles.parent_val t).2

/-! ### Rings of constant latitude -/

/-- The centre of the cell `(I, J)`. -/
def cellCenter (N : ℕ) (I J : ℤ) : R2 :=
  diag (((I : ℝ) + 1 / 2) / N - 1 / 2) (((J : ℝ) + 1 / 2) / N - 1 / 2)

theorem cellCenter_mem_cell {N : ℕ} (hN : 0 < N) (I J : ℤ) : cellCenter N I J ∈ cell N I J := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  show idx N (cellCenter N I J) = (I, J)
  rw [cellCenter, idx, aC_diag, bC_diag, Prod.mk.injEq]
  constructor
  · rw [show (N : ℝ) * (((I : ℝ) + 1 / 2) / N - 1 / 2 + 1 / 2) = I + 1 / 2 by field_simp; ring,
      Int.floor_eq_iff]; constructor <;> linarith
  · rw [show (N : ℝ) * (((J : ℝ) + 1 / 2) / N - 1 / 2 + 1 / 2) = J + 1 / 2 by field_simp; ring,
      Int.floor_eq_iff]; constructor <;> linarith

theorem cellCenter_y (N : ℕ) (I J : ℤ) : cellCenter N I J 1 = π * (I - J) / (4 * N) := by
  show π / 4 * ((((I : ℝ) + 1 / 2) / N - 1 / 2) - (((J : ℝ) + 1 / 2) / N - 1 / 2)) = _
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
    ring

/-- The centre of a valid cell comes from a point of its pixel. -/
theorem inv_cellCenter_mem_pixel {N : ℕ} (hN : 0 < N) {I J : ℤ} (hv : Valid N I J) :
    inv (cellCenter N I J) ∈ pixel N I J := by
  have hs := cell_subset_stair hN hv (cellCenter_mem_cell hN I J)
  refine ⟨inv_mem_cyl hs, ?_⟩
  show proj (inv (cellCenter N I J)) ∈ cell N I J
  rw [proj_inv hs]
  exact cellCenter_mem_cell hN I J

/-- **The latitude of a pixel centre depends only on `I - J`.** -/
theorem inv_cellCenter_z (N : ℕ) (I J : ℤ) :
    inv (cellCenter N I J) 1 = zOfY (π * (I - J) / (4 * N)) := by
  show zOfY (cellCenter N I J 1) = _
  rw [cellCenter_y]

theorem projY_zOfY {y : ℝ} (hy : |y| < π / 2) : projY (zOfY y) = y := by
  have hq : (![π / 4, y] : R2) ∈ Stair := by
    have hf : facet (π / 4) = 0 := by
      apply facet_eq_of
      · simp; positivity
      · push_cast; linarith [pi_pos]
    show |y| ≤ π / 4 ∨ (|y| < π / 2 ∧ -(π / 2 - |y|) ≤ π / 4 - center (facet (π / 4)) ∧
      π / 4 - center (facet (π / 4)) < π / 2 - |y|)
    rw [hf, center]
    right
    refine ⟨hy, ?_, ?_⟩ <;> push_cast <;> linarith
  have := congrFun (proj_inv hq) 1
  exact this

theorem zOfY_injOn : InjOn zOfY {y | |y| < π / 2} := by
  intro y hy y' hy' h
  rw [← projY_zOfY hy, ← projY_zOfY hy', h]

theorem abs_sub_lt_of_valid {N : ℕ} (hN : 0 < N) {I J : ℤ} (hv : Valid N I J) :
    |I - J| < 2 * N := by
  have hs := cell_subset_stair hN hv (cellCenter_mem_cell hN I J)
  have hy : |cellCenter N I J 1| < π / 2 := by
    rcases hs with h | ⟨h, -, -⟩
    · linarith [pi_pos]
    · exact h
  rw [cellCenter_y, abs_div, abs_mul, abs_of_pos pi_pos,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * N), div_lt_iff₀ (by positivity)] at hy
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h' : |((I - J : ℤ) : ℝ)| < 2 * N := by push_cast; nlinarith [pi_pos]
  rw [← Int.cast_abs] at h'
  exact_mod_cast h'

/-- **Different rings, different latitudes.** -/
theorem ring_z_injective {N : ℕ} (hN : 0 < N) {I J I' J' : ℤ} (hv : Valid N I J)
    (hv' : Valid N I' J') (h : inv (cellCenter N I J) 1 = inv (cellCenter N I' J') 1) :
    I - J = I' - J' := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have mem : ∀ {a b : ℤ}, Valid N a b → |π * (a - b) / (4 * N)| < π / 2 := by
    intro a b hab
    have := abs_sub_lt_of_valid hN hab
    have h' : |((a - b : ℤ) : ℝ)| < 2 * N := by rw [← Int.cast_abs]; exact_mod_cast this
    push_cast at h'
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 4 * N),
      div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  rw [inv_cellCenter_z, inv_cellCenter_z] at h
  have := zOfY_injOn (mem hv) (mem hv') h
  have hp : (π : ℝ) ≠ 0 := pi_pos.ne'
  have e : ((I - J : ℤ) : ℝ) = ((I' - J' : ℤ) : ℝ) := by
    push_cast
    field_simp at this
    linarith
  exact_mod_cast e

/-- **The rings**: `I - J` takes, over the valid cells, exactly the values
strictly between `-2N` and `2N`. -/
theorem exists_valid_iff {N : ℕ} (hN : 0 < N) (r : ℤ) :
    (∃ I J : ℤ, Valid N I J ∧ I - J = r) ↔ -(2 * N : ℤ) < r ∧ r < 2 * N := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨I, J, hv, rfl⟩
    have := abs_sub_lt_of_valid hN hv
    rw [abs_lt] at this
    exact this
  · rintro ⟨h1, h2⟩
    rcases le_or_gt 0 r with hr | hr
    · refine ⟨r, 0, ?_, by ring⟩
      rw [Valid, Int.zero_ediv, sub_zero, abs_le]
      have a1 : 0 ≤ r / N := Int.ediv_nonneg hr hNz.le
      have a2 : r / N < 2 := (Int.ediv_lt_iff_lt_mul hNz).2 (by linarith)
      omega
    · refine ⟨0, -r, ?_, by ring⟩
      rw [Valid, Int.zero_ediv, zero_sub, abs_neg, abs_le]
      have a1 : 0 ≤ -r / N := Int.ediv_nonneg (by linarith) hNz.le
      have a2 : -r / N < 2 := (Int.ediv_lt_iff_lt_mul hNz).2 (by linarith)
      omega

/-- There are `4N - 1` rings. -/
theorem card_rings (N : ℕ) : (Finset.Ioo (-(2 * N : ℤ)) (2 * N)).card = 4 * N - 1 := by
  rw [Int.card_Ioo]
  omega

/-! ### Checks -/

/-- Base pixel 0 is the northern square centred at `(1, 0)`, base pixel 4 the
equatorial square at `(0, 0)`, base pixel 8 the southern square at `(0, 1)`. -/
example : (baseM 0, baseN 0, baseM 4, baseN 4, baseM 8, baseN 8) = (1, 0, 0, 0, 0, 1) := by
  decide

/-- At order 1 (`N = 2`) the NESTED index of face 5, column 1, row 1 is
`4 · 5 + 3 = 23`. -/
example : nest 1 (5, (1, 1)) = 23 := by decide

/-- `N = 1` has 3 rings (north, equator, south) and `N = 2` has 7. -/
example : (Finset.Ioo (-(2 * 1 : ℤ)) (2 * 1)).card = 3 ∧
    (Finset.Ioo (-(2 * 2 : ℤ)) (2 * 2)).card = 7 := by decide

end

end Geodesy.HEALPix
