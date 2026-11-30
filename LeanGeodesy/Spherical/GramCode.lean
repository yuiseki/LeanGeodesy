import LeanGeodesy.Spherical.Packing
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Chebyshev

/-!
# Spherical codes in every dimension and their Gram matrices

`Packing.lean` works on `S²`, with Rankin's dimension bounds already stated in
any finite dimension. This file sets up codes in an arbitrary real inner
product space `V` and the Gram matrix theory behind linear and semidefinite
programming bounds.

## Codes and Gram matrices

`IsCodeIn t x`: unit vectors with pairwise inner products at most `t`.

* `gram_diag`, `gram_offdiag_le`, `inner_ge_neg_one`: the Gram matrix of a code
  has unit diagonal and off-diagonal entries in `[−1, t]`; it is positive
  semidefinite (Mathlib's `posSemidef_gram`).
* `sum_gram_eq`: the sum of all entries is `‖Σ xᵢ‖²`.
* `dist_sq_eq_gram`, `gram_comp_isometry`: the Gram matrix determines the
  distances and is invariant under linear isometries.
* `rank_gram_le`: its rank is at most the dimension.
* **Realization** (`exists_gram_eq`): every positive semidefinite real
  matrix is the Gram matrix of vectors in `ℝᴺ` (through the matrix square
  root), and one of rank at most `d` of vectors in `ℝᵈ`
  (`exists_gram_eq_of_rank_le`). Hence `exists_code_iff_gram`: an `N`-point
  code with threshold `t` exists in `ℝᴺ` iff a positive semidefinite matrix with
  unit diagonal and off-diagonal entries at most `t` exists, and
  `exists_code_iff_gram_rank`: one exists in `ℝᵈ` iff such a matrix of rank at
  most `d` exists. Spherical code problems in dimension `d` are thus rank
  constrained semidefinite problems; dropping the rank gives the SDP
  relaxation.

## Bounds in every dimension

* `simplex_bound`: `N ≥ 2` unit vectors with pairwise inner products at most
  `t` force `1 + (N − 1) t ≥ 0` (Rankin's simplex bound, any dimension).
* `simplex_tight`: equality forces `Σ xᵢ = 0` and every inner product equal
  to `−1/(N − 1)` (the regular simplex), and then `N ≤ d + 1` in dimension `d`
  (`simplex_tight_card_le`, from `rankin_orthoplex_bound_finrank`).

## Positive definite kernels

`IsPDKernel V f`: for every finite family of unit vectors of `V`, the matrix
`f(⟪xᵢ, xⱼ⟫)` is positive semidefinite.

* closed under sums, nonnegative multiples and products (Schur's product
  theorem, `IsPDKernel.mul`);
* `isPDKernel_id`, `isPDKernel_pow`, `isPDKernel_poly`: every polynomial with
  nonnegative coefficients is positive definite in every dimension (the easy
  half of Schoenberg's theorem);
* `isPDKernel_gegenbauer2`: in dimension `d ≥ 2`, the degree-2 Gegenbauer
  polynomial `(d t² − 1)/(d − 1)` is positive definite, from
  `Σ cᵢ cⱼ ⟪xᵢ, xⱼ⟫² ≥ (Σ cᵢ)²/d`.
-/

namespace Geodesy.Spherical

open Matrix Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Unit vectors with pairwise inner products at most `t`. -/
def IsCodeIn (t : ℝ) {N : ℕ} (x : Fin N → V) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ t

variable {N : ℕ} {t : ℝ}

theorem gram_diag {x : Fin N → V} (hx : ∀ i, ‖x i‖ = 1) (i : Fin N) : gram ℝ x i i = 1 := by
  rw [gram_apply, real_inner_self_eq_norm_sq, hx i, one_pow]

theorem gram_offdiag_le {x : Fin N → V} (hx : IsCodeIn t x) {i j : Fin N} (hij : i ≠ j) :
    gram ℝ x i j ≤ t := hx.2 i j hij

theorem inner_ge_neg_one {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ inner ℝ x y := by
  have := neg_le_of_abs_le (abs_real_inner_le_norm x y)
  rwa [hx, hy, one_mul] at this

theorem inner_le_one_of_norm {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : inner ℝ x y ≤ 1 := by
  have := real_inner_le_norm x y
  rwa [hx, hy, one_mul] at this

/-- The sum of the entries of the Gram matrix is `‖Σ xᵢ‖²`. -/
theorem sum_gram_eq (x : Fin N → V) : ∑ i, ∑ j, gram ℝ x i j = ‖∑ i, x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, gram_apply]

/-- The Gram matrix determines the distances. -/
theorem dist_sq_eq_gram (x : Fin N → V) (i j : Fin N) :
    ‖x i - x j‖ ^ 2 = gram ℝ x i i + gram ℝ x j j - 2 * gram ℝ x i j := by
  rw [@norm_sub_sq_real, gram_apply, gram_apply, gram_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

/-- Linear isometries keep the Gram matrix. -/
theorem gram_comp_isometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : V →ₗᵢ[ℝ] W) (x : Fin N → V) : gram ℝ (f ∘ x) = gram ℝ x := by
  ext i j
  simp [gram_apply, f.inner_map_map]

/-- The rank of a Gram matrix is at most the dimension. -/
theorem rank_gram_le [FiniteDimensional ℝ V] (x : Fin N → V) : (gram ℝ x).rank ≤ finrank ℝ V := by
  rw [gram_eq_conjTranspose_mul (stdOrthonormalBasis ℝ V)]
  refine (rank_mul_le_right _ _).trans ?_
  exact (rank_le_height _).trans (by simp)

/-- **Realization**: a positive semidefinite real matrix is the Gram matrix of
vectors in `ℝᴺ`. -/
theorem exists_gram_eq (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.PosSemidef) :
    ∃ v : Fin N → EuclideanSpace ℝ (Fin N), gram ℝ v = G := by
  open scoped MatrixOrder in
  let S := CFC.sqrt G
  have hS : S * S = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hSt : Sᵀ = S := by
    have := (CFC.sqrt_nonneg G).isSelfAdjoint
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  refine ⟨fun i => WithLp.toLp 2 fun k => S k i, ?_⟩
  ext i j
  rw [gram_apply, ← hS, mul_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : S i k = S k i := by rw [← transpose_apply S k i, hSt]
  rw [this, mul_comm]

/-- **Realization in the dimension of the rank**: a positive semidefinite real
matrix of rank at most `d` is the Gram matrix of vectors in `ℝᵈ`. -/
theorem exists_gram_eq_of_rank_le (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.PosSemidef) {d : ℕ}
    (hd : G.rank ≤ d) : ∃ y : Fin N → EuclideanSpace ℝ (Fin d), gram ℝ y = G := by
  obtain ⟨S, hS, hSt⟩ : ∃ S : Matrix (Fin N) (Fin N) ℝ, S * S = G ∧ Sᵀ = S := by
    open scoped MatrixOrder in
    refine ⟨CFC.sqrt G, CFC.sqrt_mul_sqrt_self G hG.nonneg, ?_⟩
    have := (CFC.sqrt_nonneg G).isSelfAdjoint
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 fun k => S k i
  have hv : ∀ i j, inner ℝ (v i) (v j) = G i j := fun i j => by
    rw [← hS, mul_apply]
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : S i k = S k i := by rw [← transpose_apply S k i, hSt]
    rw [this, mul_comm]
  let W := Submodule.span ℝ (Set.range v)
  have hW : finrank ℝ W ≤ d := by
    have h1 : G.rank = S.rank := by
      rw [← hS]
      conv_lhs => rw [show S * S = Sᵀ * S by rw [hSt]]
      exact rank_transpose_mul_self S
    have h3 : W = (Submodule.span ℝ (Set.range S.col)).map
        (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1
    rw [h3, LinearEquiv.finrank_map_eq, ← rank_eq_finrank_span_cols, ← h1]
    exact hd
  let b := stdOrthonormalBasis ℝ W
  let e : Fin (finrank ℝ W) → EuclideanSpace ℝ (Fin d) := fun k =>
    EuclideanSpace.single (Fin.castLE hW k) 1
  have he : Orthonormal ℝ e :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).comp _ (Fin.castLE_injective hW)
  let w : Fin N → W := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨fun i => ∑ k, b.repr (w i) k • e k, ?_⟩
  ext i j
  rw [gram_apply, he.inner_sum, ← hv]
  simp only [conj_trivial]
  have : inner ℝ (b.repr (w i)) (b.repr (w j)) = inner ℝ (w i) (w j) := b.repr.inner_map_map _ _
  have h2 : inner ℝ (v i) (v j) = inner ℝ (w i) (w j) := (Submodule.coe_inner W (w i) (w j)).symm
  rw [h2, ← this]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Codes are Gram matrices**: an `N`-point code with threshold `t` exists
iff a positive semidefinite matrix with unit diagonal and off-diagonal entries
at most `t` does. -/
theorem exists_code_iff_gram :
    (∃ x : Fin N → EuclideanSpace ℝ (Fin N), IsCodeIn t x) ↔
      ∃ G : Matrix (Fin N) (Fin N) ℝ, G.PosSemidef ∧ (∀ i, G i i = 1) ∧
        ∀ i j, i ≠ j → G i j ≤ t := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨gram ℝ x, posSemidef_gram ℝ x, gram_diag hx.1, fun i j hij => hx.2 i j hij⟩
  · rintro ⟨G, hG, hd, ho⟩
    obtain ⟨v, hv⟩ := exists_gram_eq G hG
    refine ⟨v, fun i => ?_, fun i j hij => ?_⟩
    · have := congrFun (congrFun hv i) i
      rw [gram_apply, real_inner_self_eq_norm_sq, hd i] at this
      have h0 : 0 ≤ ‖v i‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖v i‖ - 1)]
    · have := congrFun (congrFun hv i) j
      rw [gram_apply] at this
      rw [this]
      exact ho i j hij

/-- **Codes in dimension `d` are Gram matrices of rank at most `d`.** -/
theorem exists_code_iff_gram_rank {d : ℕ} :
    (∃ x : Fin N → EuclideanSpace ℝ (Fin d), IsCodeIn t x) ↔
      ∃ G : Matrix (Fin N) (Fin N) ℝ, G.PosSemidef ∧ G.rank ≤ d ∧ (∀ i, G i i = 1) ∧
        ∀ i j, i ≠ j → G i j ≤ t := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨gram ℝ x, posSemidef_gram ℝ x, (rank_gram_le x).trans (by simp),
      gram_diag hx.1, fun i j hij => hx.2 i j hij⟩
  · rintro ⟨G, hG, hr, hd, ho⟩
    obtain ⟨v, hv⟩ := exists_gram_eq_of_rank_le G hG hr
    refine ⟨v, fun i => ?_, fun i j hij => ?_⟩
    · have := congrFun (congrFun hv i) i
      rw [gram_apply, real_inner_self_eq_norm_sq, hd i] at this
      have h0 : 0 ≤ ‖v i‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖v i‖ - 1)]
    · have := congrFun (congrFun hv i) j
      rw [gram_apply] at this
      rw [this]
      exact ho i j hij

/-! ## Bounds in every dimension -/

/-- The sum of all inner products of a code is at most `N + N (N − 1) t`. -/
theorem sum_inner_le {x : Fin N → V} (hx : IsCodeIn t x) :
    ∑ i, ∑ j, inner ℝ (x i) (x j) ≤ N + N * (N - 1) * t := by
  classical
  have h : ∀ i, ∑ j, inner ℝ (x i) (x j) ≤ 1 + (N - 1) * t := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hx.1 i,
      one_pow]
    have : ∑ j ∈ Finset.univ.erase i, inner ℝ (x i) (x j) ≤ ∑ j ∈ Finset.univ.erase i, t :=
      Finset.sum_le_sum fun j hj => hx.2 i j (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    have hN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact i.elim0)
      push_cast [this]; ring
    rw [hN] at this
    linarith
  calc ∑ i, ∑ j, inner ℝ (x i) (x j) ≤ ∑ _i : Fin N, (1 + (N - 1) * t) := Finset.sum_le_sum fun i _ => h i
    _ = N + N * (N - 1) * t := by simp; ring

/-- **Rankin's simplex bound in every dimension.** -/
theorem simplex_bound {x : Fin N → V} (hx : IsCodeIn t x) (hN : 1 ≤ N) : 0 ≤ 1 + (N - 1) * t := by
  have h1 := sum_inner_le hx
  have h2 : 0 ≤ ∑ i, ∑ j, inner ℝ (x i) (x j) := by
    have := sum_gram_eq x
    simp only [gram_apply] at this
    rw [this]; positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith

/-- **The tight case is the regular simplex**: with `t = −1/(N − 1)` the
vectors sum to zero and every inner product equals `t`. -/
theorem simplex_tight {x : Fin N → V} (hN : 2 ≤ N) (hx : IsCodeIn (-1 / (N - 1)) x) :
    ∑ i, x i = 0 ∧ ∀ i j, i ≠ j → inner ℝ (x i) (x j) = -1 / (N - 1) := by
  classical
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsum := sum_inner_le hx
  have hval : (N : ℝ) + N * (N - 1) * (-1 / (N - 1)) = 0 := by field_simp; ring
  rw [hval] at hsum
  have hg := sum_gram_eq x
  simp only [gram_apply] at hg
  have hzero : ‖∑ i, x i‖ ^ 2 = 0 := le_antisymm (hg ▸ hsum) (sq_nonneg _)
  refine ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hzero), fun i j hij => ?_⟩
  -- every term is at most its bound and the bounds add up to the total `0`
  by_contra hne
  have hlt : inner ℝ (x i) (x j) < -1 / (N - 1) := lt_of_le_of_ne (hx.2 i j hij) hne
  let b : Fin N → Fin N → ℝ := fun a c => if a = c then 1 else -1 / (N - 1)
  have hle : ∀ a c, inner ℝ (x a) (x c) ≤ b a c := fun a c => by
    by_cases h : a = c
    · subst h; simp [b, hx.1 a]
    · simp only [b, ite_eq_right h]; exact hx.2 a c h
  have hb : ∑ a, ∑ c, b a c = 0 := by
    have : ∀ a, ∑ c, b a c = 1 + (N - 1) * (-1 / (N - 1)) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [b, ite_eq_left rfl]
      rw [Finset.sum_congr rfl fun c hc => ite_eq_right (Finset.ne_of_mem_erase hc).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : 1 ≤ N := by omega
      push_cast [this]; ring
    simp_rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hstrict : ∑ a, ∑ c, inner ℝ (x a) (x c) < ∑ a, ∑ c, b a c := by
    refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun c _ => hle a c)
      ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun c _ => hle i c) ⟨j, Finset.mem_univ _, ?_⟩⟩
    simp only [b, ite_eq_right hij]; exact hlt
  have h0 : 0 ≤ ∑ a, ∑ c, inner ℝ (x a) (x c) := hg ▸ sq_nonneg _
  linarith

/-- In the tight case `N ≤ d + 1` in dimension `d`. -/
theorem simplex_tight_card_le [FiniteDimensional ℝ V] {x : Fin N → V} (hN : 2 ≤ N)
    (hx : IsCodeIn (-1 / (N - 1)) x) : N ≤ finrank ℝ V + 1 := by
  by_contra hlt
  push Not at hlt
  have hN1 : (0 : ℝ) < N - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨i, j, hij, hge⟩ := rankin_orthoplex_bound_finrank (finrank ℝ V) le_rfl hlt x
    (fun i h => by have := hx.1 i; rw [h, norm_zero] at this; exact zero_ne_one this)
  have := (simplex_tight hN hx).2 i j hij
  rw [this] at hge
  have : -1 / ((N : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hN1
  linarith

/-! ## Positive definite kernels -/

variable (V) in
/-- `f` is a positive definite kernel on the unit sphere of `V`. -/
def IsPDKernel (f : ℝ → ℝ) : Prop :=
  ∀ (N : ℕ) (x : Fin N → V), (∀ i, ‖x i‖ = 1) →
    (Matrix.of fun i j => f (inner ℝ (x i) (x j))).PosSemidef

theorem IsPDKernel.add {f g : ℝ → ℝ} (hf : IsPDKernel V f) (hg : IsPDKernel V g) :
    IsPDKernel V (f + g) := fun N x hx => by
  have := (hf N x hx).add (hg N x hx)
  convert this using 1
  ext i j; rfl

theorem IsPDKernel.smul {f : ℝ → ℝ} (hf : IsPDKernel V f) {c : ℝ} (hc : 0 ≤ c) :
    IsPDKernel V (c • f) := fun N x hx => by
  have := (hf N x hx).smul hc
  convert this using 1
  ext i j; rfl

/-- **Schur**: products of positive definite kernels are positive definite. -/
theorem IsPDKernel.mul {f g : ℝ → ℝ} (hf : IsPDKernel V f) (hg : IsPDKernel V g) :
    IsPDKernel V (f * g) := fun N x hx => by
  have := (hf N x hx).hadamard (hg N x hx)
  convert this using 1
  ext i j; rfl

theorem isPDKernel_const {c : ℝ} (hc : 0 ≤ c) : IsPDKernel V fun _ => c := fun N x _ => by
  have : (Matrix.of fun (_ : Fin N) (_ : Fin N) => c) = c • Matrix.of fun _ _ => (1 : ℝ) := by
    ext; simp
  rw [this]
  refine PosSemidef.smul ?_ hc
  have : (Matrix.of fun (_ : Fin N) (_ : Fin N) => (1 : ℝ)) = vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext; simp [vecMulVec]
  rw [this]
  simpa using posSemidef_vecMulVec_self_star (fun _ : Fin N => (1 : ℝ))

theorem isPDKernel_id : IsPDKernel V id := fun N x _ => by
  have := posSemidef_gram ℝ x
  convert this using 1
  ext i j; rfl

theorem isPDKernel_pow (k : ℕ) : IsPDKernel V fun s => s ^ k := by
  induction k with
  | zero => simpa using isPDKernel_const (V := V) zero_le_one
  | succ k ih =>
    have := ih.mul isPDKernel_id
    convert this using 1
    funext s; simp [pow_succ]

/-- **Polynomials with nonnegative coefficients are positive definite in every
dimension.** -/
theorem isPDKernel_poly (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (m : ℕ) :
    IsPDKernel V fun s => ∑ k ∈ Finset.range m, a k * s ^ k := by
  induction m with
  | zero => simpa using isPDKernel_const (V := V) le_rfl
  | succ m ih =>
    have := ih.add ((isPDKernel_pow (V := V) m).smul (ha m))
    convert this using 1
    funext s; simp [Finset.sum_range_succ]

/-- A positive semidefinite matrix has a nonnegative sum of entries. -/
theorem posSemidef_sum_nonneg {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) :
    0 ≤ ∑ i, ∑ j, M i j := by
  have := hM.dotProduct_mulVec_nonneg (fun _ => 1)
  simpa [dotProduct, mulVec, Finset.mul_sum] using this

/-- `Σ cᵢ cⱼ ⟪xᵢ, xⱼ⟫² ≥ (Σ cᵢ)² / d` for unit vectors in `ℝᵈ`. -/
theorem sum_mul_inner_sq_ge {d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ = 1)
    (c : Fin N → ℝ) :
    (∑ i, c i) ^ 2 ≤ d * ∑ i, ∑ j, c i * c j * inner ℝ (x i) (x j) ^ 2 := by
  have hin : ∀ i j, inner ℝ (x i) (x j) = ∑ a, x i a * x j a := fun i j => by
    simp [PiLp.inner_apply, mul_comm]
  have hunit : ∀ i, ∑ a, x i a * x i a = 1 := fun i => by
    rw [← hin, real_inner_self_eq_norm_sq, hx i, one_pow]
  -- `Σ cᵢ cⱼ ⟪xᵢ, xⱼ⟫² = Σ_{a,b} (Σᵢ cᵢ xᵢₐ xᵢ_b)²`
  let T : Fin N → Fin N → Fin d → Fin d → ℝ := fun i j a b =>
    c i * x i a * x i b * (c j * x j a * x j b)
  have e1 : ∀ i j, c i * c j * inner ℝ (x i) (x j) ^ 2 = ∑ a, ∑ b, T i j a b := by
    intro i j
    rw [hin, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [T]; ring
  have e2 : ∀ a b, (∑ i, c i * x i a * x i b) ^ 2 = ∑ i, ∑ j, T i j a b := by
    intro a b
    rw [sq, Finset.sum_mul_sum]
  have hexp : ∑ i, ∑ j, c i * c j * inner ℝ (x i) (x j) ^ 2 =
      ∑ a, ∑ b, (∑ i, c i * x i a * x i b) ^ 2 := by
    simp_rw [e1, e2]
    calc ∑ i, ∑ j, ∑ a, ∑ b, T i j a b = ∑ i, ∑ a, ∑ j, ∑ b, T i j a b :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, T i j a b :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, T i j a b := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j, T i j a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hdiag : ∑ a, (∑ i, c i * x i a * x i a) ^ 2 ≤ ∑ a, ∑ b, (∑ i, c i * x i a * x i b) ^ 2 :=
    Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (f := fun b => (∑ i, c i * x i a * x i b) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have htr : ∑ a, ∑ i, c i * x i a * x i a = ∑ i, c i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hunit i, mul_one]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ∑ i, c i * x i a * x i a)
  rw [htr, Finset.card_univ, Fintype.card_fin] at hcs
  rw [hexp]
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (by positivity))

/-- **The degree-2 Gegenbauer polynomial is positive definite in dimension `d`.** -/
theorem isPDKernel_gegenbauer2 {d : ℕ} (hd : 2 ≤ d) :
    IsPDKernel (EuclideanSpace ℝ (Fin d)) fun s => (d * s ^ 2 - 1) / (d - 1) := by
  intro N x hx
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c => ?_⟩
  · ext i j
    simp [real_inner_comm]
  · simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply]
    have key : ∑ i, c i * ∑ j, (d * inner ℝ (x i) (x j) ^ 2 - 1) / (d - 1) * c j =
        (d * ∑ i, ∑ j, c i * c j * inner ℝ (x i) (x j) ^ 2 - (∑ i, c i) ^ 2) / (d - 1) := by
      rw [eq_div_iff hd1.ne', sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [key]
    exact div_nonneg (sub_nonneg.mpr (sum_mul_inner_sq_ge x hx c)) hd1.le

end Geodesy.Spherical
