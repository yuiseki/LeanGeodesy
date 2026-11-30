import LeanGeodesy.Spherical.GramCode
import LeanGeodesy.Spherical.Delsarte

/-!
# A common layer for PSD, SOS, LP and SDP certificates

The bounds in this directory share four kinds of certificate. Each is stated
once here, with an exact rational checker where the data is finite.

## PSD: `LDLᵀ` factorizations

`ldlOK Q L D`: `Q = L diag(D) Lᵀ` with `D ≥ 0`, checked in rational
arithmetic. `posSemidef_of_ldlOK`: the real matrix of `Q` is then positive
semidefinite. (`L` is not required to be triangular; any factorization of this
shape is a certificate.)

## SOS: sums of squares through a Gram matrix

`sos_nonneg`: if `p(x) = m(x)ᵀ Q m(x)` for a vector of functions `m` and a
positive semidefinite `Q`, then `p ≥ 0`. With an `LDLᵀ` certificate for `Q`
this is an exact SOS certificate (`sos_nonneg_of_ldlOK`).

## LP: weak duality and Farkas certificates

For `A x ≤ b` (componentwise) and `y ≥ 0` with `Aᵀ y = c`:
`c · x ≤ b · y` (`lp_weak_duality`); with `Aᵀ y = 0` and `b · y < 0` the system
has no solution (`lp_infeasible`). `lpDualOK` checks such a `y` in rational
arithmetic (`lpDualOK_sound`).

## SDP: weak duality

`trace_mul_nonneg`: `tr(S X) ≥ 0` for positive semidefinite `S`, `X` (from
Schur's product theorem). `sdp_weak_duality`: if `X ⪰ 0`, `tr(Aᵢ X) = bᵢ` and
`Σ yᵢ Aᵢ − C ⪰ 0`, then `tr(C X) ≤ b · y`.

## LP bounds for spherical codes (Delsarte), in every dimension

`PosSumKernel V g`: `Σᵢⱼ g(⟪xᵢ, xⱼ⟫) ≥ 0` for every finite family of unit
vectors (implied by positive definiteness, `IsPDKernel.posSum`).
`delsarte_general`: if `f = c₀ + g` with `c₀ > 0`, `g` a `PosSumKernel`, and
`f ≤ 0` on `[−1, s]`, then every code with threshold `s` has
`N c₀ ≤ f(1)`. This one theorem specializes to:

* the simplex bound (`f(t) = t − s`, `simplex_of_delsarte`);
* Rankin's `2d` bound for `s = 0` in dimension `d` (`f(t) = t² + t`, written
  with the degree-2 Gegenbauer polynomial, `twice_dim_of_delsarte`);
* the existing degree-4 Legendre bound on `S²` (`delsarte_bound` in
  `Delsarte.lean`): its Legendre polynomials are `PosSumKernel`s on `E3`
  (`posSum_legendre`), so `delsarte_bound_of_general` re-derives it from
  `delsarte_general`.
-/

namespace Geodesy.Spherical

open Matrix

/-! ## PSD certificates -/

/-- `Q = L diag(D) Lᵀ` with `D ≥ 0`, as a decidable rational condition. -/
def ldlOK {n : ℕ} (Q L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ D i) ∧ ∀ i j, Q i j = ∑ k, L i k * D k * L j k

instance {n : ℕ} (Q L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) : Decidable (ldlOK Q L D) :=
  @instDecidableAnd _ _ (Fintype.decidableForallFintype)
    (@Fintype.decidableForallFintype _ _ (fun _ => Fintype.decidableForallFintype) _)

/-- The real matrix of a rational one. -/
def qToR {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ := fun i j => Q i j

/-- **An `LDLᵀ` certificate proves positive semidefiniteness.** -/
theorem posSemidef_of_ldlOK {n : ℕ} {Q L : Matrix (Fin n) (Fin n) ℚ} {D : Fin n → ℚ}
    (h : ldlOK Q L D) : (qToR Q).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, qToR, h.2 i j, h.2 j i]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp only [star_trivial, dotProduct, mulVec, qToR, h.2, Rat.cast_sum, Rat.cast_mul]
    have e : ∀ i, v i * ∑ j, (∑ k, (L i k : ℝ) * D k * L j k) * v j =
        ∑ k, ∑ j, (D k : ℝ) * (L i k * v i) * (L j k * v j) := by
      intro i
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∀ k, (D k : ℝ) * (∑ i, (L i k : ℝ) * v i) ^ 2 =
        ∑ i, ∑ j, (D k : ℝ) * (L i k * v i) * (L j k * v j) := by
      intro k
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have : ∑ i, v i * ∑ j, (∑ k, (L i k : ℝ) * D k * L j k) * v j =
        ∑ k, (D k : ℝ) * (∑ i, (L i k : ℝ) * v i) ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
      simp_rw [e2]
    rw [this]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (by exact_mod_cast h.1 k) (sq_nonneg _)

/-! ## SOS certificates -/

/-- **A Gram-matrix SOS certificate proves nonnegativity.** -/
theorem sos_nonneg {α : Type*} {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (p : α → ℝ) (m : α → Fin n → ℝ) (hp : ∀ a, p a = m a ⬝ᵥ (Q *ᵥ m a)) (a : α) : 0 ≤ p a := by
  rw [hp a]
  simpa using hQ.dotProduct_mulVec_nonneg (m a)

/-- **An exact SOS certificate**: a rational Gram matrix with an `LDLᵀ`
certificate. -/
theorem sos_nonneg_of_ldlOK {α : Type*} {n : ℕ} {Q L : Matrix (Fin n) (Fin n) ℚ} {D : Fin n → ℚ}
    (h : ldlOK Q L D) (p : α → ℝ) (m : α → Fin n → ℝ)
    (hp : ∀ a, p a = m a ⬝ᵥ (qToR Q *ᵥ m a)) (a : α) : 0 ≤ p a :=
  sos_nonneg (posSemidef_of_ldlOK h) p m hp a

/-! ## LP certificates -/

/-- **LP weak duality.** -/
theorem lp_weak_duality {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, (A *ᵥ x) i ≤ b i) (y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hc : Aᵀ *ᵥ y = c) : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  have : c ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
    rw [← hc, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  rw [this]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx i) (hy i)

/-- **Farkas certificate of infeasibility.** -/
theorem lp_infeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (y : Fin m → ℝ)
    (hy : ∀ i, 0 ≤ y i) (h0 : Aᵀ *ᵥ y = 0) (hb : b ⬝ᵥ y < 0) : ¬ ∃ x, ∀ i, (A *ᵥ x) i ≤ b i := by
  rintro ⟨x, hx⟩
  have := lp_weak_duality A b 0 x hx y hy h0
  rw [zero_dotProduct] at this
  linarith

/-- A rational dual certificate: `y ≥ 0`, `Aᵀ y = c`, `b · y = β`. -/
def lpDualOK {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (y : Fin m → ℚ) (β : ℚ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, A i j * y i = c j) ∧ ∑ i, b i * y i = β

instance {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (y : Fin m → ℚ) (β : ℚ) : Decidable (lpDualOK A b c y β) := by
  unfold lpDualOK; infer_instance

/-- **Soundness of the rational LP checker**: every real `x` with `A x ≤ b`
has `c · x ≤ β`. -/
theorem lpDualOK_sound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {c : Fin n → ℚ}
    {y : Fin m → ℚ} {β : ℚ} (h : lpDualOK A b c y β) (x : Fin n → ℝ)
    (hx : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i) : ∑ j, (c j : ℝ) * x j ≤ β := by
  have hw := lp_weak_duality (fun i j => (A i j : ℝ)) (fun i => b i) (fun j => c j) x
    (fun i => by simpa [mulVec, dotProduct] using hx i) (fun i => y i)
    (fun i => by exact_mod_cast h.1 i)
    (by
      ext j
      show ∑ i, (A i j : ℝ) * y i = c j
      exact_mod_cast h.2.1 j)
  have hβ : ((β : ℚ) : ℝ) = ∑ i, (b i : ℝ) * y i := by
    rw [← h.2.2]; push_cast; rfl
  rw [hβ]
  simpa [dotProduct] using hw

/-! ## SDP certificates -/

/-- **`tr(S X) ≥ 0`** for positive semidefinite `S` and `X`. -/
theorem trace_mul_nonneg {n : ℕ} {S X : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hX : X.PosSemidef) : 0 ≤ (S * X).trace := by
  have h := posSemidef_sum_nonneg (hS.hadamard hX)
  have hXs : ∀ i j, X j i = X i j := fun i j => by
    have := congrFun (congrFun hX.isHermitian.eq i) j
    simpa using this
  convert h using 1
  simp only [trace, diag, mul_apply, hadamard_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hXs]

/-- **SDP weak duality.** -/
theorem sdp_weak_duality {n m : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b y : Fin m → ℝ) (hX : X.PosSemidef) (hA : ∀ i, (A i * X).trace = b i)
    (hS : (∑ i, y i • A i - C).PosSemidef) : (C * X).trace ≤ ∑ i, b i * y i := by
  have h := trace_mul_nonneg hS hX
  rw [sub_mul, trace_sub, Finset.sum_mul, trace_sum] at h
  simp only [smul_mul_assoc, trace_smul, hA, smul_eq_mul] at h
  have : ∑ i, b i * y i = ∑ i, y i * b i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  linarith

/-! ## LP bounds for spherical codes in every dimension -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- `Σᵢⱼ g(⟪xᵢ, xⱼ⟫) ≥ 0` for every finite family of unit vectors. -/
def PosSumKernel (g : ℝ → ℝ) : Prop :=
  ∀ (N : ℕ) (x : Fin N → V), (∀ i, ‖x i‖ = 1) → 0 ≤ ∑ i, ∑ j, g (inner ℝ (x i) (x j))

theorem IsPDKernel.posSum {g : ℝ → ℝ} (hg : IsPDKernel V g) : PosSumKernel V g :=
  fun N x hx => by simpa using posSemidef_sum_nonneg (hg N x hx)

theorem PosSumKernel.add {f g : ℝ → ℝ} (hf : PosSumKernel V f) (hg : PosSumKernel V g) :
    PosSumKernel V fun u => f u + g u := fun N x hx => by
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (hf N x hx) (hg N x hx)

theorem PosSumKernel.smul {g : ℝ → ℝ} (hg : PosSumKernel V g) {c : ℝ} (hc : 0 ≤ c) :
    PosSumKernel V fun u => c * g u := fun N x hx => by
  simp only [← Finset.mul_sum]
  exact mul_nonneg hc (hg N x hx)

/-- **The Delsarte LP bound, in every dimension and for every positive
kernel.** -/
theorem delsarte_general {g : ℝ → ℝ} (hg : PosSumKernel V g) {c₀ s : ℝ}
    (hf : ∀ u, -1 ≤ u → u ≤ s → c₀ + g u ≤ 0) {N : ℕ} {x : Fin N → V} (hx : IsCodeIn s x)
    (hN : 0 < N) : N * c₀ ≤ c₀ + g 1 := by
  classical
  let f : ℝ → ℝ := fun u => c₀ + g u
  have hsum : ∑ i, ∑ j, f (inner ℝ (x i) (x j)) =
      N ^ 2 * c₀ + ∑ i, ∑ j, g (inner ℝ (x i) (x j)) := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hrow : ∀ i, ∑ j, f (inner ℝ (x i) (x j)) ≤ f 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hx.1 i,
      one_pow]
    have : ∑ j ∈ Finset.univ.erase i, f (inner ℝ (x i) (x j)) ≤ 0 :=
      Finset.sum_nonpos fun j hj =>
        hf _ (inner_ge_neg_one (hx.1 i) (hx.1 j)) (hx.2 i j (Finset.ne_of_mem_erase hj).symm)
    linarith
  have hle : ∑ i, ∑ j, f (inner ℝ (x i) (x j)) ≤ N * f 1 := by
    calc _ ≤ ∑ _i : Fin N, f 1 := Finset.sum_le_sum fun i _ => hrow i
      _ = N * f 1 := by simp
  have hg0 := hg N x hx.1
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (N : ℝ) * (N * c₀) ≤ N * f 1 := by nlinarith
  exact le_of_mul_le_mul_left h2 hpos

/-- **The simplex bound is an LP bound** (`f(t) = t − s`). -/
theorem simplex_of_delsarte {s : ℝ} {N : ℕ} {x : Fin N → V} (hx : IsCodeIn s x) (hN : 0 < N) :
    N * (-s) ≤ 1 - s := by
  have := delsarte_general (g := id) (isPDKernel_id.posSum) (c₀ := -s)
    (fun u _ hu => by simp only [id]; linarith) hx hN
  simpa [sub_eq_neg_add] using this

/-- **Rankin's `2d` bound for `s = 0` is an LP bound**, with
`f(t) = t² + t = 1/d + ((d − 1)/d) G₂(t) + t`. -/
theorem twice_dim_of_delsarte {d : ℕ} (hd : 2 ≤ d) {N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsCodeIn 0 x) (hN : 0 < N) : N ≤ 2 * d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let g : ℝ → ℝ := fun u => ((d - 1) / d) * ((d * u ^ 2 - 1) / (d - 1)) + id u
  have hg : PosSumKernel (EuclideanSpace ℝ (Fin d)) g :=
    ((isPDKernel_gegenbauer2 hd).posSum.smul (div_nonneg hd1.le hd0.le)).add isPDKernel_id.posSum
  have hgu : ∀ u, 1 / (d : ℝ) + g u = u ^ 2 + u := fun u => by
    simp only [g, id]; field_simp; ring
  have := delsarte_general hg (c₀ := 1 / d) (fun u h1 h2 => by rw [hgu]; nlinarith) hx hN
  rw [hgu] at this
  have h : (N : ℝ) ≤ 2 * d := by
    have := (mul_le_mul_of_nonneg_left this hd0.le)
    field_simp at this
    linarith
  exact_mod_cast h

/-- The Legendre polynomials of `Delsarte.lean` are positive kernels on `E3`. -/
theorem posSum_legendre (k : Fin 5) : PosSumKernel E3 (legendreP k) := fun _ x hx =>
  sum_legendreP_nonneg (fun i => ⟨x i, hx i⟩) k

/-- **The degree-4 Legendre bound of `Delsarte.lean` from `delsarte_general`.** -/
theorem delsarte_bound_of_general {n : ℕ} {p : Fin n → UnitSphere} {s : ℝ} {c : Fin 5 → ℝ}
    (hp : IsSphericalCode p s) (hc0 : 0 < c 0) (hc : ∀ k : Fin 5, 0 ≤ c k)
    (hf : ∀ t : ℝ, -1 ≤ t → t ≤ s → legendreEval c t ≤ 0) (hn : 0 < n) :
    (n : ℝ) ≤ legendreEval c 1 / c 0 := by
  let g : ℝ → ℝ := fun u => c 1 * legendreP 1 u + c 2 * legendreP 2 u + c 3 * legendreP 3 u +
    c 4 * legendreP 4 u
  have hg : PosSumKernel E3 g :=
    ((((posSum_legendre 1).smul (hc 1)).add ((posSum_legendre 2).smul (hc 2))).add
      ((posSum_legendre 3).smul (hc 3))).add ((posSum_legendre 4).smul (hc 4))
  have hgu : ∀ u, c 0 + g u = legendreEval c u := fun u => by
    simp [g, legendreEval, Fin.sum_univ_five, legendreP]; ring
  have := delsarte_general hg (c₀ := c 0) (fun u h1 h2 => by rw [hgu]; exact hf u h1 h2)
    (x := fun i => (p i).1) ⟨fun i => (p i).2, hp⟩ hn
  rw [hgu] at this
  rw [le_div_iff₀ hc0]
  exact this

/-! ## Examples -/

/-- `[[2, −1], [−1, 1]] = L diag(2, 1/2) Lᵀ` with `L = [[1, 0], [−1/2, 1]]`. -/
example : ldlOK !![2, -1; -1, 1] !![1, 0; -1 / 2, 1] ![2, 1 / 2] := by decide +kernel

/-- An exact SOS certificate: `t² − 2 t + 2 = (1, t) Q (1, t)ᵀ ≥ 0`. -/
example (t : ℝ) : 0 ≤ t ^ 2 - 2 * t + 2 :=
  sos_nonneg_of_ldlOK (Q := !![2, -1; -1, 1]) (L := !![1, 0; -1 / 2, 1]) (D := ![2, 1 / 2])
    (by decide +kernel) (fun t : ℝ => t ^ 2 - 2 * t + 2) (fun t => ![1, t])
    (fun t => by simp [qToR, dotProduct, mulVec, Fin.sum_univ_two]; ring) t

/-- A rejected certificate: `[[1, 2], [2, 1]]` is not `L diag(1, 1) Lᵀ` for `L = I`. -/
example : ¬ ldlOK !![1, 2; 2, 1] !![1, 0; 0, 1] ![1, 1] := by decide +kernel

/-- LP dual certificate: `x₁ + x₂ ≤ 4`, `x₁ ≤ 3`, `x ≥ 0` give `x₁ + x₂ ≤ 4`. -/
example : lpDualOK !![1, 1; 1, 0; -1, 0; 0, -1] ![4, 3, 0, 0] ![1, 1] ![1, 0, 0, 0] 4 := by
  decide +kernel

end Geodesy.Spherical
