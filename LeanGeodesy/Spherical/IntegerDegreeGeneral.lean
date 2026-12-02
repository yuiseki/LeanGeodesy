import LeanGeodesy.Spherical.CoveringTriangulationBridge

/-!
# General Integer-Degree Secant Contradiction for Arbitrary `N` (P3.2, P3.3)

This module generalizes the `N = 9` integer-degree contradiction from `IntegerDegreeBound.lean`
to arbitrary `N ≥ 2` and arbitrary floor degree `k : ℕ`:

- `integer_degree_secant_le`: For any `k : ℕ` and affine parameters `a₁, b₁, a₂, b₂ : ℝ`,
  the piecewise-linear vertex-area bound `min (a₁ * d + 2π * b₁) (a₂ * d + 2π * b₂)` is
  bounded above for every integer `d : ℕ` by the secant through `k` and `k + 1` whenever
  `a₁ ≤ cSec ≤ a₂`.
- `no_triangulation_of_two_affine_bounds`: If every inscribed spherical triangle of parameter
  `q ∈ (0, qMax]` satisfies two affine area-angle upper bounds `(a₁, b₁)` and `(a₂, b₂)` and
  `(6 * N - 12) * cSec + N * eSec < 12 * π`, then no `SphericalInscribedTriangulation N qMax`
  exists.
- `covering_lower_arccos_of_two_affine_bounds`: Connects `no_triangulation_of_two_affine_bounds`
  directly to the P1 generic bridge (`covering_lower_arccos_of_no_triangulation`), yielding
  unconditional lower bounds `arccos ((1 - qMax) / (1 + qMax)) ≤ r` for arbitrary `N`.
-/

namespace Geodesy.Spherical

open Real

/-- P3.2: General integer-degree secant upper bound.
For any integer `d : ℕ` and any threshold `k : ℕ`, let
`L₁ d = a₁ * d + 2π b₁`, `L₂ d = a₂ * d + 2π b₂`,
`cSec = L₁ (k + 1) - L₂ k`, and `eSec = (k + 1) * L₂ k - k * L₁ (k + 1)`.
Whenever `a₁ ≤ cSec ≤ a₂`, every integer `d : ℕ` satisfies
`min (L₁ d) (L₂ d) ≤ cSec * d + eSec`. -/
theorem integer_degree_secant_le (k d : ℕ) {a₁ b₁ a₂ b₂ : ℝ}
    (hc1 : a₁ ≤ (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂))
    (hc2 : (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂) ≤ a₂) :
    let cSec := (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂)
    let eSec := ((k : ℝ) + 1) * (a₂ * (k : ℝ) + 2 * Real.pi * b₂) -
      (k : ℝ) * (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁)
    min (a₁ * (d : ℝ) + 2 * Real.pi * b₁) (a₂ * (d : ℝ) + 2 * Real.pi * b₂) ≤
      cSec * (d : ℝ) + eSec := by
  intro cSec eSec
  by_cases hdk : d ≤ k
  · have hdk' : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
    refine le_trans (min_le_right _ _) ?_
    have hdiff : cSec * (d : ℝ) + eSec - (a₂ * (d : ℝ) + 2 * Real.pi * b₂) =
        (a₂ - cSec) * ((k : ℝ) - (d : ℝ)) := by
      dsimp [cSec, eSec]; ring
    have hnn : 0 ≤ (a₂ - cSec) * ((k : ℝ) - (d : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have hkd : k + 1 ≤ d := by omega
    have hkd' : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkd
    refine le_trans (min_le_left _ _) ?_
    have hdiff : cSec * (d : ℝ) + eSec - (a₁ * (d : ℝ) + 2 * Real.pi * b₁) =
        (cSec - a₁) * ((d : ℝ) - ((k : ℝ) + 1)) := by
      dsimp [cSec, eSec]; ring
    have hnn : 0 ≤ (cSec - a₁) * ((d : ℝ) - ((k : ℝ) + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- P3.3: General combinatorial-analytic contradiction theorem for arbitrary `N ≥ 2`.
If every inscribed spherical triangle of circumradius parameter `q ∈ (0, qMax]` satisfies
two affine area-angle upper bounds `(a₁, b₁)` and `(a₂, b₂)`, and the integer-degree secant
at `(k, k + 1)` satisfies `(6N - 12) cSec + N eSec < 12π`, then no
`SphericalInscribedTriangulation N qMax` exists. -/
theorem no_triangulation_of_two_affine_bounds {N k : ℕ} {qMax a₁ b₁ a₂ b₂ : ℝ}
    (hN : 2 ≤ N)
    (hbound1 : ∀ (q t₁ t₂ t₃ : ℝ), 0 < q → q ≤ qMax → 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
      t₁ + t₂ + t₃ = 2 * Real.pi →
      isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
        a₁ + b₁ * (signedBaseAngle q t₁ + signedBaseAngle q t₃))
    (hbound2 : ∀ (q t₁ t₂ t₃ : ℝ), 0 < q → q ≤ qMax → 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
      t₁ + t₂ + t₃ = 2 * Real.pi →
      isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
        a₂ + b₂ * (signedBaseAngle q t₁ + signedBaseAngle q t₃))
    (hc1 : a₁ ≤ (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂))
    (hc2 : (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂) ≤ a₂)
    (hstrict :
      let cSec := (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂)
      let eSec := ((k : ℝ) + 1) * (a₂ * (k : ℝ) + 2 * Real.pi * b₂) -
        (k : ℝ) * (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁)
      (6 * (N : ℝ) - 12) * cSec + (N : ℝ) * eSec < 12 * Real.pi)
    (T : SphericalInscribedTriangulation N qMax) : False := by
  let area : Fin T.F → ℝ := fun f =>
    isoscelesAreaFunction (T.qFace f) (T.tFace f 0) +
    isoscelesAreaFunction (T.qFace f) (T.tFace f 1) +
    isoscelesAreaFunction (T.qFace f) (T.tFace f 2)
  let ang : Fin T.F → Fin 3 → ℝ := fun f j =>
    signedBaseAngle (T.qFace f) (T.tFace f ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
    signedBaseAngle (T.qFace f) (T.tFace f ⟨(j.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
  have hL1 : ∀ (f : Fin T.F) (j : Fin 3), area f ≤ a₁ + b₁ * ang f j := by
    intro f j
    have hq0 := T.hq_pos f
    have hq := T.hq_le f
    have h0 := T.ht_nonneg f 0
    have h1 := T.ht_nonneg f 1
    have h2 := T.ht_nonneg f 2
    have hsum := T.ht_sum f
    fin_cases j
    · dsimp [area, ang]
      have h := hbound1 (T.qFace f) (T.tFace f 1) (T.tFace f 0) (T.tFace f 2)
        hq0 hq h1 h0 h2 (by linarith)
      linarith
    · dsimp [area, ang]
      have h := hbound1 (T.qFace f) (T.tFace f 2) (T.tFace f 1) (T.tFace f 0)
        hq0 hq h2 h1 h0 (by linarith)
      linarith
    · dsimp [area, ang]
      have h := hbound1 (T.qFace f) (T.tFace f 0) (T.tFace f 2) (T.tFace f 1)
        hq0 hq h0 h2 h1 (by linarith)
      linarith
  have hL2 : ∀ (f : Fin T.F) (j : Fin 3), area f ≤ a₂ + b₂ * ang f j := by
    intro f j
    have hq0 := T.hq_pos f
    have hq := T.hq_le f
    have h0 := T.ht_nonneg f 0
    have h1 := T.ht_nonneg f 1
    have h2 := T.ht_nonneg f 2
    have hsum := T.ht_sum f
    fin_cases j
    · dsimp [area, ang]
      have h := hbound2 (T.qFace f) (T.tFace f 1) (T.tFace f 0) (T.tFace f 2)
        hq0 hq h1 h0 h2 (by linarith)
      linarith
    · dsimp [area, ang]
      have h := hbound2 (T.qFace f) (T.tFace f 2) (T.tFace f 1) (T.tFace f 0)
        hq0 hq h2 h1 h0 (by linarith)
      linarith
    · dsimp [area, ang]
      have h := hbound2 (T.qFace f) (T.tFace f 0) (T.tFace f 2) (T.tFace f 1)
        hq0 hq h0 h2 h1 (by linarith)
      linarith
  let deg : Fin N → ℕ := fun v =>
    ∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then 1 else 0
  have hdeg_sum : (∑ v : Fin N, (deg v : ℝ)) = 6 * (N : ℝ) - 12 := by
    have h1 : ∑ v : Fin N, deg v = ∑ f : Fin T.F, ∑ j : Fin 3, (1 : ℕ) := by
      dsimp [deg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    have h2 : ∑ v : Fin N, deg v = 3 * T.F := by
      rw [h1]
      simp [Finset.sum_const, Finset.card_univ, mul_comm]
    have h3 : (∑ v : Fin N, (deg v : ℝ)) = (3 * T.F : ℕ) := by
      exact_mod_cast h2
    rw [h3, T.hF]
    have h4 : 4 ≤ 2 * N := by omega
    have hcast : ((3 * (2 * N - 4) : ℕ) : ℝ) = 3 * ((2 * N : ℕ) - (4 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub h4]; norm_num
    rw [hcast, Nat.cast_mul]; norm_num; ring
  let cSec : ℝ := (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂)
  let eSec : ℝ := ((k : ℝ) + 1) * (a₂ * (k : ℝ) + 2 * Real.pi * b₂) -
    (k : ℝ) * (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁)
  have hvertex : ∀ v : Fin N,
      (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0) ≤
        cSec * (deg v : ℝ) + eSec := by
    intro v
    have hdeg_real : (deg v : ℝ) =
        ∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then (1 : ℝ) else 0 := by
      dsimp [deg]
      push_cast
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> norm_num
    have hv1 : (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0) ≤
        a₁ * (deg v : ℝ) + 2 * Real.pi * b₁ := by
      calc (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0)
          ≤ ∑ f : Fin T.F, ∑ j : Fin 3,
              if T.verts f j = v then (a₁ + b₁ * ang f j) else 0 := by
            refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · exact hL1 f j
            · exact le_rfl
        _ = a₁ * (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then (1 : ℝ) else 0) +
            b₁ * (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then ang f j else 0) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        _ = a₁ * (deg v : ℝ) + 2 * Real.pi * b₁ := by
            rw [← hdeg_real, T.hangle_sum v]; ring
    have hv2 : (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0) ≤
        a₂ * (deg v : ℝ) + 2 * Real.pi * b₂ := by
      calc (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0)
          ≤ ∑ f : Fin T.F, ∑ j : Fin 3,
              if T.verts f j = v then (a₂ + b₂ * ang f j) else 0 := by
            refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · exact hL2 f j
            · exact le_rfl
        _ = a₂ * (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then (1 : ℝ) else 0) +
            b₂ * (∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then ang f j else 0) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        _ = a₂ * (deg v : ℝ) + 2 * Real.pi * b₂ := by
            rw [← hdeg_real, T.hangle_sum v]; ring
    exact le_trans (le_min hv1 hv2) (integer_degree_secant_le k (deg v) hc1 hc2)
  have htotal_le :
      (∑ v : Fin N, ∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0) ≤
        cSec * (∑ v : Fin N, (deg v : ℝ)) + (N : ℝ) * eSec := by
    calc (∑ v : Fin N, ∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0)
        ≤ ∑ v : Fin N, (cSec * (deg v : ℝ) + eSec) := Finset.sum_le_sum fun v _ => hvertex v
      _ = cSec * (∑ v : Fin N, (deg v : ℝ)) + (N : ℝ) * eSec := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hlhs :
      (∑ v : Fin N, ∑ f : Fin T.F, ∑ j : Fin 3, if T.verts f j = v then area f else 0) =
        12 * Real.pi := by
    rw [Finset.sum_comm]
    have h1 : ∀ f : Fin T.F,
        (∑ v : Fin N, ∑ j : Fin 3, if T.verts f j = v then area f else 0) = 3 * area f := by
      intro f
      rw [Finset.sum_comm]
      have h2 : ∀ j : Fin 3, (∑ v : Fin N, if T.verts f j = v then area f else 0) = area f := by
        intro j; simp
      simp [h2, Finset.sum_const, Finset.card_univ]
    simp_rw [h1]
    rw [← Finset.mul_sum, T.harea_sum]
    ring
  rw [hlhs, hdeg_sum] at htotal_le
  dsimp [cSec, eSec] at htotal_le hstrict
  linarith

/-- P3.3 + P1: End-to-end unconditional lower bound transfer for arbitrary `N ≥ 2` from any
two affine area-angle upper bounds and strict integer-degree secant margin. -/
theorem covering_lower_arccos_of_two_affine_bounds {N k : ℕ} {qMax a₁ b₁ a₂ b₂ : ℝ}
    (hN : 2 ≤ N) (hq0 : 0 < qMax) (hq1 : qMax < 1)
    (hbound1 : ∀ (q t₁ t₂ t₃ : ℝ), 0 < q → q ≤ qMax → 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
      t₁ + t₂ + t₃ = 2 * Real.pi →
      isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
        a₁ + b₁ * (signedBaseAngle q t₁ + signedBaseAngle q t₃))
    (hbound2 : ∀ (q t₁ t₂ t₃ : ℝ), 0 < q → q ≤ qMax → 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
      t₁ + t₂ + t₃ = 2 * Real.pi →
      isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
        a₂ + b₂ * (signedBaseAngle q t₁ + signedBaseAngle q t₃))
    (hc1 : a₁ ≤ (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂))
    (hc2 : (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂) ≤ a₂)
    (hstrict :
      let cSec := (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁) - (a₂ * (k : ℝ) + 2 * Real.pi * b₂)
      let eSec := ((k : ℝ) + 1) * (a₂ * (k : ℝ) + 2 * Real.pi * b₂) -
        (k : ℝ) * (a₁ * ((k : ℝ) + 1) + 2 * Real.pi * b₁)
      (6 * (N : ℝ) - 12) * cSec + (N : ℝ) * eSec < 12 * Real.pi)
    {p : Fin N → UnitSphere} {r : ℝ} (hcov : IsCovering p r) :
    Real.arccos ((1 - qMax) / (1 + qMax)) ≤ r :=
  covering_lower_arccos_of_no_triangulation hq0 hq1
    (no_triangulation_of_two_affine_bounds hN hbound1 hbound2 hc1 hc2 hstrict) hcov

end Geodesy.Spherical
