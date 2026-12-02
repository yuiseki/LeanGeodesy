# Submission & Verification Package: Unconditional Lower Bound $r(9) \ge 43.909^\circ$ for `spherical-covering-9`

**Status**: Complete, clean-room re-verified unconditional Lean 4 proof in `LeanGeodesy` (pinned commit `d4aae4c2e0113f964def61465efe305d35603568`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). Ready for human review and third-party attestation (e.g., Palomar registration) prior to any external PR to `daniel-munro/leaps-in-bounds`.

This package supersedes the earlier `43.9°` draft (`SPHERICAL_COVERING_9_LOWER_43P9_DRAFT.md`, retained for reference) by extracting the full rational precision of the exact threshold $r(9) \ge \arccos(67/93) \approx 43.9099976645^\circ$ via the zero-margin P1 generic bridge.

---

## 1. Pinned Proof Reference & Audited Theorems (P0.1)

- **Repository**: `https://github.com/yuiseki/LeanGeodesy`
- **Pinned commit SHA**: `d4aae4c2e0113f964def61465efe305d35603568` (branch `agy`)
- **Lean toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib revision**: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Official `leaps-in-bounds` snapshot checked**: `f488b0956f5f6a535a50137cb81ef171331169c0` (Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Submission route**: **External Library Attestation** (mirrors `certificates/tammes/tammes-18-upper-50p6542.yml`), because the proof module closure exceeds Leaps in Bounds' 500 kB in-repo limit and uses Lean/Mathlib `v4.35.0`.

### Audited Theorems & Exact External Types

1. **`Geodesy.Spherical.covering_nine_lower_arccos_67_93`** (`CoveringTriangulationBridge.lean`):
   ```lean
   ∀ {p : Fin 9 → UnitSphere} {r : ℝ}, IsCovering p r → Real.arccos (67 / 93) ≤ r
   ```
2. **`Geodesy.Spherical.arccos_67_div_93_gt_43_909_deg`** (`LeapsInBounds.lean`):
   ```lean
   (43909 / 1000 : ℝ) < (180 / Real.pi) * Real.arccos (67 / 93)
   ```
3. **`Geodesy.Spherical.leaps_sphericalCovering_lower_nine_43_909`** (`LeapsInBounds.lean`, matches `LowerBound 9 (43909 / 1000)` by `Iff.rfl`):
   ```lean
   ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
     ((∀ i, ‖x i‖ = 1) ∧
       ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 →
         ∃ i, InnerProductGeometry.angle (x i) y ≤ b * Real.pi / 180) →
     (43909 / 1000 : ℝ) ≤ b
   ```
4. **`Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_909`** (`LeapsInBounds.lean`, matches `RadicalLowerBound 9 [(43909, 1)] 1000` by `Iff.rfl`):
   ```lean
   ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
     ((∀ i, ‖x i‖ = 1) ∧
       ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 →
         ∃ i, InnerProductGeometry.angle (x i) y ≤ b * Real.pi / 180) →
     ((([(43909, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / (1000 : ℕ)) ≤ b
   ```

All four theorems depend **only** on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.

---

## 2. Clean-Room Independent Re-Verification (P0.2)

> [!NOTE]
> Clean-room self-reverification confirms reproducibility and soundness, but is **not** a third-party attestation. Third-party attestation (e.g., Palomar registration or independent Comparator audit) is still required before submitting to `leaps-in-bounds`.

### Reproduction Commands

```bash
git clone https://github.com/yuiseki/LeanGeodesy.git LeanGeodesy-verify-43p909
cd LeanGeodesy-verify-43p909
git checkout d4aae4c2e0113f964def61465efe305d35603568
lake exe cache get
lake build LeanGeodesy.Spherical.LeapsInBounds
```

### Verification Log (Clean-Room Clone)

```text
# Clean-room clone & build (2026-12-02)
PINNED_SHA=d4aae4c2e0113f964def61465efe305d35603568
lean-toolchain: leanprover/lean4:v4.35.0
mathlib: 56a005855ea17e0b0958f73ec801ae140b0a1679
lake build LeanGeodesy.Spherical.LeapsInBounds
  -> Build completed successfully (2931 jobs).

# Official Leaps in Bounds Spec Match (Iff.rfl)
lake env lean check_spec_match_43p909.lean
  -> exit 0 (LowerBound 9 (43909 / 1000) and RadicalLowerBound 9 [(43909, 1)] 1000
     both match by Iff.rfl)

# Kernel Replay & Direct-Deps Axiom Audit (replaying 1620 declarations over 4540 base modules)
AUDIT_PASSED: Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_909
  AXIOMS: [Classical.choice, Quot.sound, propext]
AUDIT_PASSED: Geodesy.Spherical.leaps_sphericalCovering_lower_nine_43_909
  AXIOMS: [propext, Classical.choice, Quot.sound]
AUDIT_PASSED: Geodesy.Spherical.covering_nine_lower_arccos_67_93
  AXIOMS: [Classical.choice, Quot.sound, propext]
AUDIT_PASSED: Geodesy.Spherical.arccos_67_div_93_gt_43_909_deg
  AXIOMS: [propext, Classical.choice, Quot.sound]

# Negative Tests
1. False statement (`1 = 2 := rfl`): rejected by Lean kernel (exit 1)
2. Disallowed custom axiom (`axiom bogusAxiom : False`): rejected by kernel_audit
   (`uncaught exception: DISALLOWED_AXIOMS: [bogusAxiom]`, exit 1)
```

---

## 3. Formal Leaps in Bounds Certificate YAML Draft (P0.3)

> [!IMPORTANT]
> Hold for human review. Do **not** submit externally until a third-party attestation is obtained and replaces the placeholder `attestation:` block below.

Target filename: `certificates/spherical-covering/spherical-covering-9-lower-43p909.yml`

```yaml
constant: spherical-covering-9
bound: lower
value: '43.909'
kind: lean
lean:
  url: https://github.com/yuiseki/LeanGeodesy/blob/d4aae4c2e0113f964def61465efe305d35603568/LeanGeodesy/Spherical/LeapsInBounds.lean
  theorem: Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_909
# --- Replace the placeholder attestation block below with a verified third-party
# --- attestation (e.g., Palomar registration or independent Comparator audit) before PR ---
attestation:
  by: PENDING_THIRD_PARTY_ATTESTATION
  checker: PENDING_CHECKER_URL_AT_FULL_COMMIT_SHA
  command: PENDING_VERIFIER_COMMAND
  notes: >-
    Self-reverification in a clean clone (Lean v4.35.0, Mathlib 56a00585, kernel replay +
    Iff.rfl spec match) passed, but self-reverification is not a third-party attestation.
    Obtain Palomar registration or an independent Comparator audit before submission.
submitted_by: yuiseki
date: 2026-12-02
notes: >-
  Proved in Lean 4 (v4.35.0 / Mathlib v4.35.0) by an AI agent (Antigravity) directed by
  yuiseki. The theorem `Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_909`
  states `RadicalLowerBound 9 [(43909, 1)] 1000` (i.e. `r(9) >= 43909/1000 = 43.909`
  degrees) with `Covers`, `LowerBound`, and `LeapsInBounds.radical` fully unfolded into
  Mathlib's `EuclideanSpace ℝ (Fin 3)`, `norm`, `Real.sqrt`, and
  `InnerProductGeometry.angle`, matching
  `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(43909, 1)] 1000` by `Iff.rfl`.
  First establishes `r(9) >= arccos(67/93) ≈ 43.909998°` (`covering_nine_lower_arccos_67_93`)
  via general-position perturbation, 3D convex-hull Delaunay triangulation, two rational
  affine area-angle upper bounds at `q0 = 13/80`, and vertex-degree integrality (`F = 14`,
  `sum d(v) = 42`, secant through `d = 4` and `d = 5`), then proves
  `43.909° < (180/π) * arccos(67/93)` via 6th-order cosine Taylor lower bound and
  `Real.pi_lt_d6`. Uses only `[propext, Classical.choice, Quot.sound]` (no `sorry`, no
  `native_decide`). Exceeds the 500 kB in-repo size limit and uses Lean v4.35.0, hence
  external attestation. Strictly improves L. Fejes Tóth (1943) (~43.6164°) and the Voronoi
  integer-k-gon bound (~43.8003°).
```

---

## 4. Mathematical Proof Summary (English)

**Theorem.** *If $x_1, \dots, x_9 \in S^2 \subset \mathbb{R}^3$ are unit vectors such that every $y \in S^2$ satisfies $\angle(x_i, y) \le b \cdot \pi / 180$ for some $i$, then $b \ge 43.909$.*

1. **Zero-margin transfer to `R₀ = arccos(67/93)` (`CoveringTriangulationBridge.lean`).**
   Suppose for contradiction that some 9-point configuration $p_1, \dots, p_9 \in S^2$ covers $S^2$ with angular radius $r < R_0 := \arccos(67/93) < \pi/2$. Taking $\delta := (R_0 - r)/2 > 0$, sequential perturbation on $S^2$ (`exists_generalPosition_covering_lt`) yields a general-position 9-point covering $q$ with radius $r' = r + \delta < R_0 < \pi/2$, whose convex hull $K$ contains $\overline{B}(0, \cos r')$ (hence $0 \in \operatorname{interior}(K)$).
2. **Convex-hull Delaunay triangulation and analytic-geometric bridge.**
   The canonical triangular facets of $K$ radially project to pairwise-disjoint open spherical triangles covering $S^2$ outside a measure-zero union of edge great circles (`ConvexHullTriangulation.lean`), with actual spherical surface measure summing to $4\pi$, vertex interior angles summing to $2\pi$ (`VertexAngleSum.lean`), face count $F = 2\cdot 9 - 4 = 14$ derived algebraically from Girard's theorem, and circumradius parameters $0 < q_f \le (1 - \cos R_0)/(1 + \cos R_0) = 13/80$.
3. **Two rational affine upper bounds and vertex-degree integrality (`IntegerDegreeBound.lean`).**
   At $q_0 = 13/80$, every inscribed triangle (circumcenter inside, on an edge, or outside) satisfies $\operatorname{Area}(T) \le \frac{353}{500} + \frac{4}{25}\alpha$ and $\operatorname{Area}(T) \le \frac{303}{200} - \frac{41}{100}\alpha$. Summing over the $d(v) \in \mathbb{N}$ faces incident to each vertex $v$ ($\sum d(v) = 42$) and bounding the concave minimum on $\mathbb{Z}$ by its secant through $d = 4$ and $d = 5$ gives $12\pi \le 42 c_{\mathrm{sec}} + 9 e_{\mathrm{sec}} < 12\pi$, a contradiction. Hence $r \ge \arccos(67/93)$ (`covering_nine_lower_arccos_67_93`).
4. **Degree conversion (`LeapsInBounds.lean`).**
   Using `1 - u^2/2 + u^4/24 - u^6/720 ≤ cos u` (`one_sub_sq_add_pow4_sub_pow6_le_cos`) and `Real.pi_lt_d6` (`π < 3.141593`), we prove `cos(43.909 * π / 180) > 67/93`, hence `43.909 < (180/π) * arccos(67/93)` (`arccos_67_div_93_gt_43_909_deg`), yielding `b ≥ 43909 / 1000 = 43.909`. $\square$

### Novelty Caveats
- Strictly beats L. Fejes Tóth (1943) ($\approx 43.6164^\circ$), Leaps in Bounds' registered lower bound ($\approx 43.6164^\circ$), and the Voronoi integer-$k$-gon bound ($\approx 43.8003^\circ$).
- Does not unconditionally claim to beat every unread paper in the literature, as the body of Wimmer (2017) is paywalled and G. Fejes Tóth (1969) was not read in primary form.

---

## 5. Draft English PR Title & Body (For Human Review Only)

**Draft PR Title:**
`Add Lean 4 lower bound r(9) >= 43.909 for spherical-covering-9`

**Draft PR Body:**
```markdown
This PR adds a machine-checked Lean 4 lower bound for `spherical-covering-9`:

- **Constant**: `spherical-covering-9`
- **Bound**: `lower`, `43.909` (`RadicalLowerBound 9 [(43909, 1)] 1000`)
- **Previous registered lower bound**: `≈ 43.6164083650°` (L. Fejes Tóth, 1943)
- **Theorem**: `Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_909` in `LeanGeodesy` at commit `d4aae4c2e0113f964def61465efe305d35603568`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`)

The theorem proves `r(9) >= arccos(67/93) ≈ 43.909998°` via a generic spherical covering-to-triangulation bridge, two rational affine area-angle upper bounds at `q = 13/80`, and vertex-degree integrality (`F = 14`, `sum d(v) = 42`, secant through `d = 4` and `d = 5`), followed by a 6th-order Taylor cosine degree conversion to `43.909°`. It matches `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(43909, 1)] 1000` by `Iff.rfl`.

[INSERT PALOMAR / THIRD-PARTY COMPARATOR ATTESTATION LINK AFTER INDEPENDENT CHECK]

*Formalized with AI assistance (Antigravity), directed and reviewed by yuiseki.*
```
