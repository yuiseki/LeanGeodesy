# Submission & Verification Package: Unconditional Lower Bound $r(9) \ge 43.9^\circ$ for `spherical-covering-9`

**Status**: Complete, clean-room re-verified unconditional Lean 4 proof in `LeanGeodesy` (pinned commit `e118f47e76c700c071c8d03f3a60a8a14d22f72e`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). Ready for human review and third-party attestation (e.g., Palomar registration) prior to any external PR to `daniel-munro/leaps-in-bounds`.

---

## 1. Pinned Proof Reference & Dependency Audit (P0.1, P0.4)

- **Repository**: `https://github.com/yuiseki/LeanGeodesy`
- **Pinned commit SHA**: `e118f47e76c700c071c8d03f3a60a8a14d22f72e` (branch `agy`)
- **Lean toolchain**: `leanprover/lean4:v4.35.0`
- **Mathlib revision**: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Official `leaps-in-bounds` snapshot checked**: `f488b0956f5f6a535a50137cb81ef171331169c0` (Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Proof module closure size**: ~507.6 kB across 19 modules in `LeanGeodesy/Spherical/` (exceeds Leaps in Bounds' 500 kB in-repo limit).
- **Selected submission route (P0.4)**: **Route A — External Library Attestation** (matching `certificates/tammes/tammes-18-upper-50p6542.yml` and `certificates/README.md` §"lean" & §"Attestations"), because the proof exceeds the 500 kB in-repo size limit and is built on `LeanGeodesy` (`v4.35.0`) rather than `leaps-in-bounds/formal` (`v4.36.0`).

### Exact External Theorems & Definitional Match (`Iff.rfl`) (P0.3)

In `LeanGeodesy/Spherical/LeapsInBounds.lean` at commit `e118f47e76c700c071c8d03f3a60a8a14d22f72e`:

1. **`Geodesy.Spherical.leaps_sphericalCovering_lower_nine_43_9`** (matches `LeapsInBounds.SphericalCovering.LowerBound 9 (439 / 10)` by `Iff.rfl`):
   ```lean
   ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
     ((∀ i, ‖x i‖ = 1) ∧
       ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 →
         ∃ i, InnerProductGeometry.angle (x i) y ≤ b * Real.pi / 180) →
     (439 / 10 : ℝ) ≤ b
   ```
2. **`Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_9`** (matches `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(439, 1)] 10` by `Iff.rfl`, with `LeapsInBounds.radical` also unfolded into Mathlib):
   ```lean
   ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
     ((∀ i, ‖x i‖ = 1) ∧
       ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 →
         ∃ i, InnerProductGeometry.angle (x i) y ≤ b * Real.pi / 180) →
     ((([(439, 1)] : List (ℤ × ℕ)).map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / (10 : ℕ)) ≤ b
   ```

All 10 audited theorems (`leaps_sphericalCovering_radicalLower_nine_43_9`, `leaps_sphericalCovering_lower_nine_43_9`, `covering_nine_lower_43_9`, `no_generalPosition_covering_nine_lt_arccos`, `no_triangulation_nine_of_q_le`, `exists_inscribed_central_angles`, `exists_generalPosition_covering_nine_lt_arccos`, `sum_surfaceAreaMeasure_facets_eq_four_pi`, `sum_vertexInteriorAngle_eq_two_pi`, `face_count_eq_two_mul_sub_four`) depend **only** on the standard three axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.

---

## 2. Clean-Room Independent Re-Verification Procedure (P0.2)

> [!NOTE]
> Self-reverification in a clean environment confirms reproducibility and soundness, but is **not** a third-party attestation. Before opening a PR to `leaps-in-bounds`, an independent third party (or Palomar's Comparator + Lean kernel + NanoDa workflow) must attest the pinned commit.

### Reproduction Commands

```bash
git clone https://github.com/yuiseki/LeanGeodesy.git LeanGeodesy-verify
cd LeanGeodesy-verify
git checkout e118f47e76c700c071c8d03f3a60a8a14d22f72e
lake exe cache get
lake build LeanGeodesy.Spherical.LeapsInBounds
```

In our clean-room verification (`/home/yuiseki/Workspaces/tmp/leaps-in-bounds-p0/clean-verify/`), we verified from a fresh clone at `e118f47e76c700c071c8d03f3a60a8a14d22f72e` (`2930` build jobs, exit 0):
- **Exact `Iff.rfl` match** (`check_spec_match.lean` -> `SPEC_MATCH_OK`) against verbatim copies of `LeapsInBounds.radical`, `LeapsInBounds.SphericalCovering.Covers`, `LowerBound 9 (439 / 10)`, and `RadicalLowerBound 9 [(439, 1)] 10`.
- **Lean kernel replay** (`kernel_audit.lean` -> `KERNEL_REPLAY_OK: replayed 1582 declarations on top of 4540 base modules`, `AUDIT_PASSED` for both `leaps_sphericalCovering_lower_nine_43_9` and `leaps_sphericalCovering_radicalLower_nine_43_9`), confirming only `[Classical.choice, Quot.sound, propext]` via direct constant-graph traversal (modeled on `leaps-in-bounds/scripts/check_lean.lean`).
- **Negative tests**: verified that a deliberately false theorem (`(1 : ℕ) = 2`) is rejected by `lake env lean` and that a custom-axiom theorem (`bogusAxiom`) is rejected by `kernel_audit.lean` with `DISALLOWED_AXIOMS: [bogusAxiom]`.

---

## 3. Formal Leaps in Bounds Certificate YAML Draft (P0.5)

> [!IMPORTANT]
> Hold for human review. Do **not** submit externally until a third-party attestation (e.g., Palomar registration) is obtained and filled into the `attestation:` block below.

Target filename: `certificates/spherical-covering/spherical-covering-9-lower-43p9.yml`

```yaml
constant: spherical-covering-9
bound: lower
value: '43.9'
kind: lean
lean:
  url: https://github.com/yuiseki/LeanGeodesy/blob/e118f47e76c700c071c8d03f3a60a8a14d22f72e/LeanGeodesy/Spherical/LeapsInBounds.lean
  theorem: Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_9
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
  yuiseki. The theorem `Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_9`
  states `RadicalLowerBound 9 [(439, 1)] 10` (i.e. `r(9) >= 439/10 = 43.9` degrees) with
  `Covers`, `LowerBound`, and `LeapsInBounds.radical` fully unfolded into Mathlib's
  `EuclideanSpace ℝ (Fin 3)`, `norm`, `Real.sqrt`, and `InnerProductGeometry.angle`, so it
  matches `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(439, 1)] 10` by `Iff.rfl`.
  The proof establishes an analytic contradiction for any 9-vertex inscribed spherical
  triangulation of circumradius parameter `q <= 13/80` (`cos R0 = 67/93`, `R0 ≈ 43.910°`)
  using two rational affine area-angle upper bounds and vertex-degree integrality
  (`F = 14`, `sum d(v) = 42`, secant through `d = 4` and `d = 5`), then transfers this to
  arbitrary 9-point coverings of radius `<= 43.9°` via general-position perturbation,
  3D convex-hull facet triangulation, and spherical surface-area / tangent-circle angle sums.
  Uses only `[propext, Classical.choice, Quot.sound]` (no `sorry`, no `native_decide`).
  Exceeds the 500 kB in-repo size limit (~508 kB closure) and uses Lean v4.35.0, hence
  external attestation. Strictly improves L. Fejes Tóth (1943), ~43.6164°.
```

---

## 4. Mathematical Proof Summary (English, Audited for P0.6)

**Theorem (`leaps_sphericalCovering_lower_nine_43_9` / `leaps_sphericalCovering_radicalLower_nine_43_9`).**
*Let $x_1, \dots, x_9 \in S^2 \subset \mathbb{R}^3$ be unit vectors such that every unit vector $y \in S^2$ satisfies $\angle(x_i, y) \le b \cdot \pi / 180$ for some $i$. Then $b \ge 439/10 = 43.9$.*

**Proof outline:**

1. **Perturbation of arbitrary configurations into general position (`GeneralPositionReduction.lean`).**
   Suppose for contradiction that some 9-point configuration $p_1, \dots, p_9 \in S^2$ (allowing coincident vertices, coplanar quadruples, or non-triangular convex-hull facets) covers $S^2$ with angular radius $r = b \cdot \pi / 180 \le 43.9^\circ$. We distinguish the final degree bound $43.9^\circ$ from the analytic contradiction threshold $R_0 := \arccos(67/93) \approx 43.909998^\circ$ (`arccos_67_div_93_gt_43_9_deg`). Because $r < R_0$, the margin $\delta := (R_0 - r)/2$ is strictly positive. Since the forbidden loci on $S^2$ (points equal to an existing vertex, great circles spanned by two vertices, and planes spanned by three vertices) have empty interior, we can sequentially perturb each $p_i$ on $S^2$ by geodesic distance strictly less than $\delta$ (`exists_generalPosition_perturb`) to obtain a 9-point configuration $q_1, \dots, q_9 \in S^2$ in **general position** (pairwise distinct, no 3 coplanar with the origin, no 4 coplanar in $\mathbb{R}^3$). By the triangle inequality (`isCovering_perturb`), $q$ covers $S^2$ with angular radius $r' := r + \delta < R_0 < \pi/2$. Consequently, the closed ball $\overline{B}(0, \cos r')$ is contained in the convex hull $K := \operatorname{conv}\{q_1, \dots, q_9\}$ (`closedBall_subset_convexHull_of_acute_covering`), which in particular implies $0 \in \operatorname{interior}(K)$ (note: only the origin is claimed to lie in $\operatorname{interior}(K)$, while $\overline{B}(0, \cos r') \subseteq K$).

2. **Convex-hull facet triangulation and actual spherical surface area (`ConvexHullTriangulation.lean`).**
   Every facet $f$ of $K$ is a nondegenerate triangle $(q_i, q_j, q_k)$ with canonical orientation $i < j$, $i < k$, $\langle q_i, q_j \times q_k \rangle > 0$, outward unit normal $u_f \in S^2$, and support height $h_f = \langle u_f, q_i \rangle$. By `cos_le_of_supportPlane`, every facet satisfies $\cos r' \le h_f < 1$, so its circumradius parameter satisfies
   $$0 < q_f := \frac{1 - h_f}{1 + h_f} \le \frac{1 - 67/93}{1 + 67/93} = \frac{13}{80}.$$
   Radially projecting each facet to $S^2$ produces open spherical triangles (`openVertexSphericalTriangle`) that are pairwise disjoint (`facet_unique_of_common_open_point`) and cover $S^2$ outside the finite union of edge great circles (`exists_facet_mem_openVertexSphericalTriangle`), which has surface measure zero. By finite additivity of the actual spherical surface measure `surfaceAreaMeasure`,
   $$\sum_f \operatorname{Area}_{\mathrm{meas}}(T_f) = 4\pi \qquad (\text{`sum\_surfaceAreaMeasure\_facets\_eq\_four\_pi`}).$$

3. **Vertex interior angle sums (`VertexAngleSum.lean`).**
   Fix any vertex $v \in \{1, \dots, 9\}$ and a right-handed orthonormal tangent frame $(e_1, e_2)$ at $q_v$. Each incident facet $f$ defines an open angular sector in $[0, 2\pi)$ whose 1D Lebesgue measure equals the geometric interior angle $\alpha_{f,v}$ at $q_v$. Perturbing $q_v$ along $\operatorname{normalize}(q_v + \varepsilon (\cos\theta\, e_1 + \sin\theta\, e_2))$ as $\varepsilon \to 0^+$ and applying pigeonhole over the finite set of facets shows that these sectors are pairwise disjoint and cover $[0, 2\pi)$ outside finitely many edge-direction angles, yielding $\sum_{f \ni v} \alpha_{f,v} = 2\pi$ (`sum_vertexInteriorAngle_eq_two_pi`).

4. **Connecting actual surface measure and geometric angles to analytic formulas (`InscribedTriangleGeometry.lean`, `IntegerDegreeBound.lean`).**
   For each facet $f$ with circumcenter $u_f$ and height $h_f \in (0, 1)$, its three vertices lie on the small circle $\langle u_f, x \rangle = h_f$ at cyclic central angles $t_1, t_2, t_3 > 0$ with $t_1 + t_2 + t_3 = 2\pi$. Uniformly for circumcenter inside ($t_i < \pi$), on an edge ($t_i = \pi$), or outside ($t_i > \pi$) the spherical triangle, each geometric interior angle equals the sum of the two adjacent `signedBaseAngle` values (`exists_inscribed_central_angles`). Combining Girard's theorem for the actual surface measure (`surfaceAreaMeasure_vertexSphericalTriangle_girard`) with the algebraic identity `isoscelesAreaFunction_sum_eq_girard` proves that the actual spherical surface measure equals the analytic signed-area sum:
   $$\operatorname{Area}_{\mathrm{meas}}(T_f) = f_{q_f}(t_1) + f_{q_f}(t_2) + f_{q_f}(t_3), \qquad f_q(t) = 2\arctan\!\left(\frac{q \sin t}{1 + q \cos t}\right),$$
   where $f_q(t) < 0$ when $t \in (\pi, 2\pi)$ (circumcenter outside $T_f$). Summing Girard's relation over all $F$ facets gives $4\pi = 9 \cdot 2\pi - F\pi$, hence $F = 14$ (`face_count_eq_two_mul_sub_four`, avoiding any general Euler characteristic library).

5. **Two rational affine upper bounds and vertex-degree integrality (`IntegerDegreeBound.lean`).**
   By the global two-angle Jensen inequality $f_q(t_1) + f_q(t_3) \le 2 f_q((t_1 + t_3)/2)$ for $t_1 + t_3 \le 2\pi$ and exact Bernstein + alternating-Taylor certificates at $q_0 = 13/80$, every face $f$ and every incident corner $(f, v)$ with interior angle $\alpha_{f,v}$ satisfies two strict rational affine upper bounds (strictly above the supporting tangents of the concave envelope to provide rational verification margin):
   $$\operatorname{Area}(T_f) \le \frac{353}{500} + \frac{4}{25}\,\alpha_{f,v}, \qquad \operatorname{Area}(T_f) \le \frac{303}{200} - \frac{41}{100}\,\alpha_{f,v}.$$
   Summing over the $d(v) \in \mathbb{N}$ faces incident to vertex $v$ (with $\sum_{f \ni v} \alpha_{f,v} = 2\pi$) gives
   $$\sum_{f \ni v} \operatorname{Area}(T_f) \le \Phi(d(v)) := \min\!\left(\frac{353}{500}\,d(v) + \frac{8\pi}{25},\; \frac{303}{200}\,d(v) - \frac{41\pi}{50}\right).$$
   Because $\sum_{v=1}^9 d(v) = 3F = 42$, the average vertex degree is $\bar{d} = 42/9 = 4.666\ldots \in (4, 5)$. While the continuous concave function $\Phi(d)$ peaks near $d \approx 4.67$, **integrality** ($d(v) \in \mathbb{Z}$) forces every vertex to lie on or below the secant through the two consecutive integers $d = 4$ and $d = 5$:
   $$\Phi(d) \le c_{\mathrm{sec}}\,d + e_{\mathrm{sec}}, \qquad c_{\mathrm{sec}} = \Phi(5) - \Phi(4) = \frac{57\pi}{50} - \frac{253}{100}, \quad e_{\mathrm{sec}} = 5\Phi(4) - 4\Phi(5) = \frac{809}{50} - \frac{269\pi}{50}.$$
   Summing over $v = 1, \dots, 9$ yields $12\pi = 3 \sum_{f=1}^{14} \operatorname{Area}(T_f) \le 42 c_{\mathrm{sec}} + 9 e_{\mathrm{sec}} < 12\pi$ (`no_triangulation_nine_of_q_le`), a contradiction. $\square$

---

## 5. Novelty and Literature Audit (P0.7)

| Reference / Method | Value for $N = 9$ | Status & Notes |
|---|---:|---|
| L. Fejes Tóth (1943) smooth density bound | $\approx 43.61640837^\circ$ | Proved classical lower bound ($\arccos(\cot(3\pi/14)/\sqrt{3})$); registered on Leaps in Bounds |
| Voronoi regular $k$-gon integer-side bound ($3 \times 4 + 6 \times 5$; L. Fejes Tóth 1953 / Böröczky 2004) | $\approx 43.80025320^\circ$ | Classical integer-side sharpening on Voronoi cells |
| **This work (`leaps_sphericalCovering_lower_nine_43_9`)** | **$43.9^\circ$** (threshold $\arccos(67/93) \approx 43.910^\circ$) | **Unconditional Lean 4 formal proof**; strictly beats both Fejes Tóth (1943) and the Voronoi integer-$k$-gon bound |
| Jucovič (1960) / Tarnai–Gáspár (1991) / Rathbun (2020) | $\approx 45.87888783^\circ$ | Best known upper bound (verified witness `45.87888785°` on Leaps in Bounds) |
| Wimmer (2017), *Discrete Comput. Geom.* 57(4), 763–781 | Combinatorial type | Proved optimality for $N=8$ and combinatorial type for $N=9$; **primary body paywalled and unread** |
| Riener–Rolfes–Vallentin (2025/26, arXiv:2312.11267) / Rolfes (2019) | None computed | Lasserre SDP hierarchy for covering; level 1 = volume bound; no numerical bounds computed for $S^2$ |

### Explicit Claim Boundaries

1. **Stronger than L. Fejes Tóth's (1943) classical bound**: **Yes** ($+0.2836^\circ$, unconditionally proved).
2. **Stronger than Leaps in Bounds' current registered value**: **Yes** (beats `≈ 43.6164°` at snapshot `f488b095`).
3. **Stronger than the Voronoi integer-$k$-gon bound**: **Yes** ($43.9^\circ > 43.8003^\circ$, because the Delaunay triangle corner coupling is tighter than independent Voronoi $k$-gon area bounds).
4. **Stronger than all literature lower bounds**: **Not claimed unconditionally**, because the body of Wimmer (2017) is paywalled and G. Fejes Tóth (1969) was not read in primary form; no stronger published numerical lower bound for $N = 9$ was found in accessible surveys (Musin 2017, Böröczky–Wintsche 2003, Hardin–Petrache–Saff 2022, Rathbun 2020, OEIS A401549).
5. **First formal (machine-checked) proof**: No prior Lean/Coq/Isabelle formalization of a non-trivial lower bound for `spherical-covering-9` was found in our literature search (absence-of-evidence basis).

---

## 6. Draft English PR Title & Body (P0.8 — For Human Review Only)

**Draft PR Title:**
`Add Lean 4 lower bound r(9) >= 43.9 for spherical-covering-9`

**Draft PR Body:**
```markdown
This PR adds a machine-checked Lean 4 lower bound for `spherical-covering-9`:

- **Constant**: `spherical-covering-9`
- **Bound**: `lower`, `43.9` (`RadicalLowerBound 9 [(439, 1)] 10`)
- **Previous registered lower bound**: `≈ 43.6164083650°` (L. Fejes Tóth, 1943)
- **Theorem**: `Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_9` in `LeanGeodesy` at commit `e118f47e76c700c071c8d03f3a60a8a14d22f72e`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`)

### Proof overview
1. Any 9-point covering of `S²` with radius `r ≤ 43.9°` is perturbed into a general-position covering of radius `r' < arccos(67/93) ≈ 43.910°`.
2. The radial projection of its 3D convex hull facets gives a spherical triangulation of `S²` with actual `surfaceAreaMeasure` summing to `4π`, vertex interior angles summing to `2π`, and `F = 14` faces (derived algebraically from Girard's theorem).
3. Each triangle has circumradius parameter `q ≤ 13/80` and satisfies two rational affine upper bounds relating area and any interior angle (proved uniformly for circumcenter inside, on an edge, or outside via signed isosceles area and exact Bernstein / Taylor certificates).
4. Summing around each vertex and using integrality of vertex degrees (`d(v) ∈ ℕ`, `∑ d(v) = 42`, secant through `d = 4` and `d = 5`) yields `12π < 12π`, a contradiction.

### Statement match & attestation
`Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_9` unfolds `Covers`, `LowerBound`, and `LeapsInBounds.radical` into Mathlib definitions (`EuclideanSpace ℝ (Fin 3)`, `norm`, `Real.sqrt`, `InnerProductGeometry.angle`) and matches `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(439, 1)] 10` by `Iff.rfl`. Because the proof closure is ~508 kB (> 500 kB limit) and uses Lean/Mathlib v4.35.0, it is submitted with external attestation [INSERT PALOMAR / COMPARATOR ATTESTATION LINK AFTER THIRD-PARTY CHECK].

*Note: Formalized with AI assistance (Antigravity), directed and reviewed by yuiseki.*
```
