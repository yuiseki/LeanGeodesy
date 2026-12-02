# Unconditional Lower Bound $r(9) \ge 43.9^\circ$ for `spherical-covering-9`

**Status**: Complete unconditional Lean 4 proof in `LeanGeodesy` (branch `agy`, Mathlib `v4.35.0`), ready for human review prior to any external Leaps in Bounds submission or Lean `v4.36.0` port.

---

## 1. Novelty and Literature Audit (P8)

We carefully distinguish four separate questions:

1. **Strictly stronger than L. Fejes Tóth's (1943) classical bound**: **Yes (proved unconditionally).**
   - L. Fejes Tóth (1943) proved the general spherical covering density bound
     $$\rho_N \ge \arccos\!\left(\frac{\cot\!\left(\frac{N\pi}{6N - 12}\right)}{\sqrt{3}}\right),$$
     which for $N = 9$ gives $\rho_9 \ge \arccos(\cot(3\pi/14)/\sqrt{3}) \approx 43.6164083650^\circ$.
   - Our formal theorem `Geodesy.Spherical.leaps_sphericalCovering_lower_nine_43_9` proves $\rho_9 \ge 43.9^\circ$ (in fact $\rho_9 > 43.9^\circ$, via the rational cosine threshold $\cos R_0 = 67/93$, $R_0 = \arccos(67/93) \approx 43.910^\circ$), strictly exceeding Fejes Tóth (1943) by $+0.2836^\circ$ (`+0.293°` at $R_0$).

2. **Strictly stronger than the current registered value on Leaps in Bounds**: **Yes.**
   - In `daniel-munro/leaps-in-bounds` (snapshot `335b3ebf`), `spherical-covering-9` is listed as an open target with registered lower bound $\approx 43.6164083650^\circ$ (literature: L. Fejes Tóth 1943) and verified upper bound $45.87888785^\circ$ (Jucovič 1960 / Tarnai–Gáspár 1991 / Rathbun 2020).
   - Our bound $43.9^\circ$ strictly improves the registered lower bound and provides the first machine-checked Lean 4 proof for $N = 9$.

3. **Comparison with the best known lower bound in the literature**:
   - Exact optimal covering radii are known in the literature for $N \in \{2,3,4,6,12\}$ (L. Fejes Tóth 1943), $N \in \{5,7\}$ (Schütte 1955), $N \in \{10,14\}$ (G. Fejes Tóth 1969), and $N = 8$ (Wimmer 2017, *Discrete Comput. Geom.* 57(4), 763–781).
   - For $N = 9$, Wimmer (2017) determined the **combinatorial type** of an optimal covering, while the exact optimal radius ($\approx 45.87888783^\circ$) remains unproved in refereed literature (OEIS A401549, Nov 2026: *"For n = 9 Wimmer determined the combinatorial type of the solution. The remaining terms are conjectural"*).
   - **Honest caveat**: Because the body of Wimmer (2017) is paywalled and was not read in full, we do not claim with 100% certainty that no intermediate numerical lower bound for $N = 9$ appears inside its text. However, no published unconditional numerical lower bound stronger than Fejes Tóth (1943) for $N = 9$ was found in publicly accessible literature surveys (Musin 2017, Böröczky–Wintsche 2003, Hardin–Petrache–Saff 2022, Rathbun 2020, OEIS A401549).

4. **Methodological novelty**:
   - Fejes Tóth's 1943 bound relaxes vertex degrees to the continuous average $\bar{d} = 6 - 12/N = 42/9 \approx 4.6667$.
   - Our proof exploits **vertex-degree integrality** ($d(v) \in \mathbb{Z}_{\ge 0}$, $\sum_{v=1}^9 d(v) = 42$) using a **two-tangent affine upper bound** on the area of a spherical triangle of circumradius $\le R_0$ as a function of any one of its interior angles, combined with the integer secant between $d = 4$ and $d = 5$.
   - Unlike computer-assisted combinatorial-type elimination (`plantri` + case-by-case triangulation analysis), this argument is completely uniform, case-free over triangulation graphs, and requires no general Euler characteristic library (deriving $F = 2N - 4$ algebraically from Girard's formula).

---

## 2. Mathematical Proof Summary (English)

**Theorem.** *If $x_1, \dots, x_9 \in S^2 \subset \mathbb{R}^3$ are unit vectors such that every $y \in S^2$ lies within angular distance $b \cdot \pi / 180$ of some $x_i$, then $b \ge 43.9$.*

**Proof outline (corresponding module-by-module to the Lean 4 formalization):**

1. **General-position perturbation (`GeneralPositionReduction.lean`).**
   Suppose for contradiction that $r = b \cdot \pi / 180 \le 43.9^\circ$. Since $43.9^\circ < R_0 := \arccos(67/93) \approx 43.910^\circ$ (`arccos_67_div_93_gt_43_9_deg`), there is a strictly positive margin $\varepsilon_0 = (R_0 - r)/2 > 0$. Perturbing each $x_i$ on $S^2$ by less than $\varepsilon_0$ yields a 9-point configuration $q_1, \dots, q_9 \in S^2$ in **general position** (all points distinct, no 3 coplanar with the origin, no 4 coplanar in $\mathbb{R}^3$) that still covers $S^2$ with radius $r' < R_0 < \pi/2$, and whose convex hull $K = \operatorname{conv}\{q_1, \dots, q_9\}$ contains the closed ball $\overline{B}(0, \cos r')$ in its interior.

2. **Convex-hull Delaunay triangulation (`ConvexHullTriangulation.lean`).**
   Every facet of $K$ is a nondegenerate triangle $(q_i, q_j, q_k)$ (canonically oriented with $i < j$, $i < k$, and $\langle q_i, q_j \times q_k \rangle > 0$). Let $u_f \in S^2$ be the outward unit normal and $h_f = \langle u_f, q_i \rangle$ the support height. By `cos_le_of_supportPlane`, every facet satisfies $\cos r' \le h_f < 1$, so its circumradius parameter satisfies
   $$0 < q_f := \frac{1 - h_f}{1 + h_f} \le \frac{1 - 67/93}{1 + 67/93} = \frac{13}{80}.$$
   Radially projecting each facet to $S^2$ yields open spherical triangles `openVertexSphericalTriangle` that are pairwise disjoint and cover $S^2$ outside the finite union of edge great circles (which has surface measure zero). Hence the sum of the actual spherical surface areas of all canonical facets equals $4\pi$.

3. **Vertex angle sums (`VertexAngleSum.lean`).**
   Fix any vertex $v \in \{1, \dots, 9\}$ and a right-handed orthonormal tangent frame $(e_1, e_2)$ at $q_v$. Each incident facet $f$ cuts out an open angular sector in $[0, 2\pi)$ of 1D Lebesgue measure equal to its geometric interior angle $\alpha_{f,v}$. By small-$\varepsilon$ radial perturbation along $q_v + \varepsilon (\cos\theta\, e_1 + \sin\theta\, e_2)$ and pigeonhole over the finite set of facets, these sectors are pairwise disjoint and cover $[0, 2\pi)$ outside finitely many edge-direction angles. Thus $\sum_{f \ni v} \alpha_{f,v} = 2\pi$.

4. **Analytic-geometric correspondence and algebraic face count (`InscribedTriangleGeometry.lean`, `IntegerDegreeBound.lean`).**
   For each facet $f$ with circumcenter $u_f$ and height $h_f$, its three vertices lie on the small circle $\langle u_f, x \rangle = h_f$ at cyclic central angles $t_1, t_2, t_3 > 0$ with $t_1 + t_2 + t_3 = 2\pi$. Uniformly for circumcenter inside, on an edge ($t_i = \pi$), or outside ($t_i > \pi$), each geometric interior angle equals the sum of the two adjacent `signedBaseAngle` values, and by Girard's theorem the actual spherical area equals
   $$\operatorname{Area}(T_f) = f_{q_f}(t_1) + f_{q_f}(t_2) + f_{q_f}(t_3), \qquad f_q(t) = 2\arctan\!\left(\frac{q \sin t}{1 + q \cos t}\right).$$
   Summing Girard's identity $\operatorname{Area}(T_f) = A_f + B_f + C_f - \pi$ over all $F$ facets gives $4\pi = 9 \cdot 2\pi - F\pi$, hence $F = 14$ (`face_count_eq_two_mul_sub_four`, without needing a general Euler characteristic theorem).

5. **Two-tangent affine area–angle bounds and integer-degree contradiction (`IntegerDegreeBound.lean`).**
   By the global two-angle Jensen inequality $f_q(t_1) + f_q(t_3) \le 2 f_q((t_1+t_3)/2)$ for $t_1 + t_3 \le 2\pi$ and exact Bernstein + alternating-Taylor certificates at $q_0 = 13/80$, every face $f$ and every incident corner $(f, v)$ with interior angle $\alpha_{f,v}$ satisfies the two affine bounds:
   $$\operatorname{Area}(T_f) \le \frac{353}{500} + \frac{4}{25}\,\alpha_{f,v}, \qquad \operatorname{Area}(T_f) \le \frac{303}{200} - \frac{41}{100}\,\alpha_{f,v}.$$
   Summing over the $d(v) \in \mathbb{N}$ faces incident to $v$ (where $\sum_{f \ni v} \alpha_{f,v} = 2\pi$) gives
   $$\sum_{f \ni v} \operatorname{Area}(T_f) \le \min\!\left(\frac{353}{500} d(v) + \frac{8\pi}{25},\; \frac{303}{200} d(v) - \frac{41\pi}{50}\right).$$
   Since $d(v)$ is an integer, the concave minimum $\Phi(d) = \min\!\left(\frac{353}{500} d + \frac{8\pi}{25},\; \frac{303}{200} d - \frac{41\pi}{50}\right)$ is bounded above for every $d \in \mathbb{Z}$ by its secant through $d = 4$ and $d = 5$:
   $$c_{\mathrm{sec}} = \Phi(5) - \Phi(4) = \frac{57\pi}{50} - \frac{253}{100}, \qquad e_{\mathrm{sec}} = 5\Phi(4) - 4\Phi(5) = \frac{809}{50} - \frac{269\pi}{50}.$$
   Summing over $v = 1, \dots, 9$ with $\sum_{v=1}^9 d(v) = 3F = 42$ yields
   $$12\pi = 3 \sum_{f=1}^{14} \operatorname{Area}(T_f) \le 42 c_{\mathrm{sec}} + 9 e_{\mathrm{sec}} < 12\pi,$$
   a contradiction (verified in `no_triangulation_nine_of_q_le` using `Real.pi_gt_d4`). $\square$

---

## 3. Draft External Certificate (For Human Review Only — Not Submitted)

> [!IMPORTANT]
> Do not submit externally before human review and porting/checking against the official `leaps-in-bounds` Lean `v4.36.0` / Mathlib `v4.36.0` environment.

```yaml
constant: spherical-covering-9
direction: lower
value: "43.9"
exact_rational: "439/10"
proof_type: lean4_external_draft
lean_toolchain: "leanprover/lean4:v4.35.0"
mathlib_rev: "56a005855ea17e0b0958f73ec801ae140b0a1679"
repository: "https://github.com/yuiseki/LeanGeodesy"
branch: "agy"
theorem: "Geodesy.Spherical.leaps_sphericalCovering_lower_nine_43_9"
axioms:
  - propext
  - Classical.choice
  - Quot.sound
notes: >-
  Unconditional Lean 4 lower bound r(9) >= 43.9 deg for covering S^2 with 9 equal
  spherical caps, strictly improving L. Fejes Toth's (1943) bound (~43.6164 deg) via
  a two-tangent affine area-angle bound and integer vertex degrees (F = 14, sum d(v) = 42).
  Checked locally in Lean 4.35.0 / Mathlib 4.35.0; requires port/attestation in official
  leaps-in-bounds Lean 4.36.0 environment before submission.
```
