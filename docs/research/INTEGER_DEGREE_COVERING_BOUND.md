# General Integer-Degree Lower Bound Framework for Spherical Covering

This note documents the general mathematical method and Lean 4 architecture developed in
`LeanGeodesy` for proving unconditional spherical covering lower bounds for arbitrary $N$.

## 1. Architecture: Separation of Geometry and Analytic Certificates

The formalization separates the universal spherical geometry from per-$N$ analytic certificates:

| Layer | Module | Key Theorems | Scope |
|---|---|---|---|
| **Triangulation algebra (P1)** | `LeanGeodesy/Spherical/IntegerDegreeBound.lean` | `face_count_eq_two_mul_sub_four`, `SphericalInscribedTriangulation.mkOfAreaAndAngleSum` | Arbitrary $N$ |
| **Analytic-geometric triangle bridge** | `LeanGeodesy/Spherical/InscribedTriangleGeometry.lean` | `exists_inscribed_central_angles` | Arbitrary $N$, circumcenter inside/edge/outside |
| **General-position perturbation** | `LeanGeodesy/Spherical/GeneralPositionReduction.lean`, `CoveringTriangulationBridge.lean` | `exists_generalPosition_perturb`, `exists_generalPosition_covering_lt` | Arbitrary $N$, arbitrary $R_0 < \pi/2$ |
| **3D convex hull facets & $4\pi$ area sum** | `LeanGeodesy/Spherical/ConvexHullTriangulation.lean` | `facet_support_and_height`, `sum_surfaceAreaMeasure_facets_eq_four_pi` | Arbitrary $N$ |
| **Tangent-circle $2\pi$ vertex angle sum** | `LeanGeodesy/Spherical/VertexAngleSum.lean` | `sum_vertexInteriorAngle_eq_two_pi` | Arbitrary $N$ |
| **Generic lower-bound transfer (P1.7)** | `LeanGeodesy/Spherical/CoveringTriangulationBridge.lean` | `triangulation_of_generalPosition_covering`, `covering_lower_of_no_triangulation`, `covering_lower_arccos_of_no_triangulation` | Arbitrary $N$, zero margin loss |
| **General integer-degree secant contradiction (P3.2–P3.3)** | `LeanGeodesy/Spherical/IntegerDegreeGeneral.lean` | `integer_degree_secant_le`, `no_triangulation_of_two_affine_bounds`, `covering_lower_arccos_of_two_affine_bounds` | Arbitrary $N \ge 2$, arbitrary $k \in \mathbb{N}$ |
| **Classical Fejes Tóth (1943) bound (P4)** | `LeanGeodesy/Spherical/FejesTothBound.lean` | `isoscelesAreaFunction_sum_le_equilateral`, `fejesToth_covering_lower_bound`, `covering_6_optimal` | All $N > 2$, exact optimality for $N = 6$ |

## 2. General Integer-Degree Secant Contradiction

For any `SphericalInscribedTriangulation N qMax` ($N \ge 2$), the face count is $F = 2N - 4$
and vertex degrees $d(v) \in \mathbb{N}$ satisfy $\sum_{v=1}^N d(v) = 3F = 6N - 12$, with
non-integer average degree $\bar{d} = 6 - 12/N$ whenever $N \nmid 12$.

Suppose every inscribed spherical triangle with circumradius parameter $q \in (0, q_{\max}]$
satisfies two affine area–angle upper bounds:
$$\operatorname{Area}(T) \le a_1 + b_1 \alpha, \qquad \operatorname{Area}(T) \le a_2 + b_2 \alpha$$
for every interior angle $\alpha$ of $T$. Summing over the $d(v)$ faces incident to vertex $v$
(where $\sum_{f \ni v} \alpha_{f,v} = 2\pi$) gives
$$\sum_{f \ni v} \operatorname{Area}(T_f) \le \min\bigl(a_1 d(v) + 2\pi b_1,\; a_2 d(v) + 2\pi b_2\bigr).$$
Let $k = \lfloor 6 - 12/N \rfloor$, and define the integer secant through $k$ and $k + 1$:
$$c_{\mathrm{sec}} = \bigl(a_1(k+1) + 2\pi b_1\bigr) - \bigl(a_2 k + 2\pi b_2\bigr), \qquad e_{\mathrm{sec}} = (k+1)\bigl(a_2 k + 2\pi b_2\bigr) - k\bigl(a_1(k+1) + 2\pi b_1\bigr).$$
Whenever $a_1 \le c_{\mathrm{sec}} \le a_2$, `integer_degree_secant_le` proves that every
integer $d \in \mathbb{N}$ satisfies $\min(a_1 d + 2\pi b_1, a_2 d + 2\pi b_2) \le c_{\mathrm{sec}} d + e_{\mathrm{sec}}$.
If
$$(6N - 12)\,c_{\mathrm{sec}} + N\,e_{\mathrm{sec}} < 12\pi,$$
then `covering_lower_arccos_of_two_affine_bounds` immediately yields the unconditional lower bound
$$r(N) \ge \arccos\!\left(\frac{1 - q_{\max}}{1 + q_{\max}}\right).$$

## 3. Proved Bounds vs. Numerical Exploration Candidates

**Strictly distinguish formally proved theorems from numerical exploration candidates:**

| $N$ | $k = \lfloor 6 - 12/N \rfloor$ | Fejes Tóth (1943) | 2-Affine Numerical Ceiling *(unproved)* | Formally Proved in Lean 4 |
|---:|---:|---:|---:|---|
| 6 | 4 | $54.7356^\circ$ | — (exact) | **Exact global optimality** `arccos(1/√3)` (`covering_6_optimal`) |
| 9 | 4 | $43.6164^\circ$ | $\approx 43.9847^\circ$ ($q \approx 0.16311$) | **Proved**: `arccos(67/93) ≈ 43.9100°`, `43.909°`, `43.9°` |
| 11 | 4 | $39.1482^\circ$ | $\approx 39.2620^\circ$ ($q \approx 0.12723$) | *Not yet formally certified (needs per-$N$ affine envelope certificate)* |
| 13 | 5 | $35.8283^\circ$ | $\approx 35.8814^\circ$ ($q \approx 0.10483$) | *Not yet formally certified* |
| 15 | 5 | $33.2343^\circ$ | $\approx 33.3435^\circ$ ($q \approx 0.08969$) | *Not yet formally certified* |
| 16 | 5 | $32.1328^\circ$ | $\approx 32.2577^\circ$ ($q \approx 0.08363$) | *Not yet formally certified* |
| 17 | 5 | $31.1344^\circ$ | $\approx 31.2685^\circ$ ($q \approx 0.07832$) | *Not yet formally certified* |
| 18 | 5 | $30.2238^\circ$ | $\approx 30.3630^\circ$ ($q \approx 0.07363$) | *Not yet formally certified* |
| All $N > 2$ | — | $\arccos(\cot \omega_N / \sqrt{3})$ | — | **Proved**: `fejesToth_covering_lower_bound` |
