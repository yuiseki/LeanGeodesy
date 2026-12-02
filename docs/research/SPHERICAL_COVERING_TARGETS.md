# Spherical-covering target ledger

Snapshot date: 2026-12-02 (Asia/Tokyo). External source: daniel-munro/leaps-in-bounds main at 335b3ebf201c34582742cc4c317a2f9d61fa85e7.

Sources reviewed: the live [open target feed](https://leapsinbounds.org/data/open_targets.json), [unverified bounds feed](https://leapsinbounds.org/data/unverified_bounds.json), [formal spherical-covering statement](https://github.com/daniel-munro/leaps-in-bounds/blob/335b3ebf201c34582742cc4c317a2f9d61fa85e7/formal/LeapsInBounds/Statements/SphericalCovering.lean), certificate inventory at that commit, and [certificate instructions](https://github.com/daniel-munro/leaps-in-bounds/blob/335b3ebf201c34582742cc4c317a2f9d61fa85e7/certificates/README.md).

The live feed has 19 open spherical-covering IDs: 9, 11, 13, and 15–30. The other ten IDs from 2–30 are absent from open_targets.json, whose documented scope is constants not yet known exactly. This records the site's classification; it does not mean LeanGeodesy has proved their exact values. For every row here, the current lower-bound evidence is literature and an upper witness certificate is verified. The lower decimals are display approximations, not exact values. Upper values below are read from the verified certificate filenames.

## Current bounds

| n | Lower (°; display) | Lower evidence | Upper (°; verified certificate) | Open target? | LeanGeodesy state |
|---:|---:|---|---:|:---:|---|
| 2 | 90 | literature: trivial | 90 | no | Existing global optimality; new external statement bridge |
| 3 | 90 | literature: trivial | 90 | no | Existing global optimality; new external statement bridge |
| 4 | ≈70.5287793655 | literature: Fejes Tóth 1943 | 70.52877937 | no | Existing exact global optimality; new exact degree bridge |
| 5 | ≈63.4349488229 | literature: Schütte 1955 | 63.43494885 | no | No new proof |
| 6 | ≈54.735610 | literature: Fejes Tóth 1943 | 54.73561034 | no | **Global optimality proved (`covering_6_optimal` via `fejesToth_covering_lower_bound`)** |
| 7 | ≈51.026552 | literature: Schütte 1955 | 51.02655269 | no | Classical Fejes Tóth lower bound proved (`fejesToth_covering_lower_bound`) |
| 8 | ≈48.139529 | literature: Wimmer 2017 | 48.13952912 | no | Classical Fejes Tóth lower bound proved (`fejesToth_covering_lower_bound`) |
| 9 | ≈43.6164083650 | literature: Fejes Tóth 1943 | 45.87888785 | yes | **Unconditional Lean 4 lower bounds proved: `arccos(67/93) ≈ 43.9100°`, `43.909°`, `43.9°`** |
| 10 | ≈42.307826 | literature: Fejes Tóth 1969 | 42.30782664 | no | No new proof |
| 11 | ≈39.1481618138 | literature: Fejes Tóth 1943 | 41.42719598 | yes | No new proof |
| 12 | ≈37.377368 | literature: Fejes Tóth 1943 | 37.37736816 | no | No new proof |
| 13 | ≈35.8282790058 | literature: Fejes Tóth 1943 | 37.06854273 | yes | No new proof |
| 14 | ≈34.937926 | literature: Fejes Tóth 1969 | 34.93792695 | no | No new proof |
| 15 | ≈33.2343102811 | literature: Fejes Tóth 1943 | 34.03990015 | yes | No new proof |
| 16 | ≈32.1328279456 | literature: Fejes Tóth 1943 | 32.89881280 | yes | No new proof |
| 17 | ≈31.1343814827 | literature: Fejes Tóth 1943 | 32.09293282 | yes | No new proof |
| 18 | ≈30.2238044183 | literature: Fejes Tóth 1943 | 31.01317181 | yes | No new proof |
| 19 | ≈29.3888903937 | literature: Fejes Tóth 1943 | 30.36867482 | yes | No new proof |
| 20 | ≈28.6196876710 | literature: Fejes Tóth 1943 | 29.62309582 | yes | No new proof |
| 21 | ≈27.9079893150 | literature: Fejes Tóth 1943 | 28.82447681 | yes | No new proof |
| 22 | ≈27.2469578398 | literature: Fejes Tóth 1943 | 27.81005880 | yes | No new proof |
| 23 | ≈26.6308442382 | literature: Fejes Tóth 1943 | 27.48186868 | yes | No new proof |
| 24 | ≈26.0547745202 | literature: Fejes Tóth 1943 | 26.81263637 | yes | No new proof |
| 25 | ≈25.5145853599 | literature: Fejes Tóth 1943 | 26.32878548 | yes | No new proof |
| 26 | ≈25.0066960166 | literature: Fejes Tóth 1943 | 25.84492227 | yes | No new proof |
| 27 | ≈24.5280074182 | literature: Fejes Tóth 1943 | 25.25095486 | yes | No new proof |
| 28 | ≈24.0758218444 | literature: Fejes Tóth 1943 | 24.65894895 | yes | No new proof |
| 29 | ≈23.6477784123 | literature: Fejes Tóth 1943 | 24.36839864 | yes | No new proof |
| 30 | ≈23.2418008119 | literature: Fejes Tóth 1943 | 23.87875798 | yes | No new proof |

## Formal statement and certificate semantics

The external statement defines Space := EuclideanSpace ℝ (Fin 3). Covers a x requires every center to have norm 1 and every unit vector y to have some center with InnerProductGeometry.angle (x i) y ≤ a * π / 180. Here a is in degrees and the angle is in radians. LowerBound n a quantifies over every radius b and configuration x, concluding a ≤ b; UpperBound supplies an explicit configuration. The statement file is trusted and was not modified.

The current official formal project pins Mathlib v4.36.0. LeanGeodesy and its three sibling libraries pin Mathlib v4.35.0. The compatibility results below were checked only in LeanGeodesy's pinned environment. They are suitable as evidence for an external-library attestation draft, not as a claim that the official Leaps checker accepted them.

## Track A — formalized known bounds

Added LeanGeodesy/Spherical/LeapsInBounds.lean with fully unfolded external propositions:

- leaps_sphericalCovering_lower_two and leaps_sphericalCovering_lower_three: LowerBound 2 90 and LowerBound 3 90.
- leaps_sphericalCovering_lower_four_exact: the exact degree expression (180 / π) * arccos (1/3) is a lower bound for four caps.
- leaps_sphericalCovering_upper_two and leaps_sphericalCovering_upper_three: explicit 90° configurations.

The compatibility lemma proves that the external angle condition is exactly LeanGeodesy's IsCovering condition after converting unit vectors to UnitSphere; no unit-norm condition is dropped. These are formalizations of established results, not new mathematical bounds. The source theorems are global configuration results (covering_2_optimal, covering_3_optimal, covering_4_optimal), not just estimates for the exhibited configurations.

The 2- and 3-point statements match the existing exact 90° lower bounds. Their lower bounds currently have literature evidence in Leaps; no certificate was submitted, and independent external attestation has not occurred. The n=4 exact expression cannot be encoded directly by the family's radical value language. A rigorously rounded decimal lower bound still requires exact trig estimates. The 2- and 3-point upper bounds duplicate already verified witness certificates.

## Track B — fixed circumradius extremum

No extremal theorem has been formalized in this increment. A useful analytic target is the isosceles sector formula

f_R(t) = 2 * arctan (q * sin t / (1 + q * cos t)), with q = tan²(R/2) and 0 < q < 1.

Formal differentiation would give

f'_R(t) = 2q(cos t + q)/(1 + 2q cos t + q²)

and

f''_R(t) = -2q(1-q²)sin t/(1 + 2q cos t + q²)².

The denominator is positive and the second derivative is nonpositive on [0, π], which supports Jensen's inequality once the spherical area identity and the separate center-inside/center-outside cases are established. Neither the identity nor the extremum is yet a Lean theorem.

A modern survey reproduces Fejes Tóth's covering-density bound, but this is secondary evidence for the overall motivation, not the exact fixed-circumradius triangle inequality sought here ([survey](https://www.renyi.hu/~dezso/panorama/barany.pdf)). A later spherical triangle paper has an isosceles extremizer under a different fixed-edge/volume condition; its hypotheses cannot be substituted without proof ([Horváth et al.](https://files.ele-math.com/articles/jmi-10-41.pdf)). The primary source and equality hypotheses for the intended extremal statement still need to be pinned.

## Track C — new upper bounds

The official checker was run unchanged on `spherical-covering-18-upper-31p01317181.yml` and accepted the witness (1 witness, 0 Lean proofs). A bounded floating-point local probe is implemented in `scripts/research/spherical_covering_local_search.py`; with seed 1802026 and 1,200 evaluations under an 8 GiB / 400% CPU resource scope it found no strict improvement. The baseline support margin was 0.8570488752186649, corresponding to 31.013171808048° in this calculation. This is only a local negative result and does not establish local or global optimality. No new upper-bound claim is made. The current n=18 baseline is sourced to Tarnai–Gáspár (1991) through the Hardin–Sloane–Smith library. Current open-target data reports lower display ≈30.2238044183°, verified upper 31.01317181°, and gap ≈0.78937°; it marks the lower side as Lean-improvable and the upper side as witness-improvable.

The probe's output is floating-point exploratory evidence only. A candidate becomes an improvement only after rationalization and acceptance by the unmodified exact checker; no candidate was produced here.

## Repository and architecture snapshot

Commits checked: LeanGeodesy a1d5b0a9950c9eed1c7fa27769cb206d4cb8298f; LeanGeospatial 87a8489624ea0c28fdf7ea65a410383bc885a215; LeanComputationalGeometry 813ef8810fd5283317712ac834e33778409aa5cc; LeanSpatialStatistics 8b20c34a3e2205d4c52beaecc1c95ccf0150faa4. No sibling repository was changed. No dependency direction, shared geometry type, or Mathlib pin was changed.

## Increment: first certificates and analytic isosceles function (2026-12-02)

Baseline: `256589ba0a8f0cf73fa991ca17b9ea44ff4bd955`.

### Track A

- Added `sphericalCovering_four_lower_70_le_exact_angle` in
  `LeanGeodesy/Spherical/LeapsInBounds.lean`. It proves the exact rational
  statement `70 ≤ 180 / π * arccos (1/3)`, using Mathlib's strict π bounds
  `3.14 < π < 3.15` and `sin_gt_sub_cube`, followed by inverse-cosine
  monotonicity. This is a coarse rational lower certificate value, not a new
  mathematical bound and not the desired `70.52877936` decimal.
- Existing exact external-statement bridges for n=2,3 and n=4 remain unchanged.
  They depend on the existing LeanGeodesy global optimality results. No
  self-contained Mathlib-only proof for n=2 or n=3 was produced in this
  increment.
- No official Leaps checker accepted these additions. The external checkout
  uses Lean 4.36 / Mathlib 4.36 while this theorem was checked under Lean 4.35 /
  Mathlib 4.35. Therefore no certificate is called Verified or Attested.
  Lower-bound YAML submissions and independent attestation remain outstanding.
- The n=4 70° value is valid but weaker than the literature's known exact
  value and is intended only as a proof-path regression milestone. It does
  not update the known bound.

### Track B

- Added `LeanGeodesy/Spherical/IsoscelesArea.lean`, defining the analytic
  function `isoscelesAreaFunction q t = 2 * arctan (q * sin t / (1 + q * cos t))`.
- Kernel-checked results: first derivative, second derivative, endpoint
  values at 0 and π, nonnegativity on `[0,π]`, concavity on `[0,π]`, and the
  three-angle Jensen inequality when all angles lie in `[0,π]` and sum to
  `2π`. Their guarded axiom output is the standard three axioms.
- The geometric identification is now proved for the standard coordinate
  triangle: under `0 < R < π/2` and `0 < t < π`, its actual surface measure
  (converted with `ENNReal.toReal`) equals
  `isoscelesAreaFunction ((1 - cos R) / (1 + cos R)) t`. The proof derives
  both base angles from the existing tangent coordinates, applies the existing
  Girard theorem, and performs the half-angle/arctangent transformation.
- The area-function identity has both real and ENNReal theorems. It is limited
  to the standard coordinate configuration; arbitrary isosceles triangles and
  the center-outside extremal argument remain open.

### Verification record

- `lake env lean LeanGeodesy/Spherical/IsoscelesArea.lean`: exit 0, no
  warnings.
- `lake env lean LeanGeodesy/Spherical/LeapsInBounds.lean`: exit 0, no
  warnings after cleanup.
- `lake build`: exit 0, 3910 jobs. The run also built `LeanGeodesy.Axioms`,
  including `#guard_msgs` checks for the new declarations.
- The 4-library `scripts/joint_check.sh` is being run against the local
  LeanGeodesy, LeanGeospatial, LeanComputationalGeometry, and
  LeanSpatialStatistics checkouts. It passed with exit code 0 and 9371 jobs;
  the output confirmed the shared plane/space/sphere and successful
  `JointWorld` build. The exact command was:
  `env LEAN_SPATIAL_STATISTICS=<LeanSpatialStatistics> bash scripts/joint_check.sh <LeanGeodesy> <LeanGeospatial> <LeanComputationalGeometry> /home/yuiseki/Workspaces/tmp/spherical-covering-first-certificates/joint-check`,
  run under `MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=400%`.
- Track C numerical search remained paused; no search was run in this
  increment.

### Remaining minimal tasks

1. Port the n=2 and n=3 lower proofs into the official Lean 4.36 project or
   prepare an external-library attestation package with an independent
   verifier; the current local bridge alone is not an external certificate.
2. Strengthen n=4 from 70° toward the registered-precision lower value using
   exact rational trigonometric estimates.
3. Connect the standard-coordinate area identity to a decomposition of an
   arbitrary fixed-circumradius spherical triangle, treating the case where
   the circumcenter is outside the triangle.
4. Only after these steps, use concavity and Jensen to establish the required
   fixed-circumradius extremal result.

## Increment: geometric isosceles area identity (2026-12-02)

Baseline: `1bcd7685a22b06fa5f4cef3bd32fee707aa20150`.

- `isoscelesStandard_leftBaseAngle` and
  `isoscelesStandard_rightBaseAngle` prove each base angle equals
  `π / 2 - arctan (cos R * (1 - cos t) / sin t)`; the right angle follows
  from the tangent inner-product and norm identities for unit vertices.
- `surfaceAreaMeasure_isoscelesStandard_baseAngle` applies the existing
  Girard theorem to the actual vertex-defined triangle and proves its area is
  `t - 2 * arctan (cos R * (1 - cos t) / sin t)`.
- `surfaceAreaMeasure_isoscelesStandard_halfAngle` gives the equivalent
  half-angle expression `t - 2 * arctan (cos R * tan (t / 2))`.
- `surfaceAreaMeasure_isoscelesStandard` and
  `surfaceAreaMeasure_isoscelesStandard_ennreal` prove the required
  real-valued and ENNReal-valued identities with `isoscelesAreaFunction`.
- The new public declarations are guarded in `LeanGeodesy/Axioms.lean` and
  depend only on `[propext, Classical.choice, Quot.sound]`.
- Target-module compilation completed without warnings. `lake build
  LeanGeodesy.Axioms` passed with 3910 jobs, including all new axiom guards;
  the full `lake build` passed with 3911 jobs.
- The four-library `scripts/joint_check.sh` passed with 9372 jobs, including
  `JointWorld` and the shared geometry interfaces. It used the local
  LeanGeodesy, LeanGeospatial, LeanComputationalGeometry, and
  LeanSpatialStatistics checkouts and the persistent output directory
  `/home/yuiseki/Workspaces/tmp/spherical-isosceles-geometry/joint-check`.

This closes the previous minimum Track B geometry-to-analysis milestone. It
does not establish the identity for arbitrary isosceles spherical triangles,
nor prove fixed-circumradius area maximality.

## Next smallest research tasks

1. Prove a safe rational decimal lower bound for n=4 with exact trigonometric estimates; check the statement in the external project version before preparing a certificate.
2. Verify the n=18 baseline certificate and run a short bounded local search; preserve a negative result if no strict improvement survives exact verification.
3. Formalize the two-equal-sides spherical triangle area identity first. Do not claim the general extremum before proving the distinct center-location cases.
4. Refresh the external data snapshot before any future submission.

## Increment: standard isosceles spherical triangle coordinates (2026-12-02)

Baseline: `48f216c0478ad962b486e8e97ee8cf08637ad2bf`.

- Added `LeanGeodesy/Spherical/IsoscelesGeometry.lean`, importing the existing
  tangent-angle/Girard theory and the analytic area function.
- Defined the standard north-pole/apex/base vertices at coordinates
  `(0,0,1)`, `(sin R,0,cos R)`, and
  `(sin R*cos t,sin R*sin t,cos R)` as `UnitSphere` values.
- Proved their relevant inner products, the oriented base cross product,
  positivity/nondegeneracy for `0 < R < π/2` and `0 < t < π`, and the apex
  and left-base tangent coordinate formulas.
- Proved the apex interior angle is exactly `t`, and both equal circumradius
  identities `geoDist north base = R` for `0 ≤ R ≤ π`.
- The new module is imported by `LeanGeodesy`; the public declarations above
  have axiom guards and use only `[propext, Classical.choice, Quot.sound]`.
- `lake build LeanGeodesy` passed (3911 jobs), including `LeanGeodesy.Axioms`.
- The four-library `scripts/joint_check.sh` passed (9372 jobs); the shared
  geometry interfaces and `JointWorld` build succeeded.

This increment does **not** prove either base-angle formula, the Girard area
specialization, or equality with `isoscelesAreaFunction`. The requested
geometric-to-analytic connection remains incomplete. The immediate next step
is to prove the two base-angle identities from tangent coordinates, then use
the existing Girard theorem before performing the half-angle/arctangent
algebra.

## Increment: integer-degree two-tangent lower bound for N = 9 (2026-12-02)

Baseline: `a73ae859790c9a6568bdc87068c9edc46173647e`.

- Added `LeanGeodesy/Spherical/IntegerDegreeBound.lean` and exported it from
  `LeanGeodesy.lean`.
- Proved `isoscelesAreaFunction_pair_jensen`: the global two-angle Jensen
  inequality `f_q(t₁) + f_q(t₃) ≤ 2 * f_q((t₁ + t₃)/2)` for all `t₁, t₃ ≥ 0`
  with `t₁ + t₃ ≤ 2π`, covering both circumcenter-inside and
  circumcenter-outside spherical triangles.
- Proved two affine upper bounds (`inscribedTriangle_L1_bound` with
  `a₁ = 353/500, b₁ = 4/25`, and `inscribedTriangle_L2_bound` with
  `a₂ = 303/200, b₂ = -41/100`) on the area of any spherical triangle inscribed
  in a circle of parameter `q ≤ 13/80` (`cos R₀ = 67/93`,
  `R₀ = arccos(67/93) ≈ 43.910°`) in terms of any of its interior angles `α`,
  certified by exact Bernstein decompositions on `cos(t/2)` and elementary
  alternating Taylor bounds for `arctan`.
- Proved `no_triangulation_nine_of_q_le`: no 9-vertex inscribed spherical
  triangulation (`SphericalInscribedTriangulation 9 (13 / 80)`) with `F = 14`
  faces, total area `4π`, and vertex angle sums `2π` exists. The proof uses
  integrality of vertex degrees `deg v ∈ ℕ` (`∑ deg v = 42`) and the secant
  between `d = 4` and `d = 5`.
- Proved `arccos_67_div_93_gt_43_9_deg`: `(180 / π) * arccos(67 / 93) > 43.9`,
  strictly improving L. Fejes Tóth's (1943) density bound for `N = 9`
  (`≈ 43.6164°`) by more than `0.28°` (`+0.293°` at `arccos(67/93)`).
- Scope note: this closes the analytic, geometric-inscribed, and
  combinatorial-degree components of the improved `N = 9` lower bound with
  standard axioms `[propext, Classical.choice, Quot.sound]` only. Constructing
  a `SphericalInscribedTriangulation` from an arbitrary `Covers b x`
  configuration (3D convex hull facet structure and Euler count `F = 2N - 4`)
  remains open, as tracked in `COVERING_GLOBAL_PLAN.md`.

## Increment: unconditional `r(9) ≥ 43.9°` proof for `spherical-covering-9` (2026-12-02)

Baseline: `7fa0a8760f033d102f88ad1239bad75699469fee` (branch `agy`).

All remaining geometric bridges (P1–P7) were formalized and closed with zero
`sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`:

- **P1 (`LeanGeodesy/Spherical/IntegerDegreeBound.lean`)**: Proved
  `isoscelesAreaFunction_sum_eq_girard`, `face_count_eq_two_mul_sub_four`, and
  `SphericalInscribedTriangulation.mkOfAreaAndAngleSum`, deriving `F = 2N - 4`
  purely algebraically from the `4π` area sum and `2π` vertex angle sums
  without a general Euler characteristic library.
- **P2 (`LeanGeodesy/Spherical/InscribedTriangleGeometry.lean`)**: Proved
  `cos_sin_signedBaseAngle`, `sphericalInteriorAngle_on_circle`,
  `exists_inscribed_central_angles`, and `geometric_triangle_two_tangent_bounds`,
  connecting `signedBaseAngle` and `isoscelesAreaFunction` to geometric interior
  angles (`vertexInteriorAngleA/B/C`) and actual `surfaceAreaMeasure` uniformly
  across circumcenter-inside, on-edge, and outside cases.
- **P3 (`LeanGeodesy/Spherical/GeneralPositionReduction.lean`)**: Proved
  `exists_generalPosition_perturb`, `closedBall_subset_convexHull_of_acute_covering`,
  and `exists_generalPosition_covering_nine_lt_arccos`, perturbing any 9-cap
  covering of radius `≤ 43.9°` into a general-position covering of radius
  `< arccos(67 / 93)` with `0 ∈ interior (convexHull ℝ (range q))`.
- **P4–P6.1 (`LeanGeodesy/Spherical/ConvexHullTriangulation.lean`)**: Proved
  `facet_support_and_height` (`cos r ≤ h < 1`), `facet_unique_of_common_open_point`,
  `exists_facet_mem_openVertexSphericalTriangle` (a.e. covering of `S²` outside
  the null set `edgeGreatCircles q`), and
  `sum_surfaceAreaMeasure_facets_eq_four_pi` (total actual spherical measure
  equals `4π`).
- **P6.2–P7 (`LeanGeodesy/Spherical/VertexAngleSum.lean`, `LeanGeodesy/Spherical/LeapsInBounds.lean`)**:
  Proved `sum_vertexInteriorAngle_eq_two_pi` via 1D Lebesgue measure of
  disjoint tangent-circle sectors, assembled `SphericalInscribedTriangulation 9 (13 / 80)`,
  and deduced `covering_nine_lower_43_9` and the unfolded Mathlib-only external
  theorem `leaps_sphericalCovering_lower_nine_43_9`:
  `∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3), ((∀ i, ‖x i‖ = 1) ∧ ∀ y, ‖y‖ = 1 → ∃ i, angle (x i) y ≤ b * π / 180) → (439 / 10 : ℝ) ≤ b`.
- **P8 (`docs/research/SPHERICAL_COVERING_9_LOWER_43P9_DRAFT.md`)**: Recorded
  the novelty/literature audit, English mathematical proof summary, and draft
  external certificate YAML (held for human review prior to any external
  submission or Lean `v4.36.0` port).

### Verification record

- `lake build` in `LeanGeodesy.agy`: exit 0, 3917 jobs, 0 errors, 0 warnings.
- `LeanGeodesy/Axioms.lean`: all new public theorems (including
  `leaps_sphericalCovering_lower_nine_43_9`) guarded by `#guard_msgs` and
  depend only on `[propext, Classical.choice, Quot.sound]`.
- 4-repository `scripts/joint_check.sh` against local `LeanGeodesy.agy`,
  `LeanGeospatial`, `LeanComputationalGeometry`, and `LeanSpatialStatistics`
  (workdir `/home/yuiseki/Workspaces/tmp/spherical-covering-9-lower-43p9/joint-check`,
  under `MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=400%`): exit 0, 9377 jobs,
  `Joint` and `JointWorld` built cleanly.

## Increment: P0 submission package, P1 generic bridge, P2.1 `43.909°`, P3 general framework, and P4 Fejes Tóth bound (2026-12-02)

Baseline: `a121f77361939cc5451ca0bbc969cdd41ef52c5a` (branch `agy`).

- **P0 (Verification & External Submission Package)**:
  - Added `leaps_sphericalCovering_radicalLower_nine_43_9` (commit `e118f47`) matching `LeapsInBounds.SphericalCovering.RadicalLowerBound 9 [(439, 1)] 10` by `Iff.rfl`.
  - Ran clean-room clone + build (`2930` jobs) + `Iff.rfl` spec check + Lean kernel replay (`1582` declarations on top of `4540` base modules) + negative tests (false statement and custom axiom `bogusAxiom` rejected).
  - Finalized `docs/research/SPHERICAL_COVERING_9_LOWER_43P9_DRAFT.md` with formal Leaps YAML schema, audited English proof summary, quantitative comparison against both Fejes Tóth (1943) (`≈ 43.6164°`) and the Voronoi integer-$k$-gon bound (`≈ 43.8003°`), and draft PR text (held for human review / third-party attestation).
- **P1 (Generic Bridge for Arbitrary `N`)**:
  - Added `LeanGeodesy/Spherical/CoveringTriangulationBridge.lean` (`exists_generalPosition_covering_lt`, `triangulation_of_generalPosition_covering`, `covering_lower_of_no_triangulation`, `covering_lower_arccos_of_no_triangulation`, plus regression `covering_nine_lower_43_9_via_bridge`).
- **P2.1 (Sharper `N = 9` Bound from Existing Threshold)**:
  - Proved `covering_nine_lower_arccos_67_93` (`arccos (67 / 93) ≤ r`, zero margin loss), `leaps_sphericalCovering_lower_nine_43_909`, and `leaps_sphericalCovering_radicalLower_nine_43_909` (`43.909°`).
- **P3 (General Integer-Degree Framework)**:
  - Added `LeanGeodesy/Spherical/IntegerDegreeGeneral.lean` (`integer_degree_secant_le`, `no_triangulation_of_two_affine_bounds`, `covering_lower_arccos_of_two_affine_bounds`) for arbitrary `N ≥ 2` and `k : ℕ`, plus numerical exploration table in `docs/research/INTEGER_DEGREE_COVERING_BOUND.md` (clearly distinguishing unproved numerical ceilings from proved Lean theorems).
- **P4 (Classical L. Fejes Tóth Bound & `N = 6` Optimality)**:
  - Added `LeanGeodesy/Spherical/FejesTothBound.lean` proving `isoscelesAreaFunction_sum_le_equilateral` (all circumcenter locations), `fejesToth_covering_lower_bound` for all `N > 2`, and `covering_6_optimal` (global optimality of the regular octahedron for `N = 6`).
- **Verification**:
  - Full `lake build`: exit 0, `3920` jobs, 0 errors, 0 warnings; all new public theorems guarded in `LeanGeodesy/Axioms.lean` with `[propext, Classical.choice, Quot.sound]` only.
  - 4-repository `scripts/joint_check.sh` on the final codebase: exit 0, `9380` jobs, `Joint` and `JointWorld` built cleanly.
