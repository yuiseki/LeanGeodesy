# Cross-repository roadmap: mathematical foundations for constrained world generation

Goal: the mathematics needed to generate many *possible* worlds that obey the
principles of the real one (not one digital twin), as guardrails for
simulation-based training (domain randomization). No neural network,
renderer or physics engine is in scope.

## What kind of statement each library makes

| Kind of "impossible" or "unlikely" world | Where it is decided | Example in the libraries |
| --- | --- | --- |
| Mathematically impossible | a theorem or a counterexample | a "covariance" that is not PSD (`decay_not_psd`, `JointWorld.geodesicGaussian_not_psd`); a frame at the pole (`pole_frame_not_unique`) |
| Impossible under an adopted model | a constraint list chosen by the user | a scene violating `Geospatial.World.Valid` for its constraints |
| Statistically unlikely | a probability model | small mass under a Gaussian field (LeanSpatialStatistics) |
| Rare but possible | positive probability, not excluded | the support of a generator (`Randomization.valid_but_not_covering` shows support must be checked) |
| Deliberately unrealistic observation | a camera model choice | pure rotation, zero baseline, scale ambiguity (`pure_rotation_depth`, `image_scale`) |

Tobler's first law is treated as an assumption a model may adopt
(`DistanceDecay`), never as an axiom; it is independent of validity in both
directions (`decay_not_psd`, `cos_not_distanceDecay`).

## Libraries and ledgers

| Library | Responsibility | Ledger for this mission |
| --- | --- | --- |
| LeanGeodesy | Earth shape, local frames, area measure, sampling | `docs/COVERAGE_WORLD.md` |
| LeanGeospatial | scenes, constraints, free space, visibility | `docs/COVERAGE_WORLD.md` |
| LeanComputationalGeometry | rigid motions, cameras, meshes, 3-D predicates | `docs/COVERAGE_SPACE.md` (camera and mesh sections) |
| LeanSpatialStatistics | kernels, Gaussian fields, models, point patterns, randomization | `docs/COVERAGE.md` |
| joint (`joint/JointWorld`) | theorems needing several libraries | this file, below |

None of the four libraries imports another (LeanGeospatial's optional use of
LeanComputationalGeometry excepted); the joint libraries `joint/Joint`
(three libraries) and `joint/JointWorld` (four, built when
`LEAN_SPATIAL_STATISTICS` is set for `scripts/joint_check.sh`) are the only
places that import them together.

## Joint theorems (`joint/JointWorld`)

| # | Topic | Status | Main names |
| --- | --- | --- | --- |
| A | Spherical kernels: chordal Gaussian PSD, geodesic Gaussian not PSD | Complete (one explicit counterexample) | `chordalGaussian_psd`, `geodesicGaussian_not_psd` |
| B | Statistically generated terrain: barycentric interpolation, edge continuity, range, variance of interpolated random heights | Complete for one triangle pair | `interp_affine`, `interp_mem_Icc`, `interp_edge_agree`, `variance_interp` |
| C | Valid spatial geometry: scene validity under common motions | Partial | `common_motion_preserves`; mesh semantics and geometric decision procedures not connected yet |
| D | Georeferenced cameras: ECEF → ENU → camera isometry, epipolar consistency | Complete (normalized cameras) | `camCoords_dist`, `georeferenced_epipolar` |
| E | Aggregation and uncertainty: contiguity weights from regions | Partial | `intersectionWeights_props` |
| F | Constrained world generator (V1): frame, Gaussian heights, terrain, jittered obstacle valid a.s., nonconstant jitter map, observation | Partial (separate statements, superseded by G) | `frame_isometry`, `heights_law`, `jitter_base_valid`, `jitter_preserves`, `jitter_ae_valid`, `jitter_nontrivial`, `observation_consistent` |
| G | **Integrated world generator (V2)**: one `World` state (ENU origin, two-triangle terrain with four Gaussian vertex heights, two box obstacles placed on the generated terrain, ground, free space, camera pose and intrinsics, target) and one `generate : Ω → World`; validity, observation consistency and nondegeneracy proved for the same generated world | Complete for this minimal model (heights cover `ℝ⁴` in the sense of the support; obstacle jitters only stay admissible) | `generate_valid`, `generate_ae_valid`, `generate_observationConsistent`, `generate_nondegenerate`, `generate_heights_law_ne_dirac`, `generate_heights_support`, `obstacles_follow_terrain`, `downRot_eq_quatRot`, `terrainMesh_oriented_not_closed` (`joint/JointWorld/WorldV2.lean`) |
| F′ | Composed randomizers: clearance budget `2nδ < c` keeps disjointness for `n` steps of size `δ`, also almost surely; per-step bounds alone do not compose | Complete for disjointness constraints | `clear_moves`, `budget_valid`, `ae_budget_valid`, `drift_breaks` (`joint/JointWorld/Clearance.lean`) |

## What the earlier joint and library theorems actually state

Audit of names whose meaning could be read more strongly than the statement.

| Name | What it states | What it does not state |
| --- | --- | --- |
| `isPSDKernel_iff_exists_field` (LSS) | `C` is PSD iff for every finite list of locations some probability measure on `ℝⁿ` has covariances `C(sᵢ, sⱼ)` | a single random field indexed by all of `S`; that needs Kolmogorov extension |
| `isProjectiveMeasureFamily_kernelFamily` (LSS) | the centred Gaussian laws on finite sets of locations are consistent under restriction | existence of the projective limit measure |
| `geodesicGaussian_not_psd` (joint A) | `exp(−d²)` with `d` the great-circle distance is not PSD on the sphere (four points on a great circle) | anything about other scale parameters or other geodesic kernels |
| `jitter_preserves`, `jitter_ae_valid` (joint F) | admissible jitters keep the cube inside the domain, deterministically and almost surely under any law supported in the admissible cube | anything about terrain, cameras or the joint world |
| `jitter_nontrivial` (joint F) | the jitter **map** is not constant (`jitter 0 ≠ jitter e₀`) | nondegeneracy of any **law**; see `Randomization.nonconstant_but_degenerate` and G's `generate_nondegenerate` |
| `observation_consistent` (joint F) | the epipolar identity for an arbitrary point and arbitrary depths, including depth zero by Lean's `x / 0 = 0` | positive depth, visibility, or that the point belongs to a generated world; G's `valid_observationConsistent` states these |
| `clear_moves`, `budget_valid`, `ae_budget_valid` (joint F′) | `n` steps each moving points by at most `δ` keep clearance `c − 2nδ`, hence disjointness when `2nδ < c`; almost surely when the step lists satisfy this almost surely | containment, contact or other RCC8 relations; independence is not assumed and not needed |
| `quaternion_double_cover` (LCG) | `q` and `−q` induce the same conjugation `v ↦ q v q⁻¹` | that conjugation lands in `SO(3)`, that it is onto, or that the fibre is exactly `{q, −q}` |

## Verification boundary of the world generator (G)

| Kind of guarantee | What it covers here |
| --- | --- |
| Proved by the Lean kernel | every theorem named in row G, about the mathematical objects `World`, `Valid`, `generate`, `law`: validity for all heights and admissible jitters, almost sure validity, observation consistency of the same generated world, nondegeneracy and full support of the height law, terrain-dependent placement |
| Non-computational constructions | the Gaussian law `N(m, S)` (Mathlib's `multivariateGaussian`, defined through the matrix square root), the product law with the jitter law, supports and almost-sure statements; these are measures, not samplers |
| Checkable by executable procedures | the combinatorial mesh tests (`Meshes.Oriented`, `Meshes.Closed`), the exact rational triangle–triangle and ray–triangle tests (`triTriQ`, `rayTriQ`) and convex-hull membership (`Hull.InHull`) of LeanComputationalGeometry, all decided by `decide` on rational data |
| Depends on an external random number generator | that a program's samples follow `N(m, S)` and the jitter law; nothing about pseudo-random generators is proved |
| Depends on floating point | any implementation computing heights, square roots of covariance matrices, or projections in floating point; the proofs are over `ℝ` and the exact tests over `ℚ` |
| Depends on an external simulator | physics (stability of obstacles on terrain, contact), rendering, sensor noise; none is modelled |
| Needs real data | whether the covariance, the obstacle model or the camera placement resemble any real place, and whether training on such worlds transfers to real observations |

## Next steps (smallest first)

1. Conditional Gaussian laws: Mathlib now has independence of jointly
   Gaussian vectors with zero cross-covariance
   (`HasGaussianLaw.indepFun_of_covariance_eq_zero`), so the residual
   `X − ΣXY ΣYY⁻¹ Y` is independent of `Y`; from that, kriging = Gaussian
   process regression.
2. Kolmogorov extension (absent from Mathlib v4.34.0) to pass from the
   projective Gaussian family (`isProjectiveMeasureFamily_kernelFamily`) to a
   field on all of `S`.
3. Support of the V2 generator: the height law has full support when `S` is
   positive definite; with continuity of `generate` this gives coverage of
   the generator's range (`Randomization.range_subset_support_map`).
4. Schoenberg's theorem on the sphere and Gegenbauer expansions (with
   LeanGeodesy's Legendre material).
5. Poisson point processes and `K(r) = πr²`.
6. Volume of closed oriented meshes (the tetrahedron volume R6 is done).
