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
| F | Constrained world generator: frame, Gaussian heights, terrain, jittered obstacle valid a.s. and non-degenerate, observation | Partial (small fixed world) | `frame_isometry`, `heights_law`, `jitter_base_valid`, `jitter_preserves`, `jitter_ae_valid`, `jitter_nontrivial`, `observation_consistent` |
| F′ | Composed randomizers: clearance budget `2nδ < c` keeps disjointness for `n` steps of size `δ`, also almost surely; per-step bounds alone do not compose | Complete for disjointness constraints | `clear_moves`, `budget_valid`, `ae_budget_valid`, `drift_breaks` (`joint/JointWorld/Clearance.lean`) |

## Next steps (smallest first)

1. Signed volume of a tetrahedron as Lebesgue measure (LeanComputationalGeometry R6), then
   volume of closed oriented meshes.
2. Kolmogorov extension (absent from Mathlib v4.34.0) to pass from the
   projective Gaussian family (`isProjectiveMeasureFamily_kernelFamily`) to a
   field on all of `S`.
3. Conditional Gaussian laws, for kriging = Gaussian process regression and
   for conditional independence in GMRFs.
4. Schoenberg's theorem on the sphere and Gegenbauer expansions (with
   LeanGeodesy's Legendre material).
5. Poisson point processes and `K(r) = πr²`.
6. A generator whose support is proved to cover a whole valid set, not only
   to stay inside it.
