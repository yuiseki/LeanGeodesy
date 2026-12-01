# Spherical covering lower-bound research ledger

This ledger tracks the formalization of general lower bounds for covering
`S²` by equal geodesic caps. Angles in LeanGeodesy are radians. A result is
marked complete only after its exact Lean statement and verification are
recorded here.

## Phase A: surface measure of spherical caps

| Step | Status | Statement / Lean result | Dependencies and verification | Blockers |
| --- | --- | --- | --- | --- |
| A0 | Complete (local baseline) | Audit existing definitions, toolchains, builds, and axioms | All four local `main` branches match `origin/main`; Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; Geodesy full build and Axioms target pass; 4-way `joint_check.sh` passes. Relevant definitions inspected in `Packing.lean`, `Covering.lean`, `Topology.lean`, `SurfaceMeasure.lean`, and `Projection/Buffer.lean`. | External PR/reference audit remains separate from this local baseline |
| A1 | Complete | The sphere's `ENNReal` surface measure is `ENNReal.ofReal (4 * π)`; the measure is finite, and every subset has finite measure bounded by the total | `surfaceAreaMeasure_univ_ennreal`, `surfaceAreaMeasure_isFinite`, `surfaceAreaMeasure_apply_le_univ`, `surfaceAreaMeasure_apply_lt_top`; proof reduces to `Measure.toSphere_apply_univ` and the exact 3D ball-volume formula | Cap measure is not yet computed |
| A2 | Complete | Closed caps are closed, compact, and measurable; open caps are open and measurable; distance level sets are measurable (`isClosed_closedCap`, `isCompact_closedCap`, `measurableSet_closedCap`, `isOpen_openCap`, `measurableSet_openCap`, `measurableSet_geoDist_eq`) | Reuse `continuous_geoDist` from `Topology.lean`; axioms are guarded in `Axioms.lean` | Does not yet prove boundary measure zero |
| A3 | Complete | Closed/open caps and distance levels have their weak/strict inner-product descriptions (`closedCap_eq_inner`, `openCap_eq_inner`, `geoDist_eq_set_inner`); center reversal negates the inner product (`inner_antipode_center`) | Reuse `mem_closedCap_iff`, `geoDist_eq_arccos_inner`, and strict monotonicity of cosine on `[0, π]`; axioms guarded in `Axioms.lean` | The descriptions require radii in `[0, π]` as stated |
| A4 | Complete | `surfaceAreaMeasure_closedCap_center_independent`: for any two centers and any real radius, the closed caps have equal `surfaceAreaMeasure` | `isometryBetweenUnitSphere` uses Mathlib `Submodule.reflection_sub` to map one unit vector to the other; `geoDist_mapUnitSphere`, inverse-image equality, and `surfaceAreaMeasure_mapUnitSphere` give the measure equality. Four new declarations are guarded in `Axioms.lean` and use only `[propext, Classical.choice, Quot.sound]`. Target build passed (3897 jobs, 1.86 s); full build passed (3898 jobs, 1.87 s); direct `#print axioms` passed (2.77 s); four-repository joint check passed (9362 jobs, 171.17 s), including `JointWorld` and its axiom audit. Logs are in `/Workspaces/tmp/spherical-covering-foundations/a4/`. | No area formula is claimed yet; A6–A12 remain necessary for computing cap area |
| A5 | Complete | For measurable `A ⊆ UnitSphere`, its radial cone is measurable, lies in the open unit ball, excludes the origin, and `μ(A) = 3 · vol(K(A))` in `ENNReal` (`measurableSet_unitSphereRadialCone`, `radialCone_subset_openBall`, `zero_not_mem_radialCone`, `surfaceAreaMeasure_apply_eq_three_mul_volume`) | Reuse Mathlib `Measure.toSphere_apply'`; applies to arbitrary measurable sphere subsets | Real-valued conversion can be added when needed |
| A6 | Complete | `unitSphereRadialCone_mem_iff`, scaling/normalization lemmas, `unitSphereRadialCone_closedCap_eq`, and `unitSphereRadialCone_northPole_eq`; also origin and unit-radius exclusion | Uses existing `unitSphereHomeomorph`, `radialCone`, `poles2`, `mem_closedCap_iff`, and Mathlib `norm_smul_inv_norm`. Fourteen declarations pass direct `#print axioms`, each with only the standard three axioms. Target build/Axioms passed (3898 jobs, 1.65 s); full build passed (3899 jobs, 1.66 s). Logs: `/Workspaces/tmp/spherical-covering-radial-cartesian/`. | None for the requested A6 results |
| A7 | Complete | `volume_eq_lintegral_horizontalSection`: every measurable `K ⊆ E3` has volume equal to the ENNReal integral of its planar horizontal-section volumes; `E3 ≃ E2 × ℝ` and its inverse are continuous and preserve product volume | `splitE3`, `continuous_splitE3`, `continuous_splitE3_symm`, `splitE3_norm_sq`, `measurePreserving_splitE3`, `measurableSet_horizontalSection`, `volume_eq_lintegral_horizontalSection`; coordinate unit cube volume is exactly 1, and `horizontalSection_unitBall_eq` gives the open-ball sections. API details are in `SPHERICAL_COVERING_CARTESIAN_VOLUME_API.md`. Target and full builds passed; direct axiom audit and guards show only `[propext, Classical.choice, Quot.sound]`. Four-repository joint check passed (9364 jobs, 154.58 s), including `Joint` and `JointWorld` axiom audits. Logs: `/Workspaces/tmp/spherical-covering-radial-cartesian/a7-*`. | Unit-ball section formula is recorded, but its one-dimensional integral is not evaluated here; cap-specific sections and area remain A8 onward |
| A8 | Complete | `capRadialRegion` sections are empty outside `0 < z < 1`, closed disks for `0 < z < k`, and open disks for `k ≤ z < 1`; `mem_horizontalSection_capRadialRegion_iff` records the exact membership conditions | Uses `splitE3_symm_norm_sq`, `splitE3_symm_height`, and exact squared-cone equivalences; standalone compilation passed | None for acute-cap sections |
| A9–A11 | Complete | `volume_capRadialRegion`: for `0 < k < 1`, volume is `ENNReal.ofReal ((2π/3) * (1-k))`; disk areas use Mathlib `volume_ball_fin_two`; indicator lintegrals are evaluated exactly | Explicitly handles the closed/open switch at `z=k`; target and full builds pass | No claim for degenerate thresholds `k=0` or `k=1` |
| A12 | Complete | `surfaceAreaMeasure_closedCap_acute_ennreal` and `_acute`: for every center and `0<a<π/2`, cap area is `2π(1-cos a)` | Center invariance + radial-cone volume relation + exact volume integral. Standard three axioms only | Other cap radii remain outside this theorem |
| A13 | Complete | `closedCap_zero_eq_singleton`, `surfaceAreaMeasure_closedCap_zero`, `surfaceAreaMeasure_singleton_zero`, `surfaceAreaMeasure_finite_zero` | Squeeze with acute caps and their area limit; finite sets by induction and null-union | None |
| A14 | Complete | `surfaceAreaMeasure_closedCap_half_ennreal`, great-circle nullity | Open hemisphere from inner approximation; closed hemisphere from opposite-cap complement | None for stated theorem |
| A15 | Complete | `capRadiusApprox`, `openCap_eq_iUnion_approx`, `surfaceAreaMeasure_openCap_acute_ennreal` | `tendsto_measure_iUnion_atTop` and continuity of cosine | No above-hemisphere application needed |
| A16 | Complete | `geoDist_antipode`, complementary-cap identities, obtuse branch of closed-cap formula | Arccos negation and finite-measure complement/addition | None for stated theorem |
| A17 | Complete | `closedCap_pi_eq_univ`, endpoint branch of the formula | `geoDist_le_pi` and total area | None |
| A18 | Complete | `surfaceAreaMeasure_closedCap_ennreal`, `surfaceAreaMeasure_closedCap`, `surfaceAreaMeasure_openCap_ennreal`, `surfaceAreaMeasure_openCap`, `surfaceAreaMeasure_geoDist_eq_zero`, and `surfaceAreaMeasure_openCap_eq_closedCap` | Piecewise radius analysis, complements, and `measure_sdiff`; core results are axiom-guarded | Finite-set nullity beyond singletons not separately exposed |

A5 was completed before A4 because the `Measure.toSphere_apply'` identity is
independent of moving a cap center by an orthogonal map. A4 now supplies the
center-independence needed to extend a north-pole cap-area calculation to any
center.

A6 uses the existing homeomorphism `unitSphereHomeomorph` to expose the
`UnitSphere` image in `unitSphereRadialCone`; no duplicate normalizing map was
needed for the existential characterization. The helper `normalizeUnitSphere`
is used only when converting a homogeneous inner-product inequality back to a
cap membership. The north pole reuses `poles2 0` from `Packing.lean`.

A7 uses finite-coordinate path B: convert `E3` to `Fin 3 → ℝ`, separate height
coordinate `2` with `piFinSuccAbove`, reorder the factors, then convert the
planar coordinates to `E2`. The split is equipped with a homeomorphism as well
as a measurable equivalence. `Measure.prod_apply_symm` gives the ENNReal
horizontal-section formula after this measure-preserving coordinate change.

## Phase B: area lower bound

| Step | Status | Result | Blockers |
| --- | --- | --- | --- |
| B1–B4 | Complete | Acute covering area inequality and `areaLowerBound_of_isCovering_acute` | Finite `measure_biUnion_finset_le`; repeated cap areas; `ENNReal.ofReal_le_ofReal_iff`; no disjointness assumption | Exact theorem is restricted to acute radii |
| B5–B6 | Complete | `areaLowerBoundAngle_bounds` and `areaLowerBound_of_isCovering`: for `n≥2`, arbitrary-radius covers obey `arccos (1-2/n) ≤ a` | For a hypothetical smaller radius, enlarge to the midpoint of `max 0 a` and the bound; use radius monotonicity and the acute result | None for finite configurations |
| B7 | Complete | `areaLowerBound_of_isCovering_all`, `areaLowerBound_le_coveringRadius`, `areaLowerBound_le_optimalCoveringRadius` for every `n≥1` | `n=1` uses the antipode; `n≥2` uses B5–B6; optimal bound specializes to the existing minimizing configuration | No degree conversion / Leaps in Bounds certificate (B9) |
| B8 | Partial | `areaLowerBoundAngle_one`, `_two`, and `_four` prove the bound angles are respectively `π`, `π/2`, and `π/3` | Exact Lean equalities are included and axiom-guarded | Asymptotics and monotonicity of the bound function not formalized |
| B9 | Not started | Translate to Leaps in Bounds degrees | Out of this increment's required scope | Requires checked external statement correspondence |

## Phase C: Fejes Tóth lower bound

Not started. The existing dependency analysis in `COVERING_GLOBAL_PLAN.md` remains
the current map of missing spherical triangulation, Euler, and triangle-area
lemmas.

## Verification and provenance

- Starting LeanGeodesy commit: `0f7ec1fe76e08335aebc4ac92302832a62445ac5`.
- A1 validation: `lake build LeanGeodesy.Spherical.SurfaceMeasure
  LeanGeodesy.Axioms` passed (3897 jobs); `lake build` passed (3898 jobs);
  four-repository `scripts/joint_check.sh` passed (9362 jobs). The four new
  A1 declarations are guarded in `LeanGeodesy/Axioms.lean` and depend only on
  `[propext, Classical.choice, Quot.sound]`.
- A1 commit: `1f72cdb17395453193051a63cbff312937a0ac22`.
- A2 validation: the direct source check, `lake build
  LeanGeodesy.Spherical.SurfaceMeasure LeanGeodesy.Axioms` (3897 jobs), and
  `lake build` (3898 jobs) passed without warnings. The theorem statements are
  guarded in `Axioms.lean` with only the standard three axioms.
- A2 commit: `3d0023acb899797ed7a188c9491fb22bf3c8d013`.
- No cap-area identity or boundary-null result is claimed by A2.
- A3 validation: `lake build LeanGeodesy.Spherical.Covering
  LeanGeodesy.Axioms` passed (3897 jobs), including five new axiom guards;
  `lake build` passed (3898 jobs), without warnings.
- A3 commit: `fd9730aa5ee5188ab8f935f8f773a16107467fa2`.
- A5 validation: direct source check passed; `lake build
  LeanGeodesy.Spherical.SurfaceMeasure LeanGeodesy.Axioms` passed (3897 jobs);
  `lake build` passed (3898 jobs); the 4-repository joint check passed (9362
  jobs). Axioms are guarded to the standard three.
- A5 commit: `3f539a3676f92b38d58fc068857925b8d5133d41`.
- A4 was completed after A5 using Mathlib's `Submodule.reflection_sub`; no hand-written Householder proof was needed. The generalized center-independence result holds for every real radius because it is purely a consequence of isometry invariance. Source build and direct axiom audit passed with only the standard three axioms. A4 commit: `a0ab3b1`.
- Four-repository compatibility was rechecked after A4: `joint_check.sh` passed for all four libraries and the `JointWorld` target (9362 jobs, exit 0, 171.17 s). Log: `/Workspaces/tmp/spherical-covering-foundations/a4/joint-build.log`.
- No cap-area identity or general covering lower bound is claimed by A1.

## Verification record: exact cap area and general area bound

- Base commit: `1a472794ad8dfc79ec6b9d20be7a2481759829f7`.
- Implementation: `LeanGeodesy/Spherical/CapArea.lean`.
- Target build: `lake build LeanGeodesy.Spherical.CapArea LeanGeodesy.Axioms`, exit 0; 3900 jobs (cached; 2.05 s in the logged run).
- Full build: `lake build`, exit 0; 3901 jobs (cached; 1.99 s).
- Direct `#print axioms` for the two A12 theorems and four B lower-bound theorems reports only `[propext, Classical.choice, Quot.sound]`; `Axioms.lean` guards the core public theorems.
- Reproduction logs: `/Workspaces/tmp/spherical-covering-radial-cartesian/logs/`.
- A8–A12 and B1–B7 are implemented. Four-repository compatibility: `scripts/joint_check.sh` passed with LeanGeospatial, LeanComputationalGeometry, and LeanSpatialStatistics; 9365 jobs; exit 0; elapsed 182.60 s after the source-level A8.13 correction. Both `Joint.Axioms` and `JointWorld.Axioms` built, and the deliberate false statement was rejected. Log: `/Workspaces/tmp/spherical-covering-radial-cartesian/logs/joint-check-final.log`.


## Verification record: A13 foundation (partial)

- Base commit: `27500850d011acdf9bc3db85ee547df3714ebf8d`.
- New module: `LeanGeodesy/Spherical/CapAreaAll.lean`.
- Implemented monotonicity/inclusion lemmas, radius-zero cap singleton equality,
  radius-zero cap and singleton measure zero, antipode distance identity, and
  complementary-cap set identities.
- Direct `lake env lean LeanGeodesy/Spherical/CapAreaAll.lean` passed after
  corrections (exit 0); API and failed-attempt logs are in
  `/Workspaces/tmp/spherical-covering-radial-cartesian/a13-a18/logs/`.
- The module is exported by `LeanGeodesy.lean`; axioms guards added for the two
  zero-measure results. Full target/full builds and joint check are pending.
- Continued development after the initial A13 commit establishes the acute/open
  cap approximation, the complete `[0, π]` ENNReal and real area formulas,
  equality of open/closed cap measures for all real radii, distance-level nullity,
  and great-circle nullity. The expanded axiom audit and final builds are recorded
  in the completion entry below.


## Verification record: A13–A18 cap-area completion

- Starting commit: `2cf99060927450e59ca0abab2009ea199c19e58d`.
- New work remains isolated in `LeanGeodesy/Spherical/CapAreaAll.lean`; A1–A12
  sources were not modified.
- Added results include `surfaceAreaMeasure_closedCap_ennreal` and its real
  version for `0 ≤ a ≤ π`; matching open-cap formulas; equality of open and
  closed cap measures for all real radii; nullity of all distance level sets;
  nullity of every great circle with nonzero normal; and the radius-zero,
  hemisphere, and antipode/complement lemmas.
- The open-cap formula for acute/hemispherical radii uses the increasing union
  of closed caps with radii `a*n/(n+1)` and Mathlib's
  `tendsto_measure_iUnion_atTop`. The obtuse formula uses the opposite open cap
  and the total measure of the sphere.
- The direct module compile, target build with axiom guards, and full repository
  build passed. The initial joint check encountered a transient `.olean` race while another
  target build ran; a sequential rerun then picked up an intermediate finite-set
  proof edit and failed to compile it. Both failures were isolated to the check
  run and corrected source state; a clean sequential rerun is still required.
  Final joint status was checked against `joint-check-final3.log`: the
  sequential run completed successfully (9366 jobs, exit 0; the log contains
  the successful `Joint.Axioms`, `JointWorld.Axioms`, `Joint`, and `JointWorld`
  targets and the four-library completion messages). This resolves the stale
  rerun note above. The run log does not itself record wall-clock duration, so
  no runtime is claimed here. The cap-area implementation was subsequently
  committed and pushed as `4c5e03d2b270ecd371c2637a4377387be7885f68`; the
  ledger-only provenance commit is `381b8dbcdb92e2d1c8847163316337d396f53120`.

## Spherical lune follow-up compatibility check

- After adding the exported `Spherical.Lune` foundations, the four-repository
  `scripts/joint_check.sh` was rerun in a fresh task work directory.
- Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
  matched across the four repositories.
- The check passed (9367 jobs, exit 0), including `Joint.Axioms`,
  `JointWorld.Axioms`, `Joint`, `JointWorld`, and rejection of the deliberate
  false statement. Log: `/home/yuiseki/Workspaces/tmp/spherical-covering-lune/logs/joint-check-current.log`.
- No elapsed wall-clock duration is claimed because the command was not wrapped
  with a timer.

- Implementation commit and push: `4c5e03d2b270ecd371c2637a4377387be7885f68`.
  The commit is on `main` and was pushed to `origin/main`.
