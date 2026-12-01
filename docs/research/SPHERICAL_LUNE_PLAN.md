# Spherical lune area: research record

## Scope received

The task is to prove for unit normals `u v : UnitSphere`, with
`L(u,v) = {x | 0 ≤ ⟪u,x⟫ ∧ 0 ≤ ⟪v,x⟫}`, that

```text
surfaceAreaMeasure (L(u,v)) = ENNReal.ofReal (2 * (π - geoDist u v)).
```

The requested mathematical angle is the lune opening angle `π - geoDist u v`.
The work is to reuse the completed cap-area and great-circle results, establish
the measurable/set-theoretic foundations, and then prove the area formula.
Girard's theorem and the Fejes Tóth bound are explicitly out of scope.

## Prompt boundary

The supplied mission text ends during Priority 7, at the incomplete phrase
“ただし、次のミッションで利用”. No continuation was supplied. This record
preserves that boundary and does not infer additional requirements from it.
Priority 7 is therefore treated as optional future-work context only; it is
not part of the acceptance criteria for this task.

## Status

| Area | Status | Evidence / next action |
|---|---|---|
| L0 existing results | Complete | Cap formulas and great-circle nullity exist in `Spherical/CapAreaAll.lean`; measure invariance under `mapUnitSphere` exists in `SurfaceMeasure.lean`. Prior joint check was verified from its preserved log and rerun after this increment. |
| Previous joint-check record | Complete | The prior `a13-a18` check log verified 9366 jobs. The current angular-additivity run also rebuilt the four-library `Joint` and `JointWorld` projects successfully (9367 jobs); see the run record below. |
| L1 disagreement region | Complete | `Spherical/Lune.lean`: definition as `openSphericalLune u (antipode v)`, measurability, same/opposite-normal cases, endpoint measures, boundary-null tools. |
| L2 pair congruence and invariance | Complete | `exists_mapUnitSphere_eq_of_inner_eq`; disagreement measure invariance and dependence only on `geoDist`. |
| L3 standard semicircle | Complete | `luneArc`, inner-product identity, geodesic-distance identity. |
| L4 angular additivity | Complete | Positive-combination sign partition, great-circle exceptional set, separate `t = π` argument, `luneArcArea_add` on the closed interval. |
| L5 real-analysis linearity | Complete | `luneArcArea_nat_mul`, equal-subdivision formula, and floor-grid squeeze establish `luneArcArea_eq_two_mul` without assuming continuity. |
| L6 general lune formula | Complete | Real and ENNReal theorems are proved for all unit normals, including degenerate pairs. |
| L6 consequences | Complete | Normal-swap invariance, orthogonal invariance, and complementary half-hemisphere lune areas are proved. |
| L7 requested angle checks | Complete | Zero, π/3, π/2, 2π/3, and π opening angles are proved in `Spherical/Lune.lean`. |

## Mathlib API findings

Checked with a scratch Lean file under the task log directory:

- `Real.Angle` is definitionally `AddCircle (2 * Real.pi)`.
- `AddCircle.volume` is available from
  `Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean`; its total
  mass is `ENNReal.ofReal T`.
- `AddCircle.haarAddCircle` is the normalized Haar measure on the circle, from
  `Mathlib/Analysis/Fourier/AddCircle.lean`; `volume_eq_smul_haarAddCircle`
  relates it to periodic volume.
- Generic uniqueness is `MeasureTheory.haarMeasure_unique` in
  `Mathlib/MeasureTheory/Measure/Haar/Basic.lean`.
- `Circle` and `Real.Angle.toCircle` are not available under those names in the
  imported API. The angle type itself is already the additive circle.
- No existing theorem was found that directly identifies the pushforward of
  spherical surface measure under longitude with circle Haar measure.

## Current verified increment

- New module `LeanGeodesy/Spherical/Lune.lean` is imported from
  `LeanGeodesy.lean`.
- The exact lune-area theorem is **not yet proved**. In particular, reduction
  of a general pair of normals to a standard longitude sector and the sector
  area theorem remain open. The mission is not complete at this increment.
- `lake env lean LeanGeodesy/Spherical/Lune.lean` passed after development.
- `lake build LeanGeodesy.Axioms` passed (3902 jobs); guards confirm the new
  declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- Full `lake build` passed (3903 jobs; 3.78 s elapsed as reported by `/usr/bin/time`).
- Four-repository `scripts/joint_check.sh` passed after this increment
  (9367 jobs; `Joint`, `JointWorld`, both axiom targets, and the false-statement
  rejection check succeeded). The preserved run is
  `logs/joint-check-current.log`; the checked out repositories all pin Lean
  `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Logs are kept in `/home/yuiseki/Workspaces/tmp/spherical-covering-lune/logs/`.

## Angular-additivity route (2026-12-02)

The earlier longitude/Haar route is superseded for the current mission by the
operator's angular-additivity proof plan. The following increment is present in
`Spherical/Lune.lean` and was checked from the current source:

- `hemisphereDisagreement` is the one-sided strict sign-disagreement region,
  and equals `openSphericalLune u (antipode v)`.
- Its measurability, empty identical-normal case, opposite-normal hemisphere
  case, and the corresponding endpoint areas are proved.
- Orthogonal invariance of its measure is proved using
  `surfaceAreaMeasure_mapUnitSphere`.
- `exists_mapUnitSphere_eq_of_inner_eq` constructs a two-reflection
  orthogonal map taking any ordered unit-vector pair to another pair with the
  same inner product. Consequently its real area depends only on geodesic
  distance.
- `luneArc` parametrizes a standard great semicircle. Its inner-product and
  geodesic-distance formulas are proved.
- For `0 < s < t < π`, the intermediate normal is a positive linear
  combination of the endpoint normals. The induced sign partition holds off
  the three great-circle boundaries; those boundaries have measure zero.
- The corresponding measure additivity is proved, including a separate
  endpoint argument at `t = π`. This yields
  `luneArcArea_add` for nonnegative arguments with sum at most `π`, and
  `monotone_luneArcArea_on_Icc`.

Verification on this increment:

- `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- lake env lean LeanGeodesy/Spherical/Lune.lean`: exit 0.
- Same resource limits with `lake build LeanGeodesy.Axioms`: exit 0, 3902 jobs.
- The new `#print axioms` guards cover the pair-congruence, sign partition,
  boundary-null, and angular-additivity declarations. They report only
  `[propext, Classical.choice, Quot.sound]`.
- At this intermediate checkpoint, the real-analysis and final lune steps were
  still open; both are completed in the final verification entry below.

## Completed angular-additivity theorem (2026-12-02)

The preceding “not yet proved” note describes the earlier intermediate state;
the requested theorem is now proved in source:

```lean
theorem surfaceAreaMeasure_sphericalLune (u v : UnitSphere) :
    (surfaceAreaMeasure (sphericalLune u v)).toReal =
      2 * (Real.pi - geoDist u v)

theorem surfaceAreaMeasure_sphericalLune_ennreal (u v : UnitSphere) :
    surfaceAreaMeasure (sphericalLune u v) =
      ENNReal.ofReal (2 * (Real.pi - geoDist u v))
```

The first formula follows from the exact area `2 * geoDist` of the one-sided
sign-disagreement region, its equality with the open lune after replacing one
normal by its antipode, `geoDist_antipode`, and the already-proved equality of
open and closed lune measures. The ENNReal version follows by finite-measure
conversion through `toReal`/`ofReal`.

The area formula also proves invariance under swapping the normals and under
orthogonal transformations. The two lunes cut out by `v` and its antipode
partition the hemisphere with normal `u` up to their great-circle intersection,
so their areas sum to `2π`.

Final verification for this increment:

- Source compilation: `lake env lean LeanGeodesy/Spherical/Lune.lean`, exit 0,
  9.89 seconds in the final logged run.
- `lake build LeanGeodesy.Axioms`, exit 0, 3902 jobs; axiom guards report only
  `[propext, Classical.choice, Quot.sound]` for both final theorems and the
  angular-additivity/linearity chain.
- Full `lake build`, exit 0, 3903 jobs.
- Four-library joint check, exit 0, 9367 jobs, including `Joint`,
  `JointWorld`, both axiom targets, and rejection of the deliberately false
  statement. The pins were Lean `v4.35.0` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. The final rerun took 175.77
  seconds. Its preserved log is
  `/home/yuiseki/Workspaces/tmp/spherical-lune-angular-additivity/logs/joint-check-final2.log`.
- Local verification logs are preserved as `axioms-build.log` and
  `full-build.log`, with the source check in `lune-module-check.log`, in the
  same directory.

## Verification provenance correction

An earlier entry said the four-repository joint check still needed a clean
rerun. Inspection of the preserved `joint-check-final3.log` shows a successful
sequential run, including `Joint.Axioms`, `JointWorld.Axioms`, `Joint`, and
`JointWorld`, with 9366 jobs and the final shared-geometry completion messages.
The log does not include a wall-clock duration, so none is asserted here.
