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
| Previous joint-check record | Complete | `a13-a18/logs/joint-check-final3.log`: 9366 jobs and success messages for `Joint`, `JointWorld`, and all four libraries. No elapsed time is printed in this log. |
| L1 hemisphere/lune foundations | Partial | `Spherical/Lune.lean`: hemisphere-cap equivalence, measurability, symmetry, open inclusion, boundary contained in two great circles and null, open/closed measure equality, and equal/opposite-normal cases. |
| L2–L3 standardization and longitude geometry | Not started | Need exact Mathlib API investigation before selecting proof route. |
| L4 area of longitude sectors | Not started | Compare circle Haar measure against rotational subdivision / rational approximation. |
| L5 general lune formula | Not started | Combine standardization and sector area; handle degeneracies. |
| L6 regression checks | Not started | Verify representative widths and invariance consequences. |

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

## Verification provenance correction

An earlier entry said the four-repository joint check still needed a clean
rerun. Inspection of the preserved `joint-check-final3.log` shows a successful
sequential run, including `Joint.Axioms`, `JointWorld.Axioms`, `Joint`, and
`JointWorld`, with 9366 jobs and the final shared-geometry completion messages.
The log does not include a wall-clock duration, so none is asserted here.
