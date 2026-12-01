# Spherical Girard theorem research ledger

Baseline: `94481c07b600fd994da1a56da34ede1dbae34f2e` (LeanGeodesy, 2026-12-02).

## Milestone status

| Item | Status | Lean result | Dependencies / notes |
|---|---|---|---|
| G1 triple-hemisphere measurability | Complete | `measurableSet_hemisphereTripleIntersection`, `measurableSet_openHemisphereTripleIntersection` | Existing hemisphere measurability |
| G1 boundary is null | Complete | `surfaceAreaMeasure_hemisphereTripleIntersection_sdiff_open_zero` | Boundary lies in three great circles |
| G1 open/closed measure equality | Complete | `surfaceAreaMeasure_hemisphereTripleIntersection_eq_open` | Finite surface measure |
| G1 antipodal invariance | Complete | `surfaceAreaMeasure_hemisphereTripleIntersection_antipode` | `LinearIsometryEquiv.neg` and measure invariance |
| G2 inclusion-exclusion | Complete | private `surfaceAreaMeasure_real_triple_inclusion_exclusion` | Real conversion justified by finiteness |
| M1 triple-hemisphere area | Complete | `surfaceAreaMeasure_hemisphereTripleIntersection` and `_ennreal` | No assumptions on the three unit normals |
| M1 spherical perimeter bound | Complete | `geoDist_sum_le_two_pi` | Follows from M1 and measure nonnegativity |
| M2 vertex-defined triangle | Complete | `vertexSphericalTriangle`, `openVertexSphericalTriangle`, `IsPositiveSphericalTriangle` | Positive orientation and nonzero edge-cross conditions are explicit |
| M2 tangent angles | Complete | `sphericalInteriorAngle`, `vertexInteriorAngleA/B/C` | Angles are defined from tangent vectors, not from the area formula |
| M2 angle/normal relation | Complete | `sphericalInteriorAngle_eq_pi_sub_normalGeoDist` | Proved by cross-product inner-product identities |
| M2 Girard theorem | Complete | `surfaceAreaMeasure_vertexSphericalTriangle_girard` and `_ennreal` | Actual surface measure of the closed three-hemisphere intersection |
| M2 open/closed region | Complete | `measurableSet_openVertexSphericalTriangle`, `surfaceAreaMeasure_vertexSphericalTriangle_eq_open` | Boundary contained in three great circles, hence null |
| Octant regression | Complete | `surfaceAreaMeasure_octant_girard` | Three right angles and area `π/2` |
| LeanComputationalGeometry correspondence | Not started | — | Optional integration, no dependency added |

## Exact M1 statement

For all `u v w : UnitSphere`,

```lean
(surfaceAreaMeasure (hemisphereTripleIntersection u v w)).toReal =
  2 * Real.pi - geoDist u v - geoDist v w - geoDist w u
```

The region is the actual intersection of three closed hemispheres. Its area is not defined by the right-hand side. The proof uses finite-measure inclusion-exclusion, the existing lune area theorem for the three pairwise intersections, and equality of the complementary region's measure with the antipodal triple intersection.

## Exact M2 statement

`IsPositiveSphericalTriangle a b c` requires the positive scalar triple
product and nonzero cross products for all three edges. The edge normals are
the normalized cyclic cross products. The angles are independently defined as
the inner-product angles between the projected tangent vectors at each vertex.

```lean
(surfaceAreaMeasure (vertexSphericalTriangle a b c h)).toReal =
  vertexInteriorAngleA a b c + vertexInteriorAngleB a b c +
    vertexInteriorAngleC a b c - Real.pi
```

The ENNReal theorem states equality with `ENNReal.ofReal` of that same excess.
The proof derives each angle as `π` minus the geodesic distance between the
adjacent inward normals, then applies M1. The octant test separately proves
each angle is `π / 2` and the measured area is `π / 2`.

## Verification

The targeted build of both new modules and `LeanGeodesy.Axioms` passed (3,907
jobs); the full `lake build` passed (3,908 jobs). The four-repository joint
check passed (9,369 jobs, exit 0), including `Joint.Axioms`, `JointWorld.Axioms`,
and rejection of the checker’s deliberate false statement. Logs and the
isolated scratch build are under `/home/yuiseki/Workspaces/tmp/spherical-girard/`.
The audited public statements depend only on
`[propext, Classical.choice, Quot.sound]`.

The triangle is the actual intersection of the three inward closed hemispheres
whose normals are the normalized cyclic cross products. It is defined under a
positive determinant condition and explicit nonzero edge-cross conditions.
Each angle is independently defined as the inner-product angle of the two
tangent vectors at that vertex. The proof then establishes that this angle is
the supplement of the distance between the two adjacent inward normals.

## Mathematical status and scope

M1 and M2, including the axis-octant regression, are implemented. The
LeanComputationalGeometry `sphTriangle` bridge remains optional and was not added;
its directed orientation semantics still need a separate compatibility proof.
The Fejes Tóth argument still needs convex-hull facet structure, a spherical
triangulation/Euler count, and the fixed-circumradius area inequality. This work
does not establish those results.

The existing `ComputationalGeometry.sphTriangle` is oriented and its clockwise ordering selects the complementary side in general. Any eventual bridge must retain that orientation semantics.
