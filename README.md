# LeanGeodesy

Machine-checked mathematics behind geodesy and GIS, in Lean 4 with Mathlib.

Latitude, longitude, ellipsoidal height, map projections, distances, bearings
and coordinate reference systems are defined from first principles, and what
GIS software relies on is proved about them as theorems over the real numbers.
Nothing is evaluated in floating point, and the library has no `sorry`, no
`admit` and no `axiom` of its own (see [Axiom audit](#axiom-audit)).

The full, layer-by-layer account is in [docs/REFERENCE.md](docs/REFERENCE.md).

What map tile specifications leave open is explained in two texts, without Lean:
[for everyone](docs/tile-specifications/for-everyone.md) and
[for web map and GIS developers](docs/tile-specifications/for-map-developers.md)
(Japanese:
[専門外の方向け](docs/tile-specifications/for-everyone.ja.md),
[開発者向け](docs/tile-specifications/for-map-developers.ja.md)).

## Why LeanGeodesy?

### For GIS practitioners

The library answers questions like these with theorems you can read from the
definitions up:

- Why does Web Mercator distort area, and by how much?
- Why are rhumb lines straight on a Mercator map?
- Why does a great-circle route differ from a constant-bearing route?
- What does an azimuthal equidistant projection preserve, and why is a
  buffer drawn with it exact?
- How is a datum transformation different from a map projection?
- What do latitude, longitude, ellipsoidal height, ECEF and a CRS mean?

Everyday formulas, such as the haversine distance, the rhumb-line distance,
Web Mercator's tile resolution or the UTM scale factor, appear as theorems
with their assumptions stated.

### For Lean and mathematics users

Geodesy is a compact piece of classical differential geometry with concrete
numbers attached. The library:

- embeds a reference ellipsoid in ℝ³ with geodetic latitude and longitude as
  coordinates;
- derives the first fundamental form from the partial derivatives of that
  embedding;
- obtains length, speed, angle and the area element from that one metric;
- combines it with a projection's derivative to describe local distortion,
  Tissot's indicatrix and conformality;
- combines the embedding with the geodesic condition to derive the affine
  geodesic equations in both coordinates;
- adds rotational symmetry to derive Clairaut's relation.

The geodesic equations and Clairaut's relation are not derived from the first
fundamental form alone: the proofs are extrinsic, using the embedding in ℝ³
and coordinate computation, not an intrinsic Koszul formula or Levi-Civita
connection.

## One mathematical spine

```
ReferenceEllipsoid (a, f)
  → M(φ), N(φ)                       radii of curvature
  → ∂r/∂φ, ∂r/∂λ                     tangents of the embedding in ℝ³
  → FirstFundamentalForm             E = M², F = 0, G = (N cos φ)²
       ├→ length / speed             ds² = M² dφ² + (N cos φ)² dλ²
       ├→ angle                      cos θ = g(u, v) / √(I(u) I(v))
       ├→ area element               dA = M N cos φ dφ dλ
       └→ projection distortion
              + projection derivative
              → h, k, Tissot, conformality, area scale

FirstFundamentalForm + E′, G′
  + embedded acceleration / geodesic condition
  → affine geodesic equations (latitude and longitude)
       + rotational symmetry
       → Clairaut relation
```

Separate lines of argument, not reduced to the first fundamental form:

```
spherical geometry in ℝ³           → great circles, central angle, shortest paths
Mercator + integration             → rhumb lines become straight lines
azimuthal projection + spheres     → centre distance and azimuth kept, exact buffers
integration and Lebesgue measure   → finite cell and buffer areas
ECEF / Helmert / CRS               → coordinate transformations and conversions
Web Mercator pixels + integers     → tile grid, quadtree, Morton and Hilbert orders
```

## What is actually proved?

A selection; [docs/REFERENCE.md](docs/REFERENCE.md) lists everything.

| Result | Theorem |
| --- | --- |
| `E = M²`, `F = 0`, `G = (N cos φ)²`, and `dA = M N cos φ dφ dλ` | `firstFormE_eq`, `firstFormG_eq`, `areaElement_eq` |
| Weingarten, Euler curvature `(cos² A) / M + (sin² A) / N ∈ [1 / N, 1 / M]`, `K = 1 / (M N)`, and Gauss's Theorema Egregium | `hasDerivAt_unitNormal_lat`, `normalCurvature_azimuth`, `normalCurvature_bounds`, `gaussianCurvature_eq_det`, `gaussianCurvature_eq_intrinsic` |
| A projection is conformal exactly when it multiplies the first fundamental form by `h²` | `isConformal_iff_firstForm` |
| Affine geodesics on the ellipsoid are exactly the solutions of the latitude and longitude equations | `isGeodesic_iff_equations` |
| Clairaut: `N cos φ sin A` is constant along a geodesic | `clairaut` |
| The great-circle arc is the shortest curve on a sphere | `angularLength_greatArc_le` |
| Constant bearing on the sphere is a straight line on Mercator | `constantBearing_iff_mercatorLine` |
| Lambert's cylindrical projection keeps the area of every latitude-longitude cell | `lambertCylindrical_preserves_cellArea` |
| EPSG:4326 geographic 2D and EPSG:3857 convert back and forth as a bijection | `webMercatorEquiv` |
| On and outside the ellipsoid (`0 ≤ height`), `toECEF` uniquely determines latitude and height everywhere, and is injective off the poles | `lat_height_eq_of_toECEF`, `toECEF_injective_off_poles` |
| Smooth curve length on the ellipsoid equals the integral of first-fundamental-form speed `√I(φ', λ')` | `EllipsoidCurve.curveLength_eq_integral_firstForm` |
| Polar stereographic is conformal up to the north pole, and UPS (`k₀ = 0.994`) keeps scale in `[0.994, 1)` on `[84° N, 90° N]` | `stereographic_isConformal`, `upsScale_bounds_84` |
| Mercator is a homeomorphism onto the plane, and Web Mercator one from the globe cut along the antimeridian onto the square; without the cut it is discontinuous | `mercatorHomeomorph`, `webMercatorHomeomorph`, `not_continuousAt_webMercatorX_antimeridian` |
| Web Mercator tiles at zoom `z`, quadtree paths of length `z` and Morton codes below `4^z` are in bijection | `tile_path_morton_bijective`, `mortonEquiv_eq_trans` |
| Morton and Hilbert are spatial orders: every quadtree subtree is one interval of indices; only Hilbert keeps consecutive tiles adjacent, with a computable, choice-free encoder | `SpatialOrder.subtree_eq_symm_interval`, `hilbertOrder_isAdjacentOrder`, `mortonOrder_not_isAdjacentOrder` |
| HEALPix is equal-area: the projection scales every measurable area by `3π/8`, and the `12 N²` pixels partition the sphere, each of area `4π/(12 N²)`, with the NESTED index dividing by 4 to the parent | `volume_image_proj`, `volume_spix`, `iUnion_spix`, `nest_succ_div_four` |
| S2, H3 and Morton keys: S2 cell ids are injective and every cell's descendants form one id range; H3 refines by aperture 7 with unique addresses, has 12 pentagons and `2 + 120 · 7^r` cells; 2D and 3D Morton codes turn box queries into one key range | `mem_range_iff`, `Aperture7.equiv`, `cellCount_eq`, `morton3_mem_box_range` |
| Tiles of equal area on the *ellipsoid*: the authalic latitude is a strictly increasing bijection, every zone keeps its area, and every HEALPix pixel cut by it has the `12 N²`-th part of the ellipsoid | `authalicLat_bijOn`, `integral_areaElement`, `ellipsoidArea_pixel` |
| The isometric latitude of the ellipsoid is conformal and a bijection onto the line; the formula programs use for the conformal latitude is right, and the usual iteration back is Newton's method | `hasDerivAt_isometricLat`, `isometricLat_bijOn`, `conformalTan_eq`, `conformal_newton_step` |
| Tile numbers through all zooms are used once each and leave no gaps (PMTiles); the HEALPix number `4 · 4^k + n`, which EqualTiles uses, is used once each, starts at `4`, and stays below `2^53` up to order 24 | `globalId_injective`, `exists_globalId`, `pmtilesId_injective`, `uniq_injective`, `uniq_numbersFit` |
| What a tile specification has to settle (one tile for each place, the tile above, 180 degrees, the poles), and who does: Web Mercator by rounding down does not, by wrapping it does but for the poles, which it does not show; the equal-area tiles do with `0 ≤ x < 1`, `0 < y ≤ 1` and the poles given away by hand | `Scheme.Sound`, `floorScheme_not_covers`, `worldScheme_sound`, `worldTile_pole`, `looseScheme_not_covers`, `sphereScheme_sound` |
| A PMTiles directory is read back from its bytes, and its look-up is right when no run reaches into the next entry; without that a tile may be lost | `decodeDir_encodeDir`, `find_iff`, `overlap_lost`, `find_two_levels` |
| Neighbouring vector tiles round a shared point to the same place when halves go up, or to even with an even grid; cutting digits off never does, but on the grid | `round_neighbour`, `evenRound_neighbour`, `cut_neighbour_iff` |
| The columns of a MapLibre tile give back any mixture of the six kinds of shape, in one form only, and moving the vertices never changes which ring is a hole | `MapLibre.decode_encode`, `MapLibre.encode_decode`, `MapLibre.decode_map` |
| A layer of a MapLibre tile (version 1) is read back from its bytes, whatever coding the writer chose for each stream, with FastPFOR, FSST and triangles | `MapLibre.readBody_of`, `MapLibre.readTile_of`, `MapLibre.readPacked_of` |
| The same for version 2 of the format, which is still experimental: nested values, heights, meshes and values for each vertex; and every good layer has bytes | `MapLibre.Two.readBody_of`, `MapLibre.Two.readTile_of`, `MapLibre.Two.exists_body` |
| The trees that hold the triangles of a tile give them back, and their cycle is the outline of the triangles | `MapLibre.readForest_of`, `MapLibre.TriTree.sum_edges` |
| Rounding may take the area of an outer ring and leave its hole, which a reader then takes for a polygon; a ring with enough area keeps its sign | `outer_lost`, `hole_to_polygon`, `sign_kept` |
| Areas that share every border point keep no gap when their points are rounded, and no overlap when no triangle turns over; without a shared point there may be a gap | `no_gap`, `exactly_one_triangle`, `gap_without_node` |
| Leaving out an outer ring without area together with its holes keeps holes from becoming polygons, but may open a gap; it does not when all areas are triangles | `classify_prune`, `drop_quad_gap`, `drop_filling_gap`, `drop_triangles_no_gap` |
| Elevations stored as differences: the error stays within the tolerance at every level when predictions come from decoded tiles, and grows without bound when they come from the originals | `abs_height_sub_le`, `abs_chain_le`, `openLoop_error` |
| A carry-less range coder with adaptive models gives back exactly the symbols written | `RangeCoder.dec_of_enc`, `RangeCoder.enc_injective` |
| HEALPix faces in the coordinates `(x, y)` of the unit square: every point but the poles has one place with `0 ≤ x < 1`, `0 < y ≤ 1`; with `0 ≤ y < 1` instead, four meridians of the north cap are in no face and those of the south cap in two; the 24 edges match point by point | `exists_unique_face`, `halfOpen_misses`, `halfOpen_overlaps`, `glue_north` |
| The adaptive tables of the `hpxd` elevation format stay within what the range coder allows, and what is written for a tile determines all its numbers | `Adaptive.sum_bump_le`, `Adaptive.write_injective` |
| Elevation tiles are predicted from an ancestor at the right place, without rounding errors when the height step is a power of two; with steps of a tenth, 32 and 64 bits disagree | `Predict.sample_place`, `Exact.bilinear_exact`, `Exact.mean_exact`, `Exact.tenth_differs` |
| The authalic latitude is never farther from the equator than the geodetic one, and on the Earth by less than `0.0023` radians nearer | `authalicLat_shift`, `authalicLat_shift_earth` |

## What map projections keep and distort

On the sphere unless stated. "Local" means the scale factors at a point.

| Projection | Local angles | Area | Distance | Azimuth from a centre |
| --- | --- | --- | --- | --- |
| Mercator, sphere | kept between the poles (`mercator_isConformal`) | enlarged by `sec² φ` locally, and every cell north of the equator (`mercator_enlarges_cellArea`) | scale `sec φ`: 1 on the equator, 2 at 60° (`scaleFactor_60`) | not kept: 45° N 0° to 45° N 90° E (`mercator_not_preserves_azimuth`) |
| Web Mercator, WGS 84 | not kept: meridian stretched 1.00674 times the parallel at the equator (`wgs84_equator_scale_ratio`) | enlarged at every latitude (`webMercator_areaScale_gt_one`) | not examined | not kept: same example (`webMercator_not_preserves_azimuth`) |
| Lambert cylindrical equal-area | not kept off the equator (`lambertCylindrical_not_isConformal`) | kept locally and for every latitude-longitude cell (`lambertCylindrical_preserves_cellArea`) | scale `cos φ` on meridians, `sec φ` on parallels | not examined |
| Azimuthal equidistant, pole-centred | not kept off the pole (`azimuthalEquidistant_not_isConformal`) | not kept; every buffer of radius `0 < r < π R` enlarged (`azimuthalEquidistant_enlarges_buffer`) | kept from the centre (`azimuthalEquidistant_preserves_distanceFromCentre`) | kept from the pole only (`azimuthalEquidistant_preserves_azimuth`) |
| Transverse Mercator, sphere | kept for `|λ| < π/2` (`tm_isConformal`) | enlarged off the central meridian (`one_lt_tmScale`) | true scale only on the central meridian; UTM within `[0.9996, 1.00098)` within 3° (`utmScale_bounds`) | not examined |
| Polar stereographic / UPS, sphere | kept for `φ ∈ (-π/2, π/2)` (`stereographic_isConformal`) | enlarged off the north pole (`one_lt_stereographicScale`) | scale `2 / (1 + sin φ)`: 1 at pole, 2 at equator; UPS within `[0.994, 1)` on `[84° N, 90° N]` (`upsScale_bounds_84`) | kept from the north pole (`stereographic_preserves_azimuth`) |

## From GIS questions to theorems

| Question | Theorem |
| --- | --- |
| Why does Web Mercator distort area? | `webMercator_areaScale_gt_one` |
| Why is a rhumb line straight on Mercator? | `constantBearing_iff_mercatorLine` |
| How do a great circle and a rhumb line differ? | `greatCircleDistance_lt_rhumb_A_B` |
| Do the usual formulas for bearing and destination arrive? | `course_bearing`, `direction_dest` |
| Which point of a road is nearest on the sphere? | `angle_nearestOnArc_le` |
| Which area does a map library compute for a polygon? | `lonLatRingArea_eq_sum_band`, `lonLatRingArea_octant` |
| What does an azimuthal equidistant buffer mean? | `image_geodesicCircle`, `image_geodesicDisk` |
| What does conformal mean mathematically? | `isConformal_iff_firstForm` |
| Why do tile indices form a quadtree, and what do Morton and Hilbert orders guarantee? | `parent_tileOfPoint`, `morton_eq_interleave`, `hilbert_adjacent` |
| How is a datum transformation different from a projection? | `toPoint3D_transform` (through ECEF and Helmert) versus `webMercatorEquiv` (within one datum) |

## Scope

Solving for ellipsoidal geodesics (existence, the direct and inverse
problems, geodesic distance), published transformation parameters, CRS
registries, the ellipsoidal transverse Mercator projection, ellipsoidal
rhumb lines, azimuthal projections centred off the pole, and projections other than those
above are not covered yet. The geodesic results use the embedding in ℝ³; an
intrinsic Levi-Civita connection is not formalised.

## Build

```
lake exe cache get
lake build
```

Lean `v4.35.0`, Mathlib `v4.35.0`.

API documentation is generated with [doc-gen4](https://github.com/leanprover/doc-gen4)
from the nested project in `docbuild/`, which keeps doc-gen4 out of the
library's own dependencies:

```
cd docbuild
lake build LeanGeodesy:docs
```

The site is written to `docbuild/.lake/build/doc/`; serve it over HTTP (for
example `python3 -m http.server` in that directory) rather than opening the
files directly.

[Lean Atlas](https://github.com/NyxFoundation/lean-atlas) in the nested
project `atlas/` draws the dependency graph with type and value edges told
apart, and its Lean Compass narrows a main theorem's dependencies to the ones
a reader must check. The main theorems are marked in
`atlas/LeanGeodesyAtlas/MainTheorems.lean`, so the library does not depend on
lean-atlas:

```
cd atlas
lake exe atlas-graph .lake/packages/lean-atlas/web/public/data/graph.json
lake exe atlas serve --no-generate --atlas-root ../.lake/packages/lean-atlas
```

The viewer runs at `http://localhost:5326`; it is a local tool and is not
published. `LeanGeodesy.lean` and
`LeanGeodesy/` in `atlas/` are links to the library, because lean-atlas finds
modules and sources relative to the working directory.

A [Verso](https://github.com/leanprover/verso) book in the nested project
`manual/` walks through the library in three parts, in reading order: the
Earth as an ellipsoid (ellipsoid geometry, differential geometry,
projection, geodesics), tiles (tile grid, quadtree, Morton and Hilbert
orders) and coordinate reference systems. Each declaration's signature and
docstring are taken from the built library:

```
cd manual
lake build
lake env lean --run LeanGeodesyManualMain.lean --output _out
```

The site is written to `manual/_out/html-multi/`. A Japanese companion,
`LeanGeodesyManualJa`, is written separately in Japanese around questions a
GIS engineer meets; Part I goes from the reference ellipsoid through the first
fundamental form to projection distortion, geodesics and Clairaut's relation,
and Part II from the tile grid to the quadtree, Morton and Hilbert orders and
subtrees as integer intervals. A second Japanese book, `LeanGeodesyBookYaruo`
("やる夫が Lean で学ぶ測地学"), tells the same story as a dialogue between a
GIS user and a mathematician, using two small block directives, `:::yaruo` and
`:::yaranaio`, and SVG figures through a `:::figure` directive (the SVGs are
generated by `manual/LeanGeodesyBookYaruo/figures-src/make_figures.py`). Both
show declarations through a `leanDecl` block command that
leaves the English docstring out:

```
lake env lean --run LeanGeodesyManualJaMain.lean --output _out-ja
lake env lean --run LeanGeodesyBookYaruoMain.lean --output _out-yaruo
```

The generator runs in the
interpreter; building it as an executable would compile Mathlib to native
code.

A [Verso Blueprint](https://github.com/leanprover/verso-blueprint) in the
nested project `blueprint/` lays out how the local distortion of map
projections follows from the reference ellipsoid, linking each step to the
declarations that prove it and drawing the dependency graph:

```
cd blueprint
lake exe vbp build
```

The site is written to `blueprint/_out/site/html-multi/`. A second blueprint
in `blueprint-yaruo/` tells the story from the reference ellipsoid to
Clairaut's relation as a Japanese dialogue, with fourteen nodes; it pins the
same shared packages and is built the same way.

The book, its Japanese companions (`/manual-ja/`, `/book-yaruo/`), the
blueprints (`/blueprint/`, `/blueprint-yaruo/`) are published at
<https://yuiseki.github.io/LeanGeodesy/> by `.github/workflows/pages.yml` on
every push to `main`.

## Axiom audit

`LeanGeodesy/Axioms.lean` pins the main theorems to Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`, which come in through
Mathlib's real numbers) with `#guard_msgs`. Adding an axiom or leaving a
proof unfinished changes the printed axioms and fails `lake build`. CI also
rejects any `sorry` or `admit` in the sources, and any reference to the EPSG
labels outside `CRS/EPSG.lean`.

## Reference

The detailed account of every layer and the list of files are in
[docs/REFERENCE.md](docs/REFERENCE.md).

Which computable definitions (the Morton and Hilbert codes of tiles) could
later be compiled to Rust with lean-rs, which theorems would then describe
the Rust functions, and what that would not guarantee (anything over `ℝ`)
are in [docs/LEAN_RS.md](docs/LEAN_RS.md).
