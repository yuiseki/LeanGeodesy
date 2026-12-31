# What tile specifications leave open

For people who work with web maps or GIS and know tiles, projections and vector
tiles. No knowledge of Lean, proofs or geodesy is needed.
[日本語](for-map-developers.ja.md) · [For everyone](for-everyone.md)

## Summary

1. For points exactly on a tile edge, implementations disagree on the Web Mercator
   tile number. We compared mercantile, the formula on the OpenStreetMap wiki and
   `gdal2tiles`. (Section 1)
2. mercantile 1.2.1 returns a column that does not exist for longitude
   179.999999999999. (Section 1)
3. PMTiles v3 has no sentence that forbids the ranges of directory entries to
   overlap. If they do, a reader may fail to find a tile that an entry covers.
   (Section 2)
4. MBTiles 1.3 does not require the index that would rule out two rows for the
   same tile. (Section 2)
5. If the faces of EqualTiles are read literally as `[0, 1)` in `x` and `y`, some
   points belong to no face and some to two. `0 ≤ x < 1`, `0 < y ≤ 1` settles
   this, once the two poles are assigned separately. This is about the text of the
   draft; the reference implementation did not lose the points we tried. (Section 3)
6. Mapbox Vector Tile 2.1 does not say how to round coordinates. If digits are cut
   off, the same point can differ by one unit between neighbouring tiles. (Section 4)
7. Even for a valid polygon, rounding can reduce the area of the outer ring to zero
   and leave the hole, which is then read as a polygon. We saw this in
   mapbox-vector-tile (Python), and in vector-tile-js when given the rounded rings.
   (Section 5)
8. If every point where areas meet is a vertex of all of them, rounding opens no
   gap. If the areas are triangles and none turns over, there is no overlap either.
   (Section 6)
9. Dropping areas that rounding flattened or turned over opens no gap if all areas
   are triangles. With four corners it can. (Section 6)
10. MapLibre Tile (MLT) tells outer rings and holes apart by counting rings, not by
    the sign of their area. So the format itself does not have the problem in 7. It
    comes back when a program that has decoded the tile goes by the sign again.
    (Section 7)
11. A layer of MLT is read back from its bytes, whatever coding of the specification
    the writer chose. This is proved for version 1 and for the experimental
    version 2. (Section 7)

These are statements about rules, texts and the inputs we tried. How often the
cases occur in published tiles has not been measured.

## Reading guide

Three kinds of statement appear below, and they are not interchangeable:

- **Proved**: a theorem in this repository, checked by Lean. It is about a rule
  written down in mathematics, with exact numbers and not floating point.
- **Text**: what a specification says or does not say.
- **Run**: what a program did when we ran it, with its version.

A proof about a rule is not a bug in a program. Where we say that a program does
something, we ran it, unless the text says that a reviewer did or that we only read
its source.

## 1. Points on tile edges

Put the world into the unit square and let `u` be the distance from the left
edge. Common ways to get the column at zoom `z`:

| Rule | Formula | On an inner edge | At `u = 1` (180° E) |
|---|---|---|---|
| floor | `floor(u * 2^z)` | the tile to the right | column `2^z`, which does not exist |
| ceil | `ceil(u * 2^z) - 1` | the tile to the left | the last column, but `u = 0` gives `-1` |
| clamp | floor, then limited to `0 … 2^z - 1` | right | the last column, though 180° W gives the first |
| wrap | floor of the fractional part of `u` | right | the first column, the same as 180° W |

**Proved.** Floor and ceil differ exactly on the edges, nowhere else. Flipping the
row between XYZ and TMS turns one rule into the other: computing a TMS row with
floor and flipping it is not the same as computing the XYZ row with floor when the
point is on an edge. Wrapping the column and clamping the row gives every place
one tile, keeps parents and children consistent, and treats 180° W and 180° E
alike. It does not settle the poles, which Web Mercator does not show.

**Run.** Latitude 0, zoom 2, tiles as `(column, row)` in XYZ:

| Longitude | mercantile 1.2.1 | OSM wiki formula | GDAL 3.9.2, `gdal2tiles` |
|---|---|---|---|
| 0 | (2, 2) | (2, 2) | (1, 2) |
| 90 | (3, 2) | (3, 2) | (2, 2) |
| 179.999999999999 | **(4, 2)** | (3, 2) | (3, 2) |
| 180 | (3, 2) | **(4, 2)** | (3, 2) |

The difference at 0 and 90 is a choice, not an error; a rule for tiling a raster
need not be the rule for looking up a point. Column 4 at zoom 2 does not exist.
The wiki formula, taken as it stands, gives it at 180. mercantile adds `1e-14`
before rounding down, so a point just short of 180° is pushed over the edge. The
affected strip is about 0.4 micrometres wide at the equator.

![Zoom 2 has columns 0 to 3. The point just short of 180 degrees gets column 4, and its quadkey is that of column 0.](column-past-the-edge.png)

The quadkey of that tile is `20`, the key of column 0, so the point ends up on the
other side of the world. The same happens to rows just inside the southern edge.
We found no earlier report and filed
[mercantile #161](https://github.com/mapbox/mercantile/issues/161).

**Proved.** This is not special to that number: whatever small amount is added
before rounding down, some points short of the end get a tile that does not exist.

*What to do:* name the rule, not only the extent of a tile. For lookups, wrap the
column and clamp the row, and use the same rule for writing and for reading.

## 2. PMTiles and MBTiles

**PMTiles v3.** A directory entry covers a run of tile ids. A reader takes the
last entry whose id is not above the one it wants, and checks whether its run
reaches that far.

**Proved.** This finds exactly what the entries say if no run reaches into the next
entry. Without that condition a tile can be lost. The same holds for the binary
search that readers use, and through leaf directories of any depth, if each leaf
entry has the id of the first tile of its leaf and no run reaches into the next
leaf.

**Text.** We found no sentence in the specification that forbids overlapping runs.

**Run.** `find_tile` of the Python package pmtiles 3.4.1, with one entry for ids 5
to 7 and one for id 6, returns nothing for id 7. We made this directory by hand;
we have not seen a writer produce one.

**MBTiles 1.3.** The specification says that the database MAY contain the unique
index on zoom, column and row. **Proved:** with unique keys a query has one
answer; without them two rows can answer the same query.

*What to do:* writers should keep runs apart and create the unique index.
Validators should check both.

## 3. Equal-area tiles (HEALPix, EqualTiles)

EqualTiles divides the globe into twelve square faces, following HEALPix, and each
face into a quadtree.

**Text.** The 0.1 draft gives the coordinates of a face as `[0, 1)` in both `x`
and `y`.

**Proved.** Read literally, this leaves four meridians near the North Pole, and
the pole itself, in no face, and puts four meridians near the South Pole in two.
The reason is that the faces do not all meet left edge to right edge. With
`0 ≤ x < 1` and `0 < y ≤ 1` every point except the poles has exactly one face.
The poles have to be given to a face by a sentence of their own.

**Run.** The reference implementation (`lib/healpix.ts` at `229c529`) does not
lose the northern points we tried: it moves `y = 1` just below 1. At the poles,
its answer depends on the longitude passed in:

| Place | Tile numbers at order 1 for longitudes 0, 90, 180, 270 |
|---|---|
| North Pole | 3, 7, 11, 15 |
| South Pole | 32, 36, 40, 44 |

healpy 1.20.1, a widely used HEALPix library, gives the same four tiles at each
pole from `ang2pix`, which takes a longitude. Its `vec2pix`, which takes a
direction, gives one: 3 at the North Pole and 32 at the South Pole. So "do what
HEALPix does" does not settle the poles.

**Run.** On edges inside a face the two also differ. The draft and the reference
implementation give the lower edge in `y` to a tile; healpy gives it the upper one.
At order 1 on the equator, for longitudes 0, 90, 180 and 270, EqualTiles answers
19, 23, 27, 31 and `vec2pix` 17, 21, 25, 29. Away from such edges we found no
difference: 4,000 random points and 8,000 points on the meridians between faces
had the same number at orders 0, 1, 8 and 16.

We proposed to settle both in the specification:
[EqualTiles #29](https://github.com/kenjiyoshidahome2026-bit/equaltiles/issues/29).

*What to do:* state which edges belong to a face, and name one tile for each pole.

## 4. Rounding in vector tiles

A vector tile stores whole numbers, usually 0 to 4096 across a tile. Geometry
near an edge is often stored in both neighbours, with a margin. A point at `x` in
one tile is at `x - 4096` in the next. Do both round to the same place?

**Proved.**

| Rounding | Same place in both tiles? |
|---|---|
| halves up (JavaScript `Math.round`) | always |
| halves to even (Python `round`) | yes, when the extent is even |
| halves away from zero (C `round`) | yes, except for exact halves |
| cutting off digits (`int()`, casts) | only for points already on the grid |

Cutting off digits rounds towards zero, so it goes one way for positive numbers
and the other way for negative ones. A point in the left or top margin therefore
moves by one unit against the neighbour.

**Text.** MVT 2.1 does not name a rounding rule.

*What to do:* round with halves up. Do not cast to an integer.

## 5. A hole that becomes a polygon

![Left: a thin polygon with a hole. Right: after rounding, the outer ring is a line and the hole is a triangle.](hole-becomes-land.svg)

A polygon in MVT is an outer ring followed by its holes, told apart by the sign
of their area. Rounding can take the whole area of a thin outer ring and leave
the hole.

**Run.** This polygon is valid, and mapbox-vector-tile 2.3.0 (Python) encodes and
decodes it as the hole alone:

```python
from shapely.geometry import Polygon
import mapbox_vector_tile as vt

p = Polygon([(2.1, 0.5), (1.3, 3.2), (0.7, 3.0)],
            [[(1.0, 2.9), (1.5, 2.2), (1.2, 2.4)]])
options = {"y_coord_down": True}
data = vt.encode({"name": "x", "features": [{"geometry": p, "properties": {}}]},
                 default_options=options)
print(p.is_valid)  # True
print(vt.decode(data, default_options=options)["x"]["features"][0]["geometry"])
# {'type': 'Polygon', 'coordinates': [[[1, 3], [2, 2], [1, 2], [1, 3]]]}
```

By default the encoder does nothing about shapes that rounding made invalid. It
has a setting for them, `on_invalid_geometry`, with three ready-made choices:

| Setting | Result for this polygon |
|---|---|
| none (default) | the hole is read as a polygon |
| `on_invalid_geometry_raise` | an error |
| `on_invalid_geometry_ignore` | the shape is left out |
| `on_invalid_geometry_make_valid` | the hole is still a polygon |

The last one repairs the shape by the even-odd rule. The flat outer ring encloses
nothing, so the inside of the hole counts as filled.

![Three steps: a thin triangle with a hole; after rounding, the outer ring is a line; after the repair, the hole is a filled triangle.](hole-after-repair.png)

That rounding makes shapes invalid is known to the project:
[#45](https://github.com/tilezen/mapbox-vector-tile/issues/45) led to the setting
above, and [#100](https://github.com/tilezen/mapbox-vector-tile/issues/100), still
open, discusses the limits of the repair.
[#87](https://github.com/tilezen/mapbox-vector-tile/issues/87), "Outer rings
sometimes dropped", is also open; we do not know whether it has the same cause. We
found no report of a hole that is left as a polygon, so we added this example to
#100 in [a comment](https://github.com/tilezen/mapbox-vector-tile/issues/100#issuecomment-8253113323).

`classifyRings` of vector-tile-js 3.0.0 does the same with the rounded rings.
There the input is already bad: a reviewer who looked at the encoded numbers
found an outer ring with fewer points than MVT 2.1 requires. So the encoder is
the first place to repair this.

**How readers decide.** MVT 2.1 fixes the sign: positive is outer. Many readers
are more tolerant and take the first ring as the example of an outer ring. We
found this in the source of vector-tile-js, the MapLibre style specification,
Mapbox GL JS, OpenLayers and GDAL; vtzero uses the fixed sign. They treat rings
without area in different ways, and of these we ran only vector-tile-js.

**Proved.** A ring keeps its sign when its area is large enough. With lengths in
units of the grid, it is enough that twice the area exceeds the length of the
outline, measured along the axes, plus half the number of corners.

MapLibre Tile does not rely on the sign for this; see section 7.

## 6. Dropping spoiled rings can open a gap

The usual repair is to drop an outer ring, together with its holes, when rounding
left it without area or turned it over. **Proved:** no hole is then read as a
polygon. But for areas that share borders, such as land use or boundaries, there
is a second question: does the map still have no gaps?

**Proved.**

- If neighbours share every border point, rounding alone opens no gap. A
  T-junction, where one side has a point and the other does not, can open one.
- If all areas are triangles, dropping those without area or turned over opens no
  gap. What may remain is overlap.
- With four corners a gap can open.

![Left: four areas fill a rectangle. Right: after rounding and dropping the thin area, a gap is left.](gap-after-dropping.svg)

The orange area on the left is convex: `(0, 0)`, `(4.4, 3.6)`, `(6.6, 5.45)`,
`(0, 1)`. Rounded, it crosses itself. Its two lobes have opposite signs and the
total is negative, so a test of the sign drops it. But one lobe was covered by
nothing else, and that is the red gap.

*What to do:* put a shared point at every T-junction before rounding. Do not
judge a ring with more than three corners by the sign of its area alone: check
whether it crosses itself, and repair the area together with its neighbours, or
split it into triangles first.

## 7. MapLibre Tile (MLT)

MLT stores much the same features as MVT, but column by column. This section is
about maplibre-tile-spec at `ff9c566`. Version 1 is stable. Version 2 is
experimental: it can change without notice, and what follows may change with it.

### Outer rings and holes

**Text.** Both versions store how many rings each polygon has. The first is the
outer ring and the others are holes. Decoders MUST take the roles from this, not
from the winding. The winding is fixed as in MVT, but a ring without area may wind
either way.

**Proved.** The columns of version 1 give back every mixture of the six kinds of
shape, and each list of shapes has only one set of columns. Moving the vertices, by
rounding for example, never changes which ring is a hole.

**Run.** The problem of section 5 can still come back after decoding.

1. We wrote the rounded polygon of section 5 as a version 1 tile by hand. Its outer
   ring has no area and its hole winds the right way, so it does not break the rule
   about winding.
2. `@maplibre/mlt` 1.6.1 reads both rings as one polygon, as it should.
3. The source of MapLibre GL JS (`main` at `e5e2eb37b`) then passes the plain list of
   rings to `classifyRings`, which goes by the sign.
4. Given these rings, `classifyRings` of `@maplibre/maplibre-gl-style-spec` 27.7.0
   returns the hole as a polygon.

We also drew it. With a tile of this shape made by hand, MapLibre GL JS 6.23.1 fills the
hole, in `fill` and in `fill-extrusion`. If the polygon whose outer ring has no area comes
first in a MultiPolygon, the sound polygon after it is taken for a hole and is not
filled.

We have not found this in real tiles. None of the 160 MLT tiles of real data in
maplibre-tile-spec (about 416,000 polygon features) has such a polygon, and none of 62
tiles from Cosmotiler and Planetiler.

### Rounding

**Text.** We found no sentence in either version that names a rounding rule for
coordinates, so section 4 applies to MLT too. The extent in version 2 is always a
power of two, so rounding halves to even also agrees between neighbours. In
version 1 the extent may be odd, and then it can differ.

### Reading a layer back from its bytes

The same column can be written in many ways: differences, runs, FastPFOR,
dictionaries or FSST for strings, and more. The writer chooses for each column.

**Proved.** Whatever the writer chose, the whole layer is read back from its bytes.
So two different layers never have the same bytes. For version 2 this includes
heights, nested properties, 3D meshes, and values for each vertex or triangle. For
version 2 we also proved that every layer that meets the conditions, with numbers
that fit into 32 bits, can be written.

**Run.** The reader in the proofs can be run. We used the official test tiles to
check that we had not misread the specification.

| Version | Valid tiles | Malformed tiles |
|---|---|---|
| 1 | all 604 as expected | all 174 refused |
| 2 | all 792 as expected | 225 of 226 refused |

Some of the expected files leave out the triangles for drawing; there we checked only
their area. It was that of the shape except for five shapes, two in version 1 and three
in version 2, such as shapes that cross themselves. The last malformed tile claims more than two billion features in 22
bytes. Our reader ran out of memory before it could refuse it.

On 94 tiles of the whole world (version 1, written by Cosmotiler and Planetiler) we
also compared with `@maplibre/mlt` 1.6.1. Only two feature ids above `2^63` differed.
The cause was in `@maplibre/mlt`, and it
[has been fixed upstream](https://github.com/maplibre/maplibre-tile-spec/pull/2352).

### Rules that we found only in the test tiles

**Text.** The test tiles of version 2 contain two rules that we did not find in the
text:

- In a column of strings, text may follow the last string. (For strings that share
  prefixes, the text says that anything left over is refused.)
- A layer with only a MultiLineString without lines may be written in a layout that
  has no lengths of lines. The text only says that the geometry type MUST agree with
  the topology that the layout declares, and not what counts as agreeing.

From reading their source, the reference implementation (Rust) and the TypeScript one
both do what the test tiles say. The second rule is intended: without lines, a reader
never needs their lengths, as
[a change to the TypeScript decoder](https://github.com/maplibre/maplibre-tile-spec/pull/2301)
explains. The text of version 2 says that the Rust implementation is right where the
two disagree. So these are gaps in the text, not errors in the implementation.

*What to do:* readers should keep the roles of the rings until the shapes are drawn,
and not flatten the rings and judge them by the sign again. Writers should follow
sections 4 and 6: an outer ring that rounding turned over breaks the rule about
winding in MLT too. When you write a decoder, use the test tiles as well as the text,
and check the counts that a tile claims before you allocate memory for them.

## 8. Checklist

For a tile specification:

1. A rule that computes one tile from a point, not only the extent of a tile.
2. The two ends of the world, and the poles, each in a sentence.
3. Whether the parent of a point's tile is the tile of the point one zoom up.
4. Whether keys must be unique, and whether ranges may overlap.
5. How coordinates are rounded.
6. What a writer does with a ring that lost its area or turned over.
7. What tells an outer ring from a hole: the sign of the area, or something stored.

For an implementation, useful test inputs are: longitudes −180, 0, 180 and just
short of 180; both poles; a point on an inner tile edge; a point in the left
margin of a tile; a hole in a very thin polygon.

## 9. What we do not claim

- That any map service shows wrong maps. We have not measured how often these
  cases occur in published tiles.
- That all of this is new. Trouble with borders in floating point, winding that
  turns over, and the loss of topology by rounding ("snap rounding") are well
  known. What we add is the link from the text of a specification to a checked
  theorem and to a program that can be run.
- That the behaviour of the programs above is a violation of a specification.
  Where the text is silent there is nothing to violate.
- Anything about floating point. The theorems use exact numbers.
- That compression is right. The theorems about PMTiles and MVT start from the
  uncompressed bytes or numbers. For MLT we cover the codings inside the format, such
  as FastPFOR and FSST, but not gzip or the like around a whole tile.
- That our definitions of MLT match the text of its specification. We only tested
  this, with the test tiles.

Two AI agents from other providers reviewed the repository before this text was
written. They found one wrong description and some comments that said more than
the theorems, which have been corrected, and the counterexamples to the repair in
section 6.

## 10. Where to look

| Section | File | Theorems |
|---|---|---|
| 1 | [`Tiles/AxisRules.lean`](../../LeanGeodesy/Tiles/AxisRules.lean), [`Tiles/WorldRule.lean`](../../LeanGeodesy/Tiles/WorldRule.lean) | `floorIx_eq_ceilIx_iff`, `flip_floorIx`, `nudge_out`, `worldScheme_sound`, `worldTile_pole` |
| 2 | [`Tiles/Directory.lean`](../../LeanGeodesy/Tiles/Directory.lean), [`Tiles/RowTable.lean`](../../LeanGeodesy/Tiles/RowTable.lean) | `find_iff`, `overlap_lost`, `reads_of_keyed`, `two_answers` |
| 3 | [`HEALPix/Face.lean`](../../LeanGeodesy/HEALPix/Face.lean), [`HEALPix/SchemeSound.lean`](../../LeanGeodesy/HEALPix/SchemeSound.lean) | `exists_unique_face`, `halfOpen_misses`, `halfOpen_overlaps`, `sphereScheme_sound` |
| 4 | [`VectorTile/Seam.lean`](../../LeanGeodesy/VectorTile/Seam.lean) | `round_neighbour`, `evenRound_neighbour`, `awayRound_neighbour_iff`, `cut_neighbour_iff` |
| 5 | [`VectorTile/Winding.lean`](../../LeanGeodesy/VectorTile/Winding.lean) | `outer_lost`, `hole_to_polygon`, `sign_kept` |
| 6 | [`VectorTile/Cover.lean`](../../LeanGeodesy/VectorTile/Cover.lean), [`VectorTile/Drop.lean`](../../LeanGeodesy/VectorTile/Drop.lean) | `classify_prune`, `no_gap`, `gap_without_node`, `drop_triangles_no_gap`, `drop_quad_gap` |
| 7, version 1 | [`MapLibre/Topology.lean`](../../LeanGeodesy/MapLibre/Topology.lean), [`MapLibre/Layer.lean`](../../LeanGeodesy/MapLibre/Layer.lean) | `decode_encode`, `encode_decode`, `decode_map`, `readBody_of`, `IsBody.unique` |
| 7, version 2 | [`MapLibre/Layer2.lean`](../../LeanGeodesy/MapLibre/Layer2.lean), [`MapLibre/Store.lean`](../../LeanGeodesy/MapLibre/Store.lean) | `Two.readBody_of`, `Two.IsBody.unique`, `Two.readTile_of`, `Two.exists_body` |

`lake exe cache get && lake build` checks every proof in the library. You do not
have to read the proofs to use them: read the statement of a theorem and the
definitions it mentions, and see whether they say what you mean.

Specifications:
[MBTiles 1.3](https://github.com/mapbox/mbtiles-spec/blob/master/1.3/spec.md),
[PMTiles v3](https://github.com/protomaps/PMTiles/blob/main/spec/v3/spec.md),
[Mapbox Vector Tile 2.1](https://github.com/mapbox/vector-tile-spec/tree/master/2.1),
MapLibre Tile [version 1](https://github.com/maplibre/maplibre-tile-spec/blob/ff9c566/docs/specification/v1.md) and [version 2](https://github.com/maplibre/maplibre-tile-spec/blob/ff9c566/docs/specification/v2.md),
[EqualTiles](https://github.com/kenjiyoshidahome2026-bit/equaltiles/blob/229c52943c7aeb91a2485262c57a655286716305/SPEC.md).
