# LeanGeodesy reference

The layer-by-layer account of what the library defines and proves. The
[README](../README.md) gives the overview: why the library exists, its
mathematical spine, and a summary of what projections keep and distort.

## Layers

Each layer uses only the ones above it.

```
Angle
  ↓
Sphere / Ellipsoid            (Surface.lean)
  ↓
ReferenceEllipsoid
  ↓
WGS84
  ↓
GeodeticLatitude  GeodeticLongitude
  ↓
GeodeticCoordinate ── ECEFInverse ── Helmert
  ↓
Curvature ── MeridianArc
  ├─ FirstFundamentalForm ── Geodesic.Ellipsoid
  ↓
Projection.Mercator
  ↓
Projection.WebMercator        Geodesic
  ↓
Projection.Distortion ── Projection.Cylindrical ── Projection.TransverseMercator
  │                       └─ Projection.EqualArea   HEALPix (with Tiles.Morton)
  └─ Projection.Azimuthal (with Geodesic) ── Projection.Buffer
     Projection.Rhumb ── Projection.RhumbVsGreatCircle
  ↓
CRS (and CRS.Transformation, which uses ECEFInverse and Helmert)
```

`Geodesic` uses only the layers up to `GeodeticCoordinate` (and the sphere
point of `Projection.Mercator`), so it sits beside the projections.

### Angle

Coordinates are published in degrees, often as degrees, minutes and seconds,
while trigonometry works in radians. `degToRad` and `radToDeg` are inverse to
each other (`radToDeg_degToRad`, `degToRad_radToDeg`), additive and strictly
increasing, so converting never reorders or merges angles. `dms d m s` reads
degrees, minutes and seconds, and `dms_carry` proves that 60 minutes carry
into one degree and 60 seconds into one minute.

### Sphere and ellipsoid

Space is `EuclideanSpace ℝ (Fin 3)` (`E3`), with `vec3 x y z` for a point, and the
plane that projections draw on is `EuclideanSpace ℝ (Fin 2)` (`E2`), the same type as
LeanGeospatial's `Point2D`. A sphere
of radius `R` is the set of points at distance `R` from the centre. An
ellipsoid of revolution with equatorial radius `a` and polar radius `b` is

```
(x² + y²) / a² + z² / b² = 1
```

and `ellipsoid_self` proves that an ellipsoid with equal radii is exactly the
sphere of that radius. The rest of the library works on the ellipsoid, and
this is the bridge back to the spherical picture.

`SphereEllipsoid` makes the bridge explicit for unequal radii. The unit
sphere is a set (`sphere 1 = Metric.sphere 0 1`) and, separately, a type: the
library's `UnitSphere := {x : E3 // ‖x‖ = 1}` and Mathlib's subtype of the set
are homeomorphic by the identity on points (`unitSphereHomeomorph`). Scaling
by `R` maps the unit sphere onto the sphere of radius `R` (`sphereScale`,
distances times `R`). The linear map `axisScale a b = diag(a, a, b)` maps the
unit sphere onto the ellipsoid (`axisScale_image_metricSphere`), giving a
homeomorphism (`sphereEllipsoidHomeomorph`, `ReferenceEllipsoid.sphereHomeomorph`)
that moves distances by factors between `b` and `a`, both attained
(`dist_axisScale_bounds`, `dist_axisScale_equator`, `dist_axisScale_poles`), so
the ellipsoid is compact and connected like the sphere. This linear
correspondence keeps the *parametric* latitude, not the geodetic one: the
sphere point at latitude `β` goes to the ellipsoid point of parametric latitude
`β` (`axisScale_spherePoint`), the ellipsoid point of geodetic latitude `φ` is
the image of parametric latitude `arctan ((b / a) tan φ)`
(`ellipsoidPoint_eq_axisScale_spherePoint`), and for a flattened ellipsoid the
geodetic latitude is never kept strictly between the equator and the poles
(`axisScale_spherePoint_ne_ellipsoidPoint`). `StereographicMercator` writes the
polar stereographic projection through the Mercator ordinate,
`2 R exp (-y) (cos λ, sin λ)` (`stereographic_eq_mercator`, false at the pole
where Mathlib's `tan (π / 2) = 0`), and `ChordApprox` bounds the error of the
chord as an approximation of the arc on the unit sphere by `θ³ / 24`
(`geoDist_sub_chordDist_le`).

### ReferenceEllipsoid

A geodetic datum fixes its ellipsoid by two numbers, the semi-major axis `a`
and the flattening `f`. Everything else is derived:

| Quantity | Definition | Proved equal to |
| --- | --- | --- |
| polar radius `b` | `a (1 - f)` | |
| flattening `f` | field | `(a - b) / a` (`f_eq`) |
| first eccentricity squared `e²` | `f (2 - f)` | `(a² - b²) / a²` (`e2_eq`) |
| second eccentricity squared `e'²` | `e² / (1 - e²)` | `(a² - b²) / b²` (`ep2_eq`) |

`b_sq : b² = a² (1 - e²)` is the relation every later formula uses.
`isSphere_tfae` proves that `f = 0`, `b = a`, `e² = 0` and "the surface is
the sphere of radius `a`" are four ways of saying the same thing.

### WGS84

WGS 84, the datum of GPS, defines `a = 6378137 m` and
`1 / f = 298.257223563` (NGA.STND.0036, Table 3.1). With exact rational
arithmetic the library proves the derived values that tables usually just
list:

- polar radius `6356752.3142 m < b < 6356752.3143 m` (`wgs84_b_bounds`);
- `0.00669437999014 < e² < 0.00669437999015` (`wgs84_e2_bounds`);
- the Earth is flattened by between 21384 m and 21385 m (`wgs84_a_sub_b`).

GRS 80, the ellipsoid of ITRF-based datums such as Japan's JGD2011, has the
same `a` and `1 / f = 298.257222101`. `wgs84_b_sub_grs80_b` proves that the
two polar radii differ by between 0.1 mm and 0.2 mm, which is why the two
ellipsoids are interchangeable for mapping.

### GeodeticLongitude

Longitude wraps around: 190° east is 170° west. So a longitude is not a real
number but an angle modulo a full turn, which is Mathlib's `Real.Angle`.
Published longitudes pick one representative in `(-180°, 180°]`
(`toDegrees_mem`), and a value already in that range is read back unchanged
(`toDegrees_ofDegrees`). The antimeridian shows the convention: 180° east
and 180° west are the same longitude (`antimeridian`), and it is published
as 180 (`toDegrees_ofDegrees_neg180`).

### GeodeticLatitude

Latitude does not wrap, so it is a real number in `[-π/2, π/2]`. On an
ellipsoid there are two latitudes, and the one on maps is not the one seen
from the centre:

- the geodetic latitude `φ` is the angle between the equatorial plane and
  the ellipsoid's normal at the point, the direction a plumb line would hang
  if gravity were perpendicular to the ellipsoid;
- the geocentric latitude `ψ` is the angle between the equatorial plane and
  the line from the centre to the point.

In a meridian plane the point at geodetic latitude `φ` is

```
p = N cos φ,   z = N (1 - e²) sin φ,   N = a / √(1 - e² sin² φ)
```

with `N` the prime vertical radius of curvature. The library proves that

- this point lies on the meridian ellipse (`meridianPoint_mem`);
- the ellipse's normal there points in direction `(cos φ, sin φ)`, so its
  angle is indeed `φ` (`meridianNormal_eq`);
- its geocentric latitude satisfies `tan ψ = (1 - e²) tan φ`
  (`geocentric_tan`);
- on a sphere the two latitudes agree (`geocentric_tan_of_sphere`), and on a
  flattened ellipsoid `|tan ψ| ≤ |tan φ|`, so the geocentric latitude is
  never further from the equator (`abs_geocentric_tan_le`);
- `N = a` at the equator and `N = a² / b` at the poles
  (`primeVerticalRadius_zero`, `primeVerticalRadius_pi_div_two`).

### GeodeticCoordinate

A geodetic coordinate is a latitude, a longitude and an ellipsoidal height
`h`. It names a point in Earth-centred, Earth-fixed (ECEF) coordinates:

```
x = (N + h) cos φ cos λ
y = (N + h) cos φ sin λ
z = (N (1 - e²) + h) sin φ
```

The theorems say what makes these coordinates geodetic:

- at `h = 0` the point lies on the ellipsoid (`surfacePoint_mem`);
- the ellipsoid's normal there is a positive multiple of the unit vector `n`
  with elevation `φ` and azimuth `λ` (`gradient_eq`, `norm_normal`);
- the point at height `h` is `h` metres from the surface point along `n`
  (`toECEF_eq`), so height is measured along the normal, not towards the
  centre;
- on a sphere of radius `R` the point is `(R + h) n` (`toECEF_of_sphere`),
  at distance `R + h` from the centre (`norm_toECEF_of_sphere`).

### ECEFInverse

Going from an ECEF position back to latitude, longitude and height.

- The longitude is the argument of `x + y i` (`ecefLongitude_toECEF`).
- With `p = √(x² + y²)` the distance from the axis (`toECEF_p`), the
  latitude is a root of `p sin φ - z cos φ - e² N(φ) sin φ cos φ`
  (`latitudeResidual_toECEF`), the equation iterative methods solve, and
  given the latitude the height is
  `h = p cos φ + z sin φ - a √(1 - e² sin² φ)` (`height_eq`), with no
  division by `cos φ`.
- Every point of space has geodetic coordinates (`toECEF_surjective`): off
  the axis the latitude equation goes from `-p` at the south pole to `p` at
  the north pole, so it has a root by the intermediate value theorem, and
  the root with the height formula lands on the point; on the axis the point
  is straight above or below the north pole.
- On a sphere the inverse has the closed form latitude `arcsin (z / r)`,
  height `r - R` (`sphereInverse`), and it undoes `toECEF`
  (`sphereInverse_toECEF`).

That the latitude is unique for points above the ellipsoid is not proved.

### Helmert

Two reference frames place the Earth's centre, axes and metre slightly
differently, and ECEF positions in them are related by a Helmert
transformation `x' = t + s R x`, with `R` a rotation (a linear isometry of
determinant one).

- It multiplies all distances by `s` (`dist_apply`); two compose to a third
  (`comp_apply`) and each has an inverse (`inv_apply`, `apply_inv`).
- The seven-parameter form linearises the rotation as `v + r × v`
  (`smallRotation`). That is not a rotation: exactly
  `‖v + r × v‖² = ‖v‖² + ‖r × v‖²` (`norm_smallRotation_sq`), so lengths
  are kept only along the axis (`norm_smallRotation_eq_iff`), with
  `‖r × v‖² = ‖r‖² ‖v‖² - ⟪r, v⟫²` (`norm_cross_sq`). The stretch is at most
  `‖r‖² ‖v‖ / 2` (`norm_smallRotation_le`): for angles up to a microradian
  and points within 7000 km of the centre, at most 3.5 micrometres
  (`smallRotation_error_small`).

### Curvature

At a point of the ellipsoid the surface curves differently along the
meridian and across it. Across it the radius is `N`; along it the radius is

```
M = a (1 - e²) / (1 - e² sin² φ)^(3/2)
```

which the library derives rather than states: differentiating the meridian
point `(N cos φ, N (1 - e²) sin φ)` in `φ` gives `(-M sin φ, M cos φ)`
(`hasDerivAt_meridianPoint_fst`, `hasDerivAt_meridianPoint_snd`). In space
the tangent to the meridian has length `M`, the tangent to the parallel has
length `N cos φ`, and the two are perpendicular. Their ratio is
`N / M = (1 - e² sin² φ) / (1 - e²)` (`N_div_M`).

### FirstFundamentalForm

Distances, speeds, angles and areas on the ellipsoid are not separate
formulas: they all come from one metric, the first fundamental form. With
latitude `φ` and longitude `λ` as coordinates, its coefficients are the
inner products of the partial derivatives of the surface point, and since
those derivatives are the meridian and parallel tangents of `Curvature`,

```
E = M²,   F = 0,   G = (N cos φ)²        (firstFormE_eq, firstFormF_eq, firstFormG_eq)
```

`M` and `N cos φ` are the local rulers north-south and east-west. The
coefficients depend on the latitude only, with `E' = 2 M M'` and
`G' = -2 N cos φ M sin φ` (`hasDerivAt_firstFormE`, `hasDerivAt_firstFormG`). The metric
`g(u, v) = M² uφ vφ + (N cos φ)² uλ vλ` (`metric`) is symmetric, bilinear and
non-negative, and positive definite on the open latitudes
(`metric_self_eq_zero_iff`); at the poles `G = 0` (`firstFormG_pole`) and the
coordinates degenerate.

- Distance. The coordinate step `(dφ, dλ)` is the tangent vector
  `dφ ∂r/∂φ + dλ ∂r/∂λ` (`dr`), whose inner products are the metric
  (`inner_dr`), so the line element is
  `ds² = M² dφ² + N² cos² φ dλ²` (`norm_dr_sq`), and a curve
  `t ↦ (φ(t), λ(t))` has squared speed `M² φ'² + (N cos φ)² λ'²`
  (`speed_sq_curve`).
- Angle. The cosine of the angle between tangent vectors is
  `g(u, v) / √(I(u) I(v))` (`cos_angle_dr`); they are perpendicular exactly
  when `g(u, v) = 0` (`metric_eq_zero_iff`).
- Area. `√(E G - F²) = M N cos φ` (`areaElement_eq`), so
  `dA = M N cos φ dφ dλ`.
- Sphere. `M = N = R`, `ds² = R² dφ² + R² cos² φ dλ²` and
  `dA = R² cos φ dφ dλ` (`firstForm_ofSphere`, `areaElement_ofSphere`).

The earlier results are instances. The rhumb line's speed `R / cos α` is
the form of its coordinate velocity (`rhumb_speed_sq_eq_firstForm`), the
cell areas of `Projection.EqualArea` integrate the area element
(`sphereCellArea_integrand_eq_areaElement`), and a projection is conformal
exactly when it multiplies the first fundamental form by a scalar `h²`
(`isConformal_iff_firstForm`), for distortions built with
`LocalDistortion.ofEllipsoid`, whose reference lengths are `√E = M` and
`√G = N cos φ` and whose area scale is the Jacobian area over the area
element (`areaScale_ofEllipsoid`). The meridian arc is the curve length of the
meridian, moving at `√I(1, 0) = M` (`meridianArc_eq_curveLength`). This metric
is the common ground for projection distortion and for geodesics on the
ellipsoid (`Geodesic.Ellipsoid`). The radii of curvature `M` and `N` are in
`Curvature`; the second fundamental form, Weingarten equations, Euler curvature
and Gaussian curvature are in `SecondFundamentalForm`.

### SecondFundamentalForm

Against the outward unit normal `n = (cos φ cos λ, cos φ sin λ, sin φ)`
(`unitNormal`), differentiating `n` gives the Weingarten equations
`∂n/∂φ = (1 / M) ∂r/∂φ` and `∂n/∂λ = (1 / N) ∂r/∂λ`
(`hasDerivAt_unitNormal_lat`, `hasDerivAt_unitNormal_lon`), and pairing the
second derivatives of `r` with `n` gives `L = -M`, `M_II = 0`,
`N_II = -N cos² φ` (`secondFormL_eq`, `secondFormM_eq`, `secondFormN_eq`,
`secondForm_eq_LMN`). Along any curve on the ellipsoid, the outward normal
component of acceleration is `II(φ', λ')`
(`EllipsoidCurve.inner_acc_unitNormal`).

- Euler's curvature formula: at azimuth `A` (`azimuthStep`), the inward normal
  curvature is `(cos² A) / M + (sin² A) / N` (`normalCurvature_azimuth`),
  bounded by the principal curvatures `1 / N ≤ κ_n ≤ 1 / M`
  (`normalCurvature_bounds`, from `meridianRadius_le_primeVerticalRadius`).
- Gaussian curvature `K = (L N_II - M_II²) / (E G - F²) = 1 / (M N) = W⁴ / (a² (1 - e²)) > 0`
  (`gaussianCurvature_eq_det`, `gaussianCurvature_eq_W2`,
  `gaussianCurvature_pos`), equal to `1 / b²` at the equator and `b² / a⁴` at
  the poles (`gaussianCurvature_zero`, `gaussianCurvature_pi_div_two`).
- Mean curvature `H = (1 / M + 1 / N) / 2` and Gaussian radius `R_G = √(M N)`
  (`M ≤ R_G ≤ N`, `gaussianRadius_bounds`).
- Gauss's Theorema Egregium on the ellipsoid: off the poles,
  `K = -(1 / areaElement) · d/dφ ((d/dφ √G) / √E)`
  (`gaussianCurvature_eq_intrinsic`), determined by `E` and `G` alone.

### Geodesic.Ellipsoid

`IsGeodesic` is the condition for an affinely parametrised geodesic: the
acceleration in space has no component along the surface,
`⟨r'', ∂r/∂φ⟩ = 0` and `⟨r'', ∂r/∂λ⟩ = 0`, so it is purely normal, for a
curve given by latitude and longitude with its velocity `dr (φ', λ')` and
acceleration (`EllipsoidCurve`). Such curves have constant speed. The same
path traced at varying speed is a geodesic as a set but does not satisfy
`IsGeodesic`, since its acceleration then has a component along the
velocity.

- The longitude component of the geodesic equation comes from the first
  fundamental form. The velocity pairs with `∂r/∂λ` to `G λ'` with
  `G = (N cos φ)²` (`inner_vel_rLon`, from `inner_dr`), and because the
  ellipsoid is a surface of revolution the velocity is perpendicular to the
  rate of change of `∂r/∂λ` (`inner_velocity_deriv_parallelTangent`), so
  `⟨r'', ∂r/∂λ⟩ = d/dt ((N cos φ)² λ')` (`hasDerivAt_G_mul_lon'`).
- Clairaut's relation: along a geodesic `(N cos φ)² λ'` is constant
  (`clairaut_G_mul_lon'`), geodesics have constant speed
  (`geodesic_speed_const`), and with `sin A = N cos φ λ' / speed`
  (`sinAzimuth_eq`), `N cos φ sin A` is constant (`clairaut`).
- The latitude component comes from the same metric. With
  `M' = 3 e² sin φ cos φ M / (1 - e² sin² φ)` (`hasDerivAt_meridianRadius`),
  `E' = 2 M M'` and `G' = -2 N cos φ M sin φ` (`hasDerivAt_firstFormE`,
  `hasDerivAt_firstFormG`), the velocity pairs with the rate of change of
  `∂r/∂φ` to `½ E' φ'² + ½ G' λ'²` (`inner_vel_rLat'`), so
  `⟨r'', ∂r/∂φ⟩ = E φ'' + ½ E' φ'² - ½ G' λ'²` (`inner_acc_rLat`).

The affine geodesic equation on the ellipsoid, in both directions, with its
conservation law:

| | Equation | Theorem |
| --- | --- | --- |
| Latitude | `E φ'' + ½ E' φ'² - ½ G' λ'² = 0` | `geodesic_latitude_equation` |
| Latitude, Christoffel form | `φ'' + Γ^φ_{φφ} φ'² + Γ^φ_{λλ} λ'² = 0`, `Γ^φ_{φφ} = E'/2E`, `Γ^φ_{λλ} = -G'/2E` | `geodesic_latitude_equation_christoffel` |
| Longitude | `G λ'' + G' φ' λ' = 0`, that is `d/dt (G λ') = 0` | `geodesic_longitude_equation`, `hasDerivAt_G_mul_lon'` |
| Clairaut | `G λ'` constant; `N cos φ sin A` constant | `clairaut_G_mul_lon'`, `clairaut` |

- Conversely, where `φ' ≠ 0`, the two conservation laws give back both
  components (`isGeodesicAt_of_conserved`): constant speed forces
  `φ' ⟨r'', ∂r/∂φ⟩ = 0`.
- Where `φ' = 0` the conservation laws are not enough: a parallel run at
  constant speed satisfies both, but is a geodesic exactly when it is the
  equator (`parallelCurve_isGeodesic_iff`, `equator_isGeodesic`), since its
  acceleration, pointing at the axis, has a component along the meridian.
  The latitude equation shows the same thing: for a parallel it reduces to
  `-½ G'(φ₀) = N cos φ₀ M sin φ₀ = 0` (`parallelCurve_latitude_equation_iff`).

Existence of geodesics through a point in a given direction, the inverse
problem between two points, and geodesic distance on the ellipsoid are not
covered.

### MeridianArc

The distance along the meridian from the equator to latitude `φ` is
`m(φ) = ∫₀^φ M(ψ) dψ` (`meridianArc`). It has no closed form on an ellipsoid,
and geodetic software evaluates it by series; the library proves what the
integral says.

- `m` grows at rate `M` (`hasDerivAt_meridianArc`), so it is strictly
  increasing (`meridianArc_strictMono`), and it is odd (`meridianArc_neg`).
- On a sphere it is `a φ` (`meridianArc_of_sphere`).
- `M` runs from `b² / a` at the equator to `a² / b` at the poles
  (`meridianRadius_zero`, `meridianRadius_pi_div_two`,
  `meridianRadius_mem`), so `(b² / a) φ ≤ m(φ) ≤ (a² / b) φ` for `0 ≤ φ`
  (`meridianArc_bounds`).
- On a flattened ellipsoid `M` grows strictly towards the pole
  (`meridianRadius_strictMonoOn`), so a band of latitude of a given width
  is longer along the meridian the further it is from the equator
  (`meridianArc_band_lt`). On WGS 84 the first degree north of the equator
  is shorter than the last degree before the pole
  (`wgs84_first_degree_lt_last_degree`). Measuring exactly this, in Lapland
  and in Peru, is how the eighteenth century learned that the Earth is
  flattened.
- On WGS 84 the quarter meridian, from the equator to the pole, is between
  10001960 m and 10001975 m (`wgs84_quarterMeridian_bounds`). The metre was
  defined in 1791 as a ten-millionth of it, so the Earth turned out about
  0.02 % larger than intended. The proof squeezes `1 / s³`, with
  `s = √(1 - e² sin² ψ)`, between the second-order binomial series of
  `(1 - x)^(-3/2)` and that series plus `3 x³` (`inv_cube_bounds`, checked
  by factoring out `(1 - s)³`), and integrates the polynomials exactly with
  `∫₀^{π/2} sin² = π/4` and `∫₀^{π/2} sin⁴ = 3π/16` (`integral_poly_sin`,
  `quarterMeridian_bounds`).

### Projection.Mercator

Mercator keeps longitude as the easting and stretches latitude into the
northing `y = arsinh (tan φ) = ln (tan (π/4 + φ/2))` (`mercatorY`,
`mercatorY_eq_log_tan`). The library proves that

- `y` is a strictly increasing, odd bijection from the open latitudes
  `(-π/2, π/2)` onto the real line, inverted by the Gudermannian function
  `gd y = arctan (sinh y)` (`mercatorY_bijOn`, `gd_mercatorY`,
  `mercatorY_gd`);
- `y` tends to infinity at the pole, so the poles can never be drawn
  (`tendsto_mercatorY_pi_div_two`);
- its derivative is `sec φ` (`hasDerivAt_mercatorY`).

On a sphere of radius `R` the tangents to the meridian and the parallel
have lengths `R` and `R cos φ`; on the map their images have lengths
`R sec φ` and `R`. Both are stretched by `sec φ`, and since both pairs are
perpendicular, every direction is stretched by exactly `sec φ`
(`Geodesy.Projection.conformal` in `Projection/Mercator.lean`). That is what conformal means. Scale still grows with
latitude: distances double at 60° (`scaleFactor_60`) and areas quadruple,
which is why Greenland looks as large as Africa.

### Projection.WebMercator

Web Mercator (EPSG:3857), the projection of OpenStreetMap and most web maps,
applies the spherical formulas to WGS 84 latitude and longitude on a sphere
of radius `a = 6378137 m`.

- Eastings fill `(-π a, π a]` (`x_mem`), with
  `20037508.34 m < π a < 20037508.35 m` (`halfExtent_bounds`).
- The map is cut off at `maxLatitude = gd π`, the latitude whose northing
  is `π a` (`y_maxLatitude`), and a latitude is inside the map exactly when
  it is within that cut-off (`y_mem_iff`). So the world is a square, which
  is what lets it be cut into square tiles. The cut-off is between 85.05°
  and 85.06° (`maxLatitude_deg_bounds`): its cosine is `1 / cosh π`
  (`cos_maxLatitude`), `e^π` is between 23.14 and 23.15 by the Taylor series
  (`exp_pi_bounds`), and `cos 85.05° = sin 4.95°` and `cos 85.06° = sin 4.94°`
  are bounded the same way.
- At zoom `z` the square is `256 · 2^z` pixels wide; every point of it lands
  on a pixel (`pixel_mem`), and each zoom level doubles pixel coordinates
  (`pixelX_succ`).
- One pixel covers `2π a cos φ / (256 · 2^z)` metres of ground
  (`groundResolution_eq`), between 156543.03 m and 156543.04 m on the
  equator at zoom 0 (`groundResolution_zero_bounds`), and half as much at
  each further zoom level (`groundResolution_succ`).

Measured against the WGS 84 ellipsoid rather than the sphere, Web Mercator
is not conformal. It stretches the meridian `N / M` times as much as the
parallel (`scale_ratio`). That ratio is `1` on a sphere
(`meridianScale_eq_parallelScale_of_sphere`), greater than `1` between the
poles of any flattened ellipsoid (`meridianScale_gt_parallelScale`), and
between 1.006739 and 1.006740 on the WGS 84 equator
(`wgs84_equator_scale_ratio`). So a small circle on the Earth is drawn as an
ellipse elongated north to south by about 0.67 %.

### Projection.Homeomorph

On the right domain a projection is a homeomorphism, a continuous bijection
with a continuous inverse, so the map has the same topology as the region it
draws.

- `mercatorY` is a homeomorphism from the open latitudes `(-π/2, π/2)` onto
  the line, with inverse `gd` (`mercatorYHomeomorph`).
- Mercator's projection of the sphere of radius `R`, with the longitude
  unwrapped to a real number, is a homeomorphism from
  `(-π/2, π/2) × ℝ` onto the whole plane `E2` (`mercatorHomeomorph`).
- Web Mercator is a homeomorphism from the chart cut along the antimeridian,
  latitudes in `[-maxLatitude, maxLatitude]` and longitudes in `(-π, π)`
  (`webMercatorChart`), onto the square without its left and right edges
  (`webMercatorChartImage`): `webMercatorHomeomorph`. On a chart point it is
  `webMercator` of that latitude and longitude
  (`webMercatorHomeomorph_eq_webMercator`).
- The cut is necessary. With the longitude as an angle, the easting jumps
  from `π a` to `-π a` across the antimeridian
  (`not_continuousAt_webMercatorX_antimeridian`), so the bijection
  `webMercatorEquiv` is not a homeomorphism.

The plane `E2` is LeanGeospatial's `Point2D`, so these homeomorphisms feed
its theorems directly: two whole-plane homeomorphisms compose to a
homeomorphism of the plane, which preserves every RCC8 relation and DE-9IM
matrix (LeanGeospatial's `RCC8.Relation.holds_map_iff`, `DE9IM.matrix_map`).

### Projection.Distortion and Projection.Cylindrical

A projection sends a ground step north, of length `M` per unit latitude,
and a ground step east, of length `N cos φ` per unit longitude, to two
vectors on the map: its partial derivatives. Everything about its local
distortion follows from them (`LocalDistortion`).

- The scale along the meridian is `h`, along the parallel `k`, and the area
  scale is the determinant over `M N cos φ`.
- When the two images are perpendicular a small circle becomes an ellipse
  with semi-axes `h` and `k`, Tissot's indicatrix (`tissot`), and the area
  scale is `h k` (`areaScale_of_orthogonal`).
- A projection is conformal, stretching every step equally, exactly when
  the images are perpendicular and `h = k` (`isConformal_iff`); its area
  scale is then `h²` (`areaScale_of_isConformal`).

Cylindrical projections of the sphere, `x = R λ`, `y = R g(φ)`, have
`k = sec φ` always, `h = |g'(φ)|`, and area scale `|g'(φ)| sec φ`
(`cylindrical_k`, `cylindrical_h`, `cylindrical_areaScale`).

| Projection | `g(φ)` | `h` | `k` | area scale |
| --- | --- | --- | --- | --- |
| Mercator | `arsinh (tan φ)` | `sec φ` | `sec φ` | `sec² φ` |
| Plate carrée | `φ` | `1` | `sec φ` | `sec φ` |
| Lambert cylindrical equal-area | `sin φ` | `cos φ` | `sec φ` | `1` |

A cylindrical projection with north up and the equator on the `x` axis
that is conformal at every latitude is Mercator's
(`eq_mercatorY_of_isConformal`), one that is equal-area everywhere is
Lambert's (`eq_sin_of_isEqualArea`), and none is both at any latitude but
the equator (`eq_zero_of_isConformal_of_isEqualArea`). On an ellipsoid the
spherical Mercator formulas, as Web Mercator uses them, have scales
`a sec φ / M` and `a sec φ / N` and are not conformal
(`ellipsoidalMercator_not_isConformal`).

### What each projection keeps

`Projection.EqualArea` and `Projection.Azimuthal` add an equal-area and an
azimuthal projection, so that what each projection keeps and loses can be
compared as theorems. Each entry names the theorem.

| Projection | Angles (conformal) | Areas | Azimuths from the centre |
| --- | --- | --- | --- |
| Mercator, sphere | kept: `mercator_isConformal` | enlarged: `mercator_areaScale`, `mercator_enlarges_cellArea` | lost: `mercator_not_preserves_azimuth` |
| Web Mercator, WGS 84 | lost: `ellipsoidalMercator_not_isConformal` | enlarged everywhere: `webMercator_areaScale_gt_one`, `wgs84_webMercator_not_isEqualArea` | lost: `webMercator_not_preserves_azimuth` |
| Lambert cylindrical equal-area | lost off the equator: `lambertCylindrical_not_isConformal` | kept, locally and for every cell: `lambert_isEqualArea`, `lambertCylindrical_preserves_cellArea` | |
| Azimuthal equidistant, polar | lost: `azimuthalEquidistant_not_isConformal` | lost: `azimuthalEquidistant_not_isEqualArea` | kept: `azimuthalEquidistant_preserves_azimuth` |
| Transverse Mercator, sphere | kept: `tm_isConformal` | enlarged off the central meridian: `one_lt_tmScale` | |

The azimuthal equidistant projection centred on the north pole draws each
point exactly `R` times the horizontal part of the initial velocity of the
great-circle arc from the pole (`azimuthalEquidistant_preserves_azimuth`,
using `hasDerivAt_greatArc_zero` and `arcNormal_northPole`), so it also
keeps distances from the centre
(`azimuthalEquidistant_preserves_distanceFromCentre`) and along meridians
(`azimuthalEquidistant_h`), while stretching parallels by
`(π/2 - φ) / cos φ > 1` (`one_lt_azimuthalEquidistant_k`).

Cell areas are the integral of the area element `R · R cos φ`
(`sphereCellArea`, `sphereCellArea_eq`). Mercator's enlargement of cells
comes from `arsinh (tan φ) - sin φ` growing
(`mercatorY_sub_sin_strictMonoOn`). Web Mercator's area scale on the
ellipsoid is above `1` because `(1 - e²) cos² φ < (1 - e² sin² φ)²` when
`0 < e² ≤ 1/3`. Mercator fails to keep azimuths from `(45° N, 0°)` to
`(45° N, 90° E)`: the map line is due east, while the great circle leaves
with a northward component.

### Distances and buffers as GIS tools compute them

GIS libraries report several different "distances" and build buffers in a
particular way. These files say what each one means on the sphere; library
code and its numbers are not used in any proof.

- Rhumb line (`Projection.Rhumb`). A path of constant compass bearing `α` is
  a straight line on Mercator's map, and conversely
  (`constantBearing_iff_mercatorLine`): its tangent has northward component
  `R` and eastward component `R cos φ λ'` (`hasBearing_latitudeCurve_iff`),
  so the bearing is constant exactly when
  `λ(φ) = λ₀ + tan α (mercatorY φ - mercatorY φ₀)` (`rhumbLon`), which
  Mercator draws on a straight line (`mercator_rhumb_on_line`). This covers
  bearings strictly between west and east through north, latitudes between
  the poles, and an unwrapped real longitude.
- Rhumb-line distance (`Projection.RhumbVsGreatCircle`). With curve length
  defined as the integral of speed (`curveLength`), a rhumb line of bearing
  `α` has length `R (φ₁ - φ₀) / cos α` (`rhumb_curveLength`), the formula
  libraries use, here derived.
- Great-circle distance (`Geodesic`, the haversine formula `haversine`)
  versus rhumb line, from `45° N 0°` to `45° N 90° E`: the rhumb line is the
  parallel, heading due east, of length `√2 π R / 4`
  (`parallel_hasBearing_east`, `parallel_curveLength`); the great circle has
  central angle `π/3` (`centralAngle_A_B`), leaves with a northward
  component (`greatCircle_initial_not_east`), passes north of the parallel
  (`greatArc_midpoint_not_on_parallel`), and is shorter,
  `π R / 3 < √2 π R / 4` (`greatCircleDistance_lt_rhumb_A_B`).
- Planar Mercator distance. Distance measured on the Mercator map and
  scaled by the cosine of the latitude, as web maps convert map units to
  metres, equals the rhumb-line length for two points on one parallel
  (`mercator_distance_scaled_A_B`), not the great-circle distance.
- Azimuthal equidistant buffer (`Projection.Buffer`). Projecting with the
  azimuthal equidistant projection centred on the point and drawing a planar
  circle of radius `r` gives exactly the geodesic circle of radius `r`
  (`image_geodesicCircle`), and the planar disk exactly the geodesic disk
  (`image_geodesicDisk`), for `r < π R`. Distances and azimuths from the
  centre are kept, but areas are not: the planar disk has area `π r²`
  (`volume_image_geodesicDisk`), larger than the spherical cap
  `2π R² (1 - cos (r / R))` it stands for (`capArea_eq`,
  `azimuthalEquidistant_enlarges_buffer`).

### Tiles

Web maps cut the square world into `2^z × 2^z` tiles of `256 × 256` pixels at
zoom `z`. From the pixel coordinates of `Projection.WebMercator`:

- Integer tile grid (`Tiles.Grid`). A point's tile is its pixel coordinate
  over 256, rounded down (`tileX`, `tileY`); the tile contains the pixel
  (`tileX_spec`). On the half-open square `-π a ≤ x < π a`,
  `-π a < y ≤ π a`, indices lie in `0 .. 2^z - 1` (`tileX_lt`, `tileY_lt`).
  The antimeridian and the southern cut-off are excluded because the index
  there would be `2^z` (`tileX_halfExtent`); longitudes are not wrapped.
  Zooming in doubles pixel coordinates, so the tile at zoom `z + 1` halves to
  the tile at zoom `z` (`tileX_succ_div_two`, `tileY_succ_div_two`).
- Quadtree (`Tiles.Quadtree`). A tile at zoom `z + 1` is its parent
  `(x / 2, y / 2)` together with the quadkey digit `2 (y mod 2) + (x mod 2)`,
  and this is a bijection `Tile (z + 1) ≃ Tile z × Fin 4` (`split`). The
  children of a tile are exactly the tiles whose parent it is, and there are
  four (`parent_eq_iff`, `card_children`). Repeating the split, tiles at zoom
  `z` are quadtree paths of length `z`, coarsest digit first
  (`tileEquivPath`, `tileEquivPath_succ`). `parentN` and `ancestorN` compute
  parent and `k`-step ancestor coordinates directly on `ℕ`
  (`parentN_eq_parent`, `ancestorN_eq_ancestor`).
- Morton codes (`Tiles.Morton`). The code of a tile at zoom `z + 1` is four
  times its parent's code plus its child digit (`mortonEquiv_succ_val`), a
  bijection onto the numbers below `4^z` (`mortonEquiv`). Tiles, quadtree
  paths and Morton codes are in bijection and the triangle commutes
  (`tile_path_morton_bijective`, `pathEquivMorton`, `mortonEquiv_eq_trans`).
  The code is the path read in base 4 (`mortonEquiv_val_eq_path`), it
  interleaves the bits of column and row (`morton_eq_interleave`), and
  division by 4 gives the parent with the child digit as remainder
  (`morton_div_four`, `morton_mod_four`). `mortonDecode` inverts `morton` on
  natural numbers (`mortonDecode_morton`, `morton_mortonDecode`), and
  `mortonInterval` and `mortonInSubtree` give the half-open subtree interval
  and membership test (`mortonInSubtree_iff_interval`). The Z-order jumps: at
  zoom 1 the codes 1 and 2 are `(1, 0)` and `(0, 1)` (`morton_jumps`).
- Back to Web Mercator (`Tiles.TileOfPoint`). Every point of the half-open square lies in a tile at
  each zoom (`tileOfPoint`), every tile contains a point
  (`tileOfPoint_surjective`), and a point's tile at zoom `z + 1` has its tile
  at zoom `z` as parent (`parent_tileOfPoint`), so its Morton code divided by
  4 is the code one level up (`morton_tileOfPoint_succ_div_four`).

- Hilbert order (`Tiles.Hilbert`). The tile visited `i`-th at zoom `z + 1` is
  the tile visited `(i mod 4^z)`-th at zoom `z`, transformed by a symmetry of
  the grid chosen by the top digit `i / 4^z` (transpose, identity, identity,
  anti-transpose) and placed in the matching quadrant (`quadPlace`,
  `hilbertD`). Each curve starts at `(0, 0)` and ends at `(2^z - 1, 0)`
  (`hilbertD_zero`, `hilbertD_last`), so the end of one quadrant's piece is
  next to the start of the next, and consecutive tiles share an edge
  (`hilbertD_adj`, `hilbert_adjacent`). The order is injective
  (`hilbertD_injective`), so with `4^z` tiles `decode` is a bijection with
  inverse `encode` (`hilbertEquiv`, `encode_decode`, `decode_encode`). It is
  nested like the quadtree: the parent of the tile visited `i`-th at zoom
  `z + 1` is the tile visited `(i / 4)`-th at zoom `z`
  (`hilbertD_halve`, `parent_hilbert_decode`). The Morton order, in contrast,
  is not adjacent at any zoom `z ≥ 1` (`morton_not_adjacent`). Only the finite
  grid order is covered, not the continuous Hilbert curve.
  The encoder is an explicit recursion: `quadUnplace` reads off the quadrant
  of a cell and undoes its symmetry, and `hilbertE` applies it level by level
  (`hilbertE_hilbertD`, `hilbertD_hilbertE`). `encode`, `decode` and
  `hilbertEquiv` are computable and do not use `Classical.choice`; the axiom
  audit pins them to `propext` and `Quot.sound`.
- Ancestors and subtrees. The ancestor `k` generations up (`ancestor`) has
  column and row divided by `2^k` (`ancestor_val`). For Hilbert, the ancestor of
  the tile visited `i`-th at zoom `z + k` is the tile visited `(i / 4^k)`-th at
  zoom `z` (`ancestor_decode`), so a tile descends from `s` exactly when its
  index lies in `[encode s · 4^k, (encode s + 1) · 4^k)`, and the subtree of a
  tile is the image of one interval of indices
  (`ancestor_eq_iff_encode_mem_interval`, `subtree_eq_decode_interval`).
- Spatial orders (`Tiles.SpatialOrder`). A spatial order numbers the tiles of
  every zoom level so that a parent's number is its child's number divided by
  4 (`SpatialOrder`). For any spatial order the ancestor's number is the
  number divided by `4^k` (`index_ancestor`, `ancestor_symm`), descent is
  membership in an interval of numbers (`ancestor_eq_iff_mem_interval`), and
  every subtree is one interval (`subtree_eq_symm_interval`). Morton and
  Hilbert are both spatial orders (`mortonOrder`, `hilbertOrder`), with the
  Morton instances stated as `morton_ancestor`,
  `morton_ancestor_eq_iff_mem_interval`, `morton_subtree_eq_interval` and
  `mortonInSubtree_iff` (the `Bool` test `mortonInSubtree` decides
  `ancestor k t = s`).
  Adjacency (`Tiles.Adjacency`) tells them apart: the Hilbert order is an
  adjacent order and the Morton order is not
  (`hilbertOrder_isAdjacentOrder`, `mortonOrder_not_isAdjacentOrder`).

### What a tile specification has to settle

A specification says which places belong to which tile (`Tiles.Scheme`). It is
`Sound` when every place is in a tile (`Covers`), in one only (`Single`), in the
tile above as well (`Nested`), and in the same tile however the place is written
(`Respects`).

- A rule that computes one tile for each place settles the first two by itself
  (`ofRule_sound`), and every sound specification is such a rule
  (`Sound.exists_rule`). Other names for the tiles change nothing
  (`Sound.relabel`); places left out can be given to a branch of tiles by hand
  (`Sound.extend`).
- There is always a place with places of another tile as near as one likes
  (`exists_border`), the usual fact about connected sets.
- Four rules for one axis are in use (`Tiles.AxisRules`): `floorIx`, `ceilIx`,
  `cutIx`, `wrapIx`. The first two differ exactly on the borders
  (`floorIx_eq_ceilIx_iff`) and turn into each other when counted from the other
  end (`flip_floorIx`). A small number added before rounding gives some places
  short of the end a tile that does not exist (`nudge_out`).

| Specification | Settled | Left open |
|---|---|---|
| Web Mercator, edges only | every place has a tile (`edgeScheme_covers`) | some have several (`edgeScheme_not_single`) |
| Web Mercator, rounding down | the half-open square (`worldTile_eq_tileOfPoint`) | 180 degrees has none (`floorScheme_misses`) |
| Web Mercator, last tile for what is outside | one tile each | 180 degrees west and east differ (`cutScheme_not_respects`) |
| Web Mercator, wrapped | all four when places a turn apart are the same (`worldScheme_sound`), also counted from the south (`worldScheme_south_sound`) | the poles, which the map does not show (`worldTile_pole`) |
| Equal-area faces, `[0,1)` twice | | some places have no tile, some two (`looseScheme_not_covers`, `looseScheme_not_single`) |
| Equal-area faces, `[0,1)` and `(0,1]` | everything but the poles (`faceScheme_sound`) | the poles |
| The same with the poles given away | everything (`sphereScheme_sound`) | |
| MBTiles table | the row turned round is another name for the same tile (`parent_flipEquiv`); one answer with a unique index (`reads_of_keyed`) | two answers without it (`two_answers`) |
| PMTiles directory | read back (`decodeDir_encodeDir`), right look-up when runs keep apart (`find_iff`), also through leaves (`find_two_levels`); by halving (`lookup_iff`), through leaves of any depth when they are placed well (`follow_iff`, `follow_leaves`) | tiles lost when runs overlap (`overlap_lost`), also across leaves (`leaf_overlap`), or when a pointer has a larger number than its first tile (`leaf_late`) |

These are statements about rules, not about programs.

### Inside a vector tile

- Commands (`VectorTile.Commands`): points, lines and rings are read back from
  the list of numbers (`readPoints_writePoints`, `readPaths_writePaths`), with
  the examples of the specification; steps between points within `2^30 - 1` of
  the corner fit in 32 bits (`step_bound`).
- Minimum counts (`VectorTile.Counts`): the numbers written have the form the
  specification asks for exactly when every line and ring has enough points
  (`sequence_write`), and every sequence of that form comes from such lines or
  rings (`sequence_iff`). A ring whose area is not zero can always be written:
  leaving out repeated points keeps its area and at least three points
  (`ring_tidy`). Three points are not enough for an area (`enough_flat`).
- Seams (`VectorTile.Seam`): a point in the margin is `x` for one tile and
  `x - E` for its neighbour.

| Rounding | The neighbour gets the same point |
|---|---|
| halves up (`round`) | always (`round_neighbour`) |
| halves to even | when `E` is even (`evenRound_neighbour`), not when odd (`evenRound_odd`) |
| halves away from zero | but for the halves (`awayRound_neighbour_iff`) |
| digits cut off | only on the grid (`cut_neighbour_iff`), else one step off (`cut_neighbour`) |

  Lines between rounded points stay within half a step (`rounded_segment_near`).
  Cut on the seam they meet (`seam_exact`); cut out in the margin they miss each
  other by at most one step (`buffer_gap_le`), and may (`buffer_gap`). A point in
  the middle of an edge may leave the edge (`tee_gap`). Rounding at one zoom and
  again at the zoom above is not rounding once (`twice_rounded_differs`).
- Rings (`VectorTile.Winding`): the sign of the area does not depend on the tile
  (`area2_shift`) and turns over with the vertical axis (`area2_flip`). It is
  kept by rounding when twice the area is more than the length along the axes
  plus half the number of points (`sign_kept`); a small ring may turn over
  (`rounded_to_hole`). A reader that calls the sign of the first ring "outer"
  gives the polygons back when no ring has lost its area (`classify_groups`);
  otherwise a hole becomes a polygon (`outer_lost`, `hole_to_polygon`) or a hole
  of the polygon before (`hole_to_neighbour`).

Rounding a map of areas (`VectorTile.Cover`). `Fits areas outline` says that every
edge inside the map is an edge of two areas, once in each direction; `turns p r`
says how often the ring `r` goes round `p`.

- Moving the points, by rounding or otherwise, keeps `Fits` (`Fits.map`), so the
  areas go round a point as often as the outline (`Fits.turns_eq`) and a point
  inside the moved outline is in some area (`no_gap`).
- Where three areas meet the point has to be in all three. Adding it to an edge
  changes nothing before rounding (`turns_insert`); leaving it out may open a
  gap (`gap_without_node`).
- When no triangle is turned over, a point is in exactly one
  (`exactly_one_triangle`); triangles that became flat do no harm (`turns_flat`).
  For other areas the same holds when none goes round a point the wrong way
  (`exactly_one`).
- `prune` leaves out an outer ring without area, or turned over, with all its
  holes; then a reader gets exactly the polygons that are left (`classify_prune`).

That says nothing about gaps. Leaving out areas that rounding turned over
(`VectorTile.Drop`) opens no gap at `p` when none of them goes round `p` the right
way (`keep_covers`).

- For triangles this is always so (`drop_triangles_no_gap`). At each point the
  kept ones are one for each turn of the outline and one more for each triangle
  turned over there (`drop_triangles_count`): overlap, never a gap.
- With four corners it fails: a convex area may cross itself after rounding, have
  negative area, and still be the only one at a point (`drop_quad_gap`). The same
  happens to an area that fills a hole (`drop_filling_gap`).

### Inside a MapLibre tile

Version 1 of MapLibre Tile (MLT) stores a layer in columns.

- Numbers (`MapLibre.Words`): the bit formulas for the sign are inverse to each
  other at any width (`unzigzag_zigzag`, `zigzag_unzigzag`); plain, differences,
  runs, and both give the column back, also when a difference wraps around
  (`read_write`); vertices are read back (`readVertices_writeVertices`); a number
  has one form in bytes and at most 5 or 10 of them (`varint_unique`,
  `varint_32`, `varint_64`).
- Shapes (`MapLibre.Topology`): the columns give back any mixture of the six
  kinds (`decode_encode`), what a reader accepts was written that way
  (`encode_decode`), and moving the vertices does not change which ring is a hole
  (`decode_map`).
- Properties and layers (`MapLibre.Text`): missing values (`fill_present`,
  `fill_some`), bits stored in runs of bytes (`toBits_ofBits`,
  `readBytes_writeRuns`), dictionaries (`lookup_dictionary`), symbols that reach
  from one string into the next (`symbols_across`), and layers of an unknown
  format that are skipped (`readFrames_writeFrames`).

- Numbers in blocks (`MapLibre.Blocks`): FastPFOR with blocks of 256, as version 1
  uses it. The numbers come back whatever width and exceptions were chosen for
  each block (`readPacked_of`), every list of numbers below `2^32` can be stored
  (`isPacked_exists`), and packing 32 at a time is the same as packing a block at
  once (`pack_append`).
- Streams (`MapLibre.Stream`): a header with its payload (`readStream_bytes`),
  whole numbers in any coding, as variable-length numbers, fixed words, or blocks
  (`readInts_of`), bits (`readBools_of`), and vertices as they are or as steps
  (`readSteps_of`), or as codes along the Z-order curve (`readCodes_of`).
- A whole layer (`MapLibre.Layer`): `IsBody L w` says that the bytes `w` are one
  of the ways to write the layer `L`. The reader gives `L` back for each of them
  (`readBody_of`), so two layers never have the same bytes (`IsBody.unique`), and
  a tile gives back its layers (`readTile_of`). This includes strings with or
  without a dictionary, with one shared by several columns (`gives_shared`), and
  with symbols (FSST, `readDict_of`), vertices with a dictionary, and triangles
  for drawing (`readMesh_of`).

The reader can be run. We compared it with the test tiles of
maplibre-tile-spec (`ff9c566`), version 1. All 604 valid tiles gave the expected
shapes, properties and numbers, and it refused all 174 malformed tiles. The
expected files have no triangles; for those we checked that their area is the area
of the shape, which held for all but the two shapes that cross themselves. The
test tiles have no FastPFOR block with exceptions and none with more than one page,
so we wrote seven more with an encoder made from the text of the format; the
reader and `@maplibre/mlt` 1.6.1 both gave the numbers back. On 94
tiles of the whole world, written by Cosmotiler and Planetiler, it agreed with
that package but for two feature numbers above `2^63`: there the package
loses the sign of a difference when it rounds it to a double. The project fixed
this after that release (maplibre-tile-spec #2352). The largest tiles were left
out because the reader is slow.
This is a test, not a proof that the definitions match the text of the format.

Not covered in version 1: vertices with differences that do not keep the two
coordinates apart, which the format does not list for vertices but one decoder
accepts.

Version 2 is experimental: the format may still change. We followed the text and
the test tiles of maplibre-tile-spec at `ff9c566`.

- Triangles (`MapLibre.Trees`): trees of neighbouring triangles, two bits for each
  triangle and one closed walk for each tree. The trees are read back
  (`readForest_of`), what a reader accepts was written that way
  (`readForest_sound`), the steps in the text give the same triangles
  (`TriTree.visit_eq`), and the walk is the outline: the areas agree
  (`TriTree.sum_edges`).
- Vertices by guesses (`MapLibre.Predicted`): each vertex is the difference from a
  guess, stored in codewords of variable length (`readCode_code`), or shared with
  an earlier one. They come back for any guesses, parameters, copies and
  references (`readPredicted_of`), and all vertices can be stored
  (`exists_predicted`). The runs that the guesses need follow from the lengths
  alone (`Two.pieces_encode`).
- FastPFOR with blocks of 128 in four lanes, for 32 and 64 bits
  (`MapLibre.Lanes`, `formTwo_good`).
- Streams (`MapLibre.Flow`): one byte for the coding and a count only where the
  layer does not imply it (`Two.gives_ints`, `Two.gives_floats`, `Two.gives_bools`,
  `Two.gives_strings`, with common prefixes, `Two.readEntries_of`).
- A whole layer (`MapLibre.Layer2`): all fifteen layouts of the shapes, bits that
  columns share, nested values, and values for each vertex or triangle. The layer
  is read back from any of its bytes (`Two.readBody_of`, `Two.IsBody.unique`), and
  so is a tile with layers of both versions (`Two.readTile_of`).
- Every good layer whose numbers fit into 32 bits has bytes (`MapLibre.Store`,
  `Two.exists_body`), so the conditions do not contradict each other.

Floating-point numbers may be stored as scaled integers. The integers are proved to
come back; the multiplication that follows is that of the machine, about which
nothing is proved here.

All 792 valid test tiles of version 2 gave the expected shapes, heights, properties,
nested values and measures. The expected files leave out the triangles of polygons;
for those with outlines the areas agree for 117 of 120 shapes, and the other three
cross themselves. The reader refused 225 of the 226 malformed tiles. For the last
one, which claims more than `2 * 10^9` features in 22 bytes, it ran out of memory:
the definitions have no limit for that, and a reader in use needs one.
Two rules come from the test tiles, and we did not find them in the text: text may
follow the last string of a column, and a collection of lines without lines may be
stored without the lengths of lines.

### HEALPix

HEALPix (Górski et al. 2005) cuts the sphere into `12 N²` pixels of equal
area, centred on `4N - 1` circles of latitude, numbered so that dividing an
index by 4 gives the parent pixel. Following Calabretta and Roukema (2007), it
is treated as a map projection of the coordinates `(λ, z)`, `z = sin φ`.

- Projection (`HEALPix.Basic`). In the equatorial zone `|z| ≤ 2/3`,
  `x = λ`, `y = 3π z / 8`; on each polar quarter, with `σ = √(3 (1 - |z|))`,
  `x = c + (λ - c) σ`, `y = ± π (2 - σ) / 4`. The two formulas agree on the
  circles `|z| = 2/3` (`seam_x`, `seam_y`). On the open cylinder `|z| < 1`
  (the sphere without its poles) it has an explicit inverse (`inv_proj`,
  `injOn_proj`), and its image is exactly the staircase `Stair` of twelve
  squares (`image_proj`, with `proj_inv`, `inv_mem_cyl`). It is periodic in
  longitude and symmetric between the hemispheres (`projX_add_two_pi`,
  `projY_neg`, `projX_neg`).
- Equal area (`HEALPix.EqualArea`). Archimedes' hat-box theorem: the area of
  a measurable set of longitudes and latitudes, the integral of `cos φ`, is
  the Lebesgue measure of its image in `(λ, z)` (`sphereArea_eq_volume_image`,
  `image_arch`, `sphereArea_preimage`). The projection has Jacobian
  determinant `3π/8` everywhere: linear on the equatorial zone and
  `σ · 3π/(8σ)` on each Collignon quarter (`det_npDeriv`, `det_spDeriv`).
  Cutting the cylinder into countably many pieces and applying Mathlib's
  change of variables on each gives `area(proj '' s) = 3π/8 · area(s)` for
  every measurable `s` (`volume_image_proj`), equivalently
  `area(Cyl ∩ proj⁻¹ T) = 8/(3π) · area(T ∩ Stair)` (`volume_cyl_preimage`).
  One turn has area `4π` and image area `3π²/2` (`volume_dom`,
  `volume_image_dom`).
- Pixels (`HEALPix.Pixel`). In the diagonal coordinates `a = 2(x + y)/π`,
  `b = 2(x - y)/π` the staircase is the union of the unit squares centred at
  integers `(m, n)` with `|m - n| ≤ 1` (`mem_stair_iff`). Each is cut into
  `N²` cells of area `π²/(8N²)` (`volume_cell`), so every pixel has area
  `4π/(12N²)` (`volume_pixel`). On one turn of the sphere the pixels `SPix N x`,
  `x : Fin 12 × Fin N × Fin N`, each have area `4π/(12N²)` (`volume_spix`,
  through the fundamental-domain lemma `volume_band_inter_iUnion`), are
  pairwise disjoint and cover the sphere without its poles
  (`pairwise_disjoint_spix`, `iUnion_spix`), and their areas add up to `4π`
  (`sum_volume_spix`).
- Hierarchy and NESTED numbering. In `(face, i, j)` the index `i` counts to the
  north-east and `j` to the north-west, as in HEALPix. A pixel at resolution `2N` lies in the pixel
  with the same face and halved indices (`spix_subset_parent`). For `N = 2^k`
  the NESTED index `face · 4^k + morton(i, j)`, with the Morton code of
  `Tiles.Morton`, is a bijection onto `Fin (12 · 4^k)` (`nestEquiv`,
  `nestEquiv_val`), and dividing it by 4 gives the parent
  (`nest_succ_div_four`, `spix_subset_nest_parent`).
- Rings. The centre of each pixel is at `z = zOfY (π (I - J) / (4N))`
  (`inv_cellCenter_mem_pixel`, `inv_cellCenter_z`), distinct values of `I - J`
  give distinct latitudes (`ring_z_injective`), and `I - J` ranges over the
  `4N - 1` integers strictly between `-2N` and `2N` (`exists_valid_iff`,
  `card_rings`).
- Coordinates inside a face (`HEALPix.Face`). `facePoint f x y` is the point of
  the plane at `(x, y)` in the unit square of face `f`; the closed formulas of
  programs are the inverse projection there (`faceZ_eq`, `faceLon_eq`).
  Every point but the poles has exactly one face and place with `0 ≤ x < 1`,
  `0 < y ≤ 1` (`exists_unique_face`), and pixel `(f, i, j)` is
  `i/N ≤ x < (i+1)/N`, `j/N < y ≤ (j+1)/N` (`mem_spix_iff`). The rule
  `0 ≤ x < 1`, `0 ≤ y < 1` is not a partition: the meridians between the faces
  of the north cap are in no face (`halfOpen_misses`), those of the south cap
  in two (`halfOpen_overlaps`). A program that rounds `y` down differs from
  the pixels here exactly on the lines between two rows (`floorRow_eq_iff`).
  The 24 edges between faces match with the same parameter (`glue_north`,
  `glue_south`, `glue_north_equator`, `glue_equator_south` and their primed
  forms), and have no area (`volume_edges`).

Not covered: the RING numbering scheme, the number of pixels on each ring,
the equal spacing of pixel centres in longitude along a ring, and the
algorithms (`ang2pix`, `pix2ang`) beyond the definitions here. The poles,
a set of area zero, belong to no pixel.

### Morton range queries and 3D Morton

`Tiles.Morton3D` adds what range scans over Morton keys rely on, in 2D and
3D (the `morton2d` and `morton3d` key designs of study-cng-spatial-index).

- 2D: the Morton code is monotone in each coordinate (`morton_mono`), so the
  tiles of a box have codes between the codes of its two corners
  (`morton_mem_box_range`); the range is not exact
  (`morton_box_range_not_exact`), so a scan needs a filter. Up to zoom 32 the
  code fits 64 bits (`morton_lt_two_pow_64`).
- 3D: `morton3` interleaves column, row and height bin
  (`morton3_eq_interleave`), is a bijection `Fin (2^z)³ ≃ Fin (8^z)`
  (`morton3Equiv`, with `morton3Decode`), divides by 8 to the parent
  (`morton3_div_eight`, `morton3_div_eight_pow`), maps every octree subtree
  onto one interval (`morton3_descends_iff`), is monotone
  (`morton3_mono`, `morton3_mem_box_range`) and fits 64 bits up to level 21
  (`morton3_lt_two_pow_63`).

### S2

- Cube projection (`S2.Cube`). The face of a point is its largest absolute
  coordinate, ties to the later axis, as in `S2::GetFace` (`axis`, `face`);
  `toUV` and `fromUV` are `ValidFaceXYZtoUV` and `FaceUVtoXYZ`. The face
  point of `p` is `p / |p_axis|`, on the same ray (`fromUV_toUV`), with
  `u, v ∈ [-1, 1]` (`abs_toUV_le`); on open faces the projection is inverted
  exactly (`toUV_fromUV`), and two points of the unit sphere with the same
  face and `(u, v)` are equal (`eq_of_toUV_eq`).
- Quadratic transform. `uvToST` and `stToUV` are mutually inverse on `ℝ`
  (`stToUV_uvToST`, `uvToST_stToUV`), strictly increasing, and carry
  `[-1, 1]` onto `[0, 1]` (`uvToST_mem_Icc`). Grid columns `ijOfST` are below
  `2^k` and halve to the column one level up (`ijOfST_succ_div_two`).
- Cell ids (`S2.CellId`). `cellId f k pos = f · 2^61 + pos · 2^(61 - 2k) +
  2^(60 - 2k)` fits 64 bits (`cellId_lt_two_pow_64`) and determines face,
  level and position (`cellId_inj`); S2's parent operation gives position
  `pos / 4` (`parentId_cellId`); the descendants at every finer level are
  exactly the ids in `[id - lsb + 1, id + lsb - 1]` (`mem_range_iff`). With
  positions along the Hilbert curve of `Tiles.Hilbert` (`cellIdOf`): ids are
  injective (`cellIdOf_injective`), there are `6 · 4^k` cells per level
  (`card_cells`), parents follow the quadtree (`parentId_cellIdOf`), and
  consecutive ids on a face are edge-adjacent cells (`cellIdOf_succ_adjacent`).
  Every point has one cell per level (`cellOfPoint`), one level up is the
  parent (`parentId_cellOfPoint`), and finer cells lie in the range of coarser
  ones (`cellOfPoint_mem_range`).
- Not covered: S2's per-face orientation of the Hilbert curve (every face
  uses the curve of `Tiles.Hilbert` here), cell areas, and coverings.

### H3

- Aperture 7 (`H3.Aperture7`). Hexagon centres are Eisenstein integers
  (`Eis`, with multiplicative `norm`, `norm_mul`). An aperture-7 refinement
  (`Aperture7`) has a generator `g`, a residue map onto `ZMod 7` and exact
  division; `cw` (generator `3 + ω`) and `ccw` (`2 - ω`) are the two
  rotations, both of norm 7 (`norm_g_cw`, `norm_g_ccw`). Every fine cell is
  `unit d + g q` for exactly one digit and one coarse cell
  (`Aperture7.equiv`, `Aperture7.children`): seven children per cell, the
  digits a complete residue system. For any sequence of refinements, such as
  H3's alternation `h3Seq`, every cell `r` levels down has exactly one
  address of `r` digits and a coarse cell (`address`, `address_apply`). H3's
  digit numbering is the residue `2d mod 7` (`res_cw_unit`).
- Counts and index (`H3.Index`). Euler's formula forces exactly 12 pentagons
  in any trivalent map of pentagons and hexagons on the sphere
  (`twelve_pentagons`). With the deleted `K` sub-sequence under pentagons
  (`pentOK`, `six_mul_pentCount`), H3 has `2 + 120 · 7^r` cells at
  resolution `r` (`cellCount_eq`, `cellCount_zero`, `cellCount_fifteen`,
  `cellCount_succ`). The 64-bit index (`h3Index`) is below `2^63`
  (`h3Index_lt`) and determines resolution, base cell and digits
  (`h3Index_inj`, `digitCode_injective`); `h3Index_example` decodes a real
  index.
- Not covered: the icosahedral gnomonic projection, face-to-face
  transitions, the base cell table, and the exact cell boundaries.

### Projection.TransverseMercator

Turning the sphere so that a chosen meridian plays the role of the equator
gives the transverse Mercator projection, the basis of UTM. With
`B = cos φ sin λ`, the sine of the distance from the central meridian,
`x = R · mercatorY (arcsin B)` and `y = R arctan (tan φ / cos λ)`
(`tmX`, `tmY`).

- On the central meridian `x = 0` and `y = R φ`: true to scale there
  (`tmX_central`, `tmY_central`).
- The partial derivatives are
  `R / (1 - B²) · (-sin φ sin λ, cos λ)` and
  `R cos φ / (1 - B²) · (cos λ, sin φ sin λ)`
  (`hasDerivAt_tmX_lat`, `hasDerivAt_tmX_lon`, `hasDerivAt_tmY_lat`,
  `hasDerivAt_tmY_lon`). They are perpendicular with both scales
  `1 / √(1 - B²)` (`tm_h`, `tm_k`), so the projection is conformal
  (`tm_isConformal`), with scale `1` on the central meridian growing away
  from it (`tmScale_central`, `one_lt_tmScale`).
- UTM multiplies the scale by `0.9996`. Within 3° of the central meridian
  the scale then stays between 0.9996 and 1.00098 (`utmScale_bounds`), and
  on the equator it is exact where `sin² λ = 1 - 0.9996²`, one line on each
  side of the central meridian (`utmScale_equator_eq_one_iff`).

This is the spherical transverse Mercator projection; the ellipsoidal one
used by UTM in practice (the Gauss-Krüger series) is not covered.

### Geodesic

On a spherical Earth the shortest way between two places runs along a great
circle, and its length is the radius times the central angle, the angle
between the two places seen from the centre. The library defines the
central angle through the unit vectors of the two places (`direction`, the
same vector as the ellipsoid normal `GeodeticCoordinate.normal`) and proves

- the spherical law of cosines (`cos_centralAngle`) and the haversine
  formula (`haversine`);
- that the great-circle distance is a metric: symmetric, zero only between
  a place and itself, at most half the circumference, and satisfying the
  triangle inequality (`greatCircleDistance_comm`,
  `greatCircleDistance_eq_zero_iff`, `greatCircleDistance_le`,
  `greatCircleDistance_triangle`);
- the special cases: along a meridian the central angle is the difference
  in latitude and distances add up (`centralAngle_same_meridian`,
  `centralAngle_meridian_add`), along the equator it is the difference in
  longitude the shorter way round (`centralAngle_equator`), and the poles
  are antipodal (`centralAngle_poles`);
- that great circles are shortest. A path from `u` to `w` sampled at
  points in between turns through at least the central angle `θ`
  (`angle_le_sum_angle`, `greatCircleDistance_le_sum`), by the triangle
  inequality and induction. The great-circle arc
  `greatArc u w t = cos (t θ) u + sin (t θ) n`, with `n` the unit vector
  perpendicular to `u` towards `w`, runs from `u` to `w` on the sphere
  (`greatArc_zero`, `greatArc_one`, `norm_greatArc`), its points at
  fractions `s` and `t` are `|s - t| θ` apart (`angle_greatArc`), so
  however it is sampled in order the angles add up to exactly `θ`
  (`sum_angle_greatArc`). The points that make the triangle inequality an
  equality are exactly the points of the arc (`angle_add_angle_eq_iff`):
  splitting such a point along `u`, along `n` and the rest, equality forces
  the first two parts to be `cos α` and `sin α`, and the unit length leaves
  nothing for the rest;
- that the arc is the shortest curve. The length of a curve in a metric
  space is the supremum of such sums over all samplings in order
  (`angularLength`, valued in `ℝ≥0∞` since it may be infinite). Every curve
  from `u` to `w` is at least `θ` long (`angle_le_angularLength`), the arc
  is exactly `θ` long (`angularLength_greatArc`), and a curve on the sphere
  that is only `θ` long passes only through points of the arc
  (`mem_greatArc_of_angularLength_eq`);
- one minute of latitude on a 6371 km sphere is between 1853 m and 1854 m,
  which is where the nautical mile comes from (`arcMinute_bounds`).

The triangle inequality rests on the triangle inequality for angles between
unit vectors (`angle_le_angle_add_angle`), proved here. It was written when
Mathlib (`v4.16.0`) listed it only as `proof_wanted`; Mathlib has since proved
it as `InnerProductGeometry.angle_le_angle_add_angle`.

### Measuring on the sphere as map libraries do

The formulas that map libraries such as Turf.js evaluate for bearings, destinations, midpoints,
distances to lines and areas. They are proved over the real numbers; the rounding of floating-point
arithmetic is not covered.

- Bearing and destination (`Geodesic.Course`). Leaving at the computed bearing and going the central
  angle arrives, for any two positions (`course_bearing`), along the great-circle arc
  (`course_bearing_eq_greatArc`), and no other bearing does (`bearing_course`). The formulas for the
  latitude and longitude of the destination are right from everywhere but a pole (`direction_dest`).
  At a pole both arguments of the two-argument arctangent are zero (`dest_at_pole`), so programs that
  use it there return a longitude that does not follow the bearing; `course_north_pole` states the
  right one.
- Midpoint and arrival. Half the way is equally far from both ends (`angle_course_half`) and the middle
  of the arc (`course_half`). The final bearing is that of the way back plus half a turn
  (`hasDerivAt_course_arrival`).
- Nearest point of a great-circle arc (`Geodesic.NearestArc`). Two signs decide whether the foot of the
  perpendicular lies between the ends. The answer is on the arc (`nearestOnArc_mem`) and no point of the
  arc is nearer (`angle_nearestOnArc_le`). `cross_foot`, `cross_test_u` and `cross_test_w` connect it to
  the usual computation with cross products. Equal and opposite ends are excluded.
- Rhumb lines (`Projection.RhumbFormulas`). The rhumb line that leaves at the computed bearing arrives
  (`rhumbLon_rhumbBearing`), the computed distance is its length (`rhumbDelta_eq_curveLength`), also
  along a parallel (`rhumbDelta_parallel`) and in the other direction (`rhumbDelta_comm`), and the
  computed destination lies on it (`rhumbDest_on_line`). It is never shorter than
  the great circle (`Projection.RhumbLonger`, `greatCircleDistance_le_rhumb`). When the two are equal is
  not settled here.
- The area of a ring of longitudes and latitudes (`Projection.RingArea`), `R² / 2 · ∑ (λ_{i+2} - λ_i)
  sin φ_{i+1}`. It is the area on Lambert's cylindrical equal-area map (`lonLatRingArea_eq_area2`), so it
  is exact when the sides are straight on that map (`lonLatRingArea_eq_sum_band`), as meridians and
  parallels are, and not when they are great circles: for an eighth of the sphere with one corner at the
  pole it gives half (`lonLatRingArea_octant`), and all of it when the pole is written once for each
  meridian (`lonLatRingArea_octant_two_poles`). How far the two areas differ for small rings is not
  estimated here.

### Geodesic.EllipsoidDistance and Projection.MercatorDistance

`ellipsoidDist` is the least length of a continuous curve on the ellipsoid between two places; on the unit
sphere the same definition gives the central angle (`surfaceDist_sphere`). With `σ` the central angle that the
haversine formula gives for the geodetic coordinates, the distance lies between `(b² / a) σ` and `(a² / b) σ`
(`ellipsoidDist_bounds`); with the parametric latitudes it lies between `b σ` and `a σ`
(`ellipsoidDist_bounds_parametric`). On WGS 84 the haversine distance with the radius 6371008.8 m is therefore
within 0.57 % for every two places (`wgs84_haversine_mean_radius`). That a shortest curve exists is not proved.

On the Mercator map of the sphere the central angle is given exactly by the differences on the map
(`sin_half_sq_eq_mercator`). So the factor for a measured distance is the geometric mean of the two cosines, up
to an error of second order (`mercatorDist_bounds`, `centralAngle_bounds_mercatorDist`), and a circle of radius
`r` on the map is on the ground one of about `r cos φ₀` (`mercator_buffer_bounds`).

### Geodesic.AuxiliarySphere

Vincenty's and Karney's programs follow a great circle on Bessel's auxiliary sphere and correct the length and
the longitude by two integrals. For a great circle that crosses the equator with the azimuth `α₀`, the curve on
the ellipsoid built this way has the speed `b √(1 + k² sin² σ)`, `k² = e'² cos² α₀` (`hasDerivAt_auxPoint`,
`auxSpeed_eq`), satisfies Clairaut's relation (`clairaut_aux`) and is a geodesic: its unit tangent turns only
along the normal (`auxTangent_deriv_normal`). Meridians are left out. That these curves are the shortest ones,
the series for the integrals and the convergence of the iterations are not proved.

### Geodesic.PolygonArea

The area of a polygon on the ellipsoid as a sum of one integral for each side, the area between the side and the
equator (`ringArea`). If the ring passes north of the points of a region once more in one direction than in the
other, and equally often for all other points, the sum is the area of the region, with a sign for the direction
(`ringArea_eq`, `ringArea_eq_neg`). A ring once around a pole needs half of the area of the ellipsoid in addition
(`ringArea_around_pole`, `ellipsoidArea_whole`). Geodesics other than meridians are graphs over the longitude
(`exists_latitude`), and `sideArea_geodesic` gives their integral on the auxiliary sphere. Holes are subtracted
(`ellipsoidArea_sdiff_holes`). That a simple ring has these crossing numbers is a hypothesis; for the region
between two curves it is proved (`ringArea_between`). Longitudes are unwrapped. Series for the integral are not
covered.

### Spherical.ConvexPolygon

Convex polygons on the sphere as intersections of the hemispheres on the left of their sides. The area is the sum
of the interior angles less `(number of vertices - 2) π` (`area_polygonRegion`), by induction on the triangles at
the first vertex (`polygonRegion_succ`). Convexity follows from the vertices lying on the left of the sides
(`isConvex_of_left`). Choosing for each side the hemisphere that contains the sum of the vertices gives the same
region for both directions of the ring (`centroidRegion_eq`, `centroidRegion_reverse`). Polygons with a dent are
not covered.

### Spherical.CylinderCoordinates

Integrals over the space in the radius, the longitude and the sine of the latitude (`lintegral_spherical`), and
from them that the surface measure of the sphere is the image of the Lebesgue measure on longitude and sine
(`map_cylinder`). Uniform longitudes and sines are therefore uniform points, also inside a cell of longitudes and
latitudes (`surfaceArea_cell_inter`, `share_mul_cell`).

### Geodesic.DiscArea

Areas on the ellipsoid are between `a b` and `a²` times the areas on the unit sphere with the same longitudes and
the parametric latitudes (`area_comparison`). With the bounds for distances this gives the area of a geodesic
circle of radius `r` between `2 π a b (1 - cos (r / a))` and `2 π a² (1 - cos (r / b))`
(`geodesicDisc_area_bounds`). Longitudes lie in `(-π, π)`. The difference from a polygon with its vertices on the
circle is not covered.

### Geodesic.Andoyer

For a fixed geodesic, shorter than half a great circle on the auxiliary sphere, and a varying flattening `f`, the
formula of Lambert with parametric latitudes (`lambert_first_order`) and that of Andoyer with geodetic latitudes, as
in Boost.Geometry (`andoyer_first_order`), differ from the length by `o (f)`. There is no bound for a given `f`, and
none that is uniform near antipodal points. For the second-order formula of Thomas see `Geodesic.Thomas`.

### Geodesic.Vincenty

Vincenty's inverse method repeats `λ ↦ L + correction (λ)`. The correction changes at most at the rate
`3.1 f σ / sin σ` for a flattening `f ≤ 1/100` (`abs_deriv_correction_le`), so the iteration converges where that is
less than `1` (`vincenty_tendsto`), and with `f ≤ 1/298` for all pairs whose central angle, with parametric
latitudes, is at most `π - 0.044` (`vincenty_tendsto_earth`). For two places on the equator with
`(1 - f) π < L < π` successive values always differ by a fixed amount, and there is no limit (`vincenty_equator`,
`vincenty_equator_not_tendsto`). These are statements about real numbers. How near the distance from the limit is to
the length of the geodesic is not covered.

### Spherical.Rounding

A unit vector times `S`, rounded to whole coordinates, has a direction that differs by an angle whose sine is at most
`√3 / (2 S)` (`sin_angle_rounded_le`, `angle_rounded_le`). A point stays on its side of the great circle through two
points, all three rounded, if their determinant is more than `3 / S` (`tri_rounded_pos`). Points nearer to the great
circle may change sides.

### Geodesic.Shortest

A geodesic between two successive turns of its latitude is at most as long as any continuously differentiable curve
with the same ends that stays between the two parallels where it turns, and goes round the axis as often
(`geodesic_le_length`). The proof is a calibration (`rate_le`, `calibration_le_length`, `calibration_geodesic`).
Curves that leave this belt, geodesics past a turn and meridians are not covered, and so neither is the shortest
distance between two places in general.

### Spherical.RegularPolygon

The polygon with `n ≥ 3` vertices at equal distances on a circle of angular radius `r < π / 2` contains the circle of
radius `ρ` with `tan ρ = tan r cos (π / n)` and lies in the circle of radius `r`, which bounds its area
(`area_regular_bounds`). The ellipsoid is not covered.

### Geodesic.Thomas

The second-order formula of Thomas, as Boost.Geometry computes it with parametric latitudes, differs from the length
of a fixed geodesic, shorter than half a great circle on the auxiliary sphere, by `o (f²)` as the flattening `f` tends
to `0` (`thomas_second_order`). There is no bound for a given `f`, and none that is uniform near antipodal points.

### LongitudeWrap

The usual code for a longitude in `[-180, 180)`, with `fmod` and a correction of negative remainders, gives a number in
this range (`wrapLon_mem`) for the same longitude (`ofDegrees_wrapLon`), and it is the only one (`eq_wrapLon`).
Floating-point remainders are not covered.

- Web Mercator pixels with few digits (`Projection.MercatorPixel`). With longitudes in whole units of `10⁻⁷`
  degrees the column of zoom 14 comes out exactly without exceeding 32 bits (`tileX_exact`, `tileX_no_overflow`).
  Northward, the cubic Taylor polynomial around a tabulated latitude is off by at most `d⁴ / (4 c⁴)`
  (`abs_mercatorY_sub_cubic_le`): with a table every `1/32°` less than `10⁻⁵` pixels up to about `78.4°`
  (`cubic_pixel_mid`) and less than `3 · 10⁻⁴` in all of Web Mercator (`cubic_pixel_all`). Rounding in single
  precision is not covered.

### CRS

This layer does not formalise the EPSG specifications. It defines what a
coordinate reference system is as a mathematical object, and then
constructs WGS 84 and Web Mercator as examples of that definition.

- A `GeographicCRS` is given by its reference ellipsoid. Its coordinates
  are a geodetic latitude and longitude, and each one means a point of that
  ellipsoid (`GeographicCRS.toPoint_mem`), the ECEF position at height zero
  (`toPoint_eq_toECEF`).
- A `ProjectedCRS` is given by a geographic CRS, a domain of its
  coordinates, an image in the plane, and a forward map and an inverse
  that map each into the other and undo each other. The forward map is
  then a bijection from the domain onto the image (`forward_bijOn`), and
  projecting and unprojecting round-trip on each side
  (`unproject_project`, `project_unproject`).
- Coordinates carry their CRS in their type (`C.Coordinate`,
  `P.Coordinate`), so a coordinate cannot be read against the wrong system
  by accident.

The examples:

- `wgs84Geographic` is the geographic CRS on the WGS 84 ellipsoid.
- `webMercatorCRS` is the projected CRS over it whose forward map is
  `Projection.webMercator` (`webMercatorCRS_forward`) and whose inverse is
  built from `Projection.webMercatorInverse`. Its domain is the latitudes
  within `maxLatitude` (`webMercatorCRS_domain`), and a coordinate is in it
  exactly when its latitude is strictly between the poles and its
  projection lands in the square (`mem_webMercatorCRS_domain_iff`), which is
  the existing `Projection.y_mem_iff` seen from the CRS. The poles are
  outside it (`northPole_not_mem_webMercatorCRS_domain`).

A transformation between two geographic CRSs (`CRSTransformation`) is a
Helmert transformation between their frames, applied to three-dimensional
coordinates (`Coordinate3D`): to ECEF on the source ellipsoid, through the
Helmert transformation, and back to latitude, longitude and height on the
target ellipsoid, which exists by `toECEF_surjective`. The transformed
coordinate names the moved point (`toPoint3D_transform`), transforming back
returns to the same point (`toPoint3D_inverse_transform`), and distances are
multiplied by the scale (`dist_transform`).

#### Converting EPSG:4326 and EPSG:3857

`CRS/WebMercatorConversion.lean` connects the two constructed CRSs in the
form GIS users need: EPSG:4326, the WGS 84 geographic 2D CRS (latitude and
longitude, no height), to and from EPSG:3857, the Web Mercator projected 2D
CRS. "WGS 84" alone names a datum, not a CRS; this is the geographic 2D CRS
on it.

- It is a coordinate conversion by a projection within one datum, not a
  Helmert transformation: no ECEF position is involved, and the formulas are
  `webMercatorCRS.forward` and `inverse`, reused.
- The valid inputs and outputs are types: WGS 84 coordinates within the
  cut-off latitude (`WebMercatorValidCoordinate`) and Web Mercator
  coordinates in the square (`WebMercatorImageCoordinate`). `toWebMercator`
  and `fromWebMercator` undo each other (`fromWebMercator_toWebMercator`,
  `toWebMercator_fromWebMercator`) and form a bijection (`webMercatorEquiv`,
  `webMercatorConversion_bijOn`).
- The equator and prime meridian go to `y = 0` and `x = 0`, the cut-off
  latitudes to the top and bottom edges, and the antimeridian to the right
  edge; no longitude reaches the left edge.
- Latitude and longitude are named fields here. Whether a file or an API
  writes a coordinate as `(lat, lon)` or `(lon, lat)` is a matter of
  serialisation, separate from what the CRS means, and is not modelled.
- Heights, EPSG:4979 (geographic 3D) and ECEF are outside this conversion.

A datum is modelled only by its ellipsoid. Its realisations, units, axis
order and areas of use are outside the definition.

EPSG identifiers are kept apart from all of this. `CRS/EPSG.lean` attaches
`EPSG:4326` to `wgs84Geographic` and `EPSG:3857` to `webMercatorCRS` as
labels saying which published definitions they are meant to correspond to.
A label is not a proof of that correspondence. No theorem uses an
identifier, no EPSG table or constant is assumed, and CI checks that no
other file refers to the labels.

## Files

| File | Contents |
| --- | --- |
| `LeanGeodesy/Angle.lean` | Degrees, radians, degrees-minutes-seconds |
| `LeanGeodesy/Surface.lean` | Points in space, spheres, ellipsoids of revolution |
| `LeanGeodesy/SphereEllipsoid.lean` | Unit sphere as set and as type, spheres of radius `R`, the linear homeomorphism onto the ellipsoid, its distance bounds, parametric vs geodetic latitude |
| `LeanGeodesy/SphereEllipsoid/StereographicMercator.lean` | Polar stereographic through the Mercator ordinate |
| `LeanGeodesy/SphereEllipsoid/ChordApprox.lean` | Arc minus chord at most `θ³ / 24` |
| `LeanGeodesy/ReferenceEllipsoid.lean` | `a`, `f` and the derived `b`, `e²`, `e'²` |
| `LeanGeodesy/WGS84.lean` | WGS 84 and GRS 80, with bounds on derived values |
| `LeanGeodesy/GeodeticLongitude.lean` | Longitude as an angle modulo a full turn |
| `LeanGeodesy/GeodeticLatitude.lean` | Geodetic and geocentric latitude, the meridian ellipse |
| `LeanGeodesy/GeodeticCoordinate.lean` | Latitude, longitude, height and ECEF |
| `LeanGeodesy/ECEFInverse.lean` | From ECEF back to latitude, longitude and height |
| `LeanGeodesy/ECEFUniqueness.lean` | Uniqueness of the ellipsoidal ECEF inverse for `0 ≤ height`, and smooth curve arc-length agreement |
| `LeanGeodesy/Helmert.lean` | Helmert transformations and the linearised rotation |
| `LeanGeodesy/Curvature.lean` | Radii of curvature `M`, `N` and their derivatives, and the tangents of the ellipsoid |
| `LeanGeodesy/FirstFundamentalForm.lean` | E, F, G, the metric, `ds²`, speeds, angles, the area element |
| `LeanGeodesy/SecondFundamentalForm.lean` | Unit normal, Weingarten equations, second fundamental form, Euler curvature, principal, Gaussian and mean curvatures, Theorema Egregium |
| `LeanGeodesy/Geodesic/Ellipsoid.lean` | Affine geodesic equations in latitude and longitude, Christoffel form, and Clairaut's relation |
| `LeanGeodesy/MeridianArc.lean` | Meridian arc length as an integral of `M`, and its bounds |
| `LeanGeodesy/QuarterMeridian.lean` | The WGS 84 quarter meridian is 10001960 m to 10001975 m |
| `LeanGeodesy/Projection/Mercator.lean` | The Mercator function, its inverse, and conformality on the sphere |
| `LeanGeodesy/Projection/WebMercator.lean` | EPSG:3857, the square world, tiles, and distortion on the ellipsoid |
| `LeanGeodesy/Projection/Homeomorph.lean` | Mercator and Web Mercator as homeomorphisms on the right domains; why the antimeridian is cut |
| `LeanGeodesy/Projection/CutoffLatitude.lean` | The cut-off latitude is between 85.05° and 85.06° |
| `LeanGeodesy/Projection/Distortion.lean` | Scales, area scale, Tissot's indicatrix, conformality |
| `LeanGeodesy/Projection/Cylindrical.lean` | Mercator, plate carrée and Lambert; uniqueness |
| `LeanGeodesy/Projection/EqualArea.lean` | Lambert's equal-area projection, cell areas, Web Mercator's area scale |
| `LeanGeodesy/Projection/Azimuthal.lean` | Azimuthal equidistant projection; Mercator does not keep azimuths |
| `LeanGeodesy/Projection/Rhumb.lean` | Rhumb lines: constant bearing is a straight Mercator line |
| `LeanGeodesy/Projection/RhumbVsGreatCircle.lean` | Curve length; great circle versus rhumb line from 45° N 0° to 45° N 90° E |
| `LeanGeodesy/Geodesic/Course.lean` | Bearing, destination and midpoint on the sphere |
| `LeanGeodesy/Geodesic/NearestArc.lean` | The nearest point of a great-circle arc |
| `LeanGeodesy/Projection/RhumbFormulas.lean` | Bearing, distance and destination along a rhumb line |
| `LeanGeodesy/Projection/RhumbLonger.lean` | A rhumb line is never shorter than the great circle |
| `LeanGeodesy/Projection/MercatorDistance.lean` | Distances and circles measured on the Mercator map, with error bounds |
| `LeanGeodesy/Geodesic/EllipsoidDistance.lean` | Distance on the ellipsoid, and the error of the haversine formula |
| `LeanGeodesy/Geodesic/AuxiliarySphere.lean` | Geodesics on the ellipsoid from a great circle on Bessel's auxiliary sphere |
| `LeanGeodesy/Projection/MercatorPixel.lean` | Web Mercator pixels in whole numbers and by a table with a cubic |
| `LeanGeodesy/LongitudeWrap.lean` | Bringing a longitude into [-180, 180) with fmod |
| `LeanGeodesy/Geodesic/Thomas.lean` | The distance formula of Thomas is right to the second order in the flattening |
| `LeanGeodesy/Spherical/RegularPolygon.lean` | Bounds for a circle on the sphere drawn with n points |
| `LeanGeodesy/Geodesic/Shortest.lean` | A geodesic is the shortest way within its belt |
| `LeanGeodesy/Spherical/Rounding.lean` | Rounding unit vectors to whole coordinates: change of direction and of side |
| `LeanGeodesy/Geodesic/Vincenty.lean` | Where Vincenty's iteration converges, and where it does not |
| `LeanGeodesy/Geodesic/Andoyer.lean` | The distance formulas of Lambert and Andoyer are right to the first order in the flattening |
| `LeanGeodesy/Geodesic/DiscArea.lean` | Bounds for the area of a geodesic circle on the ellipsoid |
| `LeanGeodesy/Spherical/CylinderCoordinates.lean` | The surface measure from longitude and sine of the latitude; uniform points |
| `LeanGeodesy/Spherical/ConvexPolygon.lean` | Area of a convex polygon on the sphere; the side of the sum of the vertices |
| `LeanGeodesy/Geodesic/PolygonArea.lean` | Area of a polygon on the ellipsoid from one integral for each side; poles and holes |
| `LeanGeodesy/Spherical/HemisphereConvex.lean` | Intersections of hemispheres are convex, so a region with a dent is none |
| `LeanGeodesy/Projection/RingArea.lean` | What the usual sum for the area of a longitude-latitude ring means |
| `LeanGeodesy/Projection/Buffer.lean` | Azimuthal equidistant buffers: exact circles and disks, enlarged areas |
| `LeanGeodesy/Projection/FirstForm.lean` | The first fundamental form behind rhumb lines, cell areas and conformality |
| `LeanGeodesy/Tiles/Grid.lean` | The integer tile grid of Web Mercator |
| `LeanGeodesy/Tiles/Quadtree.lean` | The tile quadtree; tiles as quadtree paths |
| `LeanGeodesy/Tiles/Morton.lean` | Morton codes; tiles, paths and codes in bijection |
| `LeanGeodesy/Tiles/TileOfPoint.lean` | The tile of a point of Web Mercator, and its Morton code one level up |
| `LeanGeodesy/Tiles/Adjacency.lean` | Adjacent cells and tiles |
| `LeanGeodesy/Tiles/SpatialOrder.lean` | Spatial orders: ancestors, subtrees as index intervals, adjacency; Morton and Hilbert instances |
| `LeanGeodesy/Tiles/Hilbert.lean` | The Hilbert order: a bijection whose consecutive tiles share an edge, nested like the quadtree |
| `LeanGeodesy/Projection/TransverseMercator.lean` | Spherical transverse Mercator, conformality, UTM scale |
| `LeanGeodesy/Projection/Stereographic.lean` | Polar stereographic projection, radial bijection, conformality, UPS scale bounds |
| `LeanGeodesy/Geodesic.lean` | Central angle, haversine, great-circle distance as a metric |
| `LeanGeodesy/Spherical/Packing.lean` | Spherical discrete geometry: unit sphere, geodesic/chord/inner-product equivalences, cap packing equivalence, orthogonal and permutation invariance, Rankin simplex/orthoplex/`2d` bounds, exact Tammes optimality for `N = 2..6` |
| `LeanGeodesy/Spherical/Topology.lean` | Compactness of `UnitSphere`, continuity and topological equivalence of `geoDist` and `chordDist`, existence of optimal packing (`N ≥ 2`) and covering (`N ≥ 1`) configurations |
| `LeanGeodesy/Spherical/SurfaceMeasure.lean` | Mathlib polar surface measure transported to `UnitSphere`, total mass `4π`, finiteness, subset bounds, cap measurability, orthogonal invariance, and measurable radial-cone volume formula; cap area computation remains open |
| `LeanGeodesy/Spherical/Delsarte.lean` | Legendre polynomials `P₀..P₄`, positive semidefiniteness via traceless harmonic tensors, reusable Delsarte LP bound and tightness criterion, regular icosahedron, unconditional exact Tammes optimality for `N = 12` |
| `LeanGeodesy/Spherical/DelsarteCert.lean` | Kernel-decidable rational Delsarte LP certificate verifier (Bernstein basis on `[-1, s]`), soundness theorem, verified examples (`N ≤ 3, 4, 6, 11`), and invalid-certificate rejection tests |
| `LeanGeodesy/Spherical/ThreePoint.lean` | Three-point Gram matrix PSD, determinant identity `1 + 2 u v t - u² - v² - t² ≥ 0`, `S₃` symmetries, admissible three-point spherical-code domain, and off-diagonal triple decomposition |
| `LeanGeodesy/Spherical/BachocVallentin.lean` | Arbitrary-degree Bachoc–Vallentin three-point SDP kernel on `S²` (`bvQ` via tangent-plane complex projection), PSD of weighted triple sums, Cholesky + diagonally dominant PSD criterion, and reusable `bachocVallentin_bound` |
| `LeanGeodesy/Spherical/BachocVallentinCert.lean` | Kernel-decidable exact rational Bachoc–Vallentin SDP certificate verifier (`BVCert5`), `S₃`-symmetric SOS and `M = Rᵀ R + E` verification, and soundness theorem (`BVCert5.sound`) |
| `LeanGeodesy/Spherical/KissingNumber3.lean` | Certified rational degree-5 three-point SDP certificate (`< 12.99`), unconditional kernel proof of `K(3) = 12` (`kissingNumber_three_upper`, `kissingNumber_three_lower`, `kissingNumber_three_exact`), and invalid-certificate rejection tests |
| `LeanGeodesy/Spherical/Legendre12.lean` | Legendre polynomials `P₀..P₁₂`, positive semidefiniteness via the `bvQ` addition theorem (`sum_legendreP12_nonneg`), and `bachocVallentin_bound_with_legendre` |
| `LeanGeodesy/Spherical/BachocVallentinCert6.lean` | Kernel-decidable exact rational degree-6 + Legendre `P₁..P₁₂` Bachoc–Vallentin SDP certificate verifier (`BVCert6`, `BVCert6.sound`) |
| `LeanGeodesy/Spherical/Tammes18.lean` | Certified rational degree-6 + `P₁..P₁₂` SDP proof of `A(3, 313/500) ≤ 17` and `T(18) < arccos(313/500) < 51.25°` (improves Fejes Tóth 1943 and BV-17 monotonicity; weaker than Robinson 1961's `50.68095°`) |
| `LeanGeodesy/Spherical/Legendre16.lean` | Legendre polynomials `P₀..P₁₆`, positive semidefiniteness via the `bvQ` addition theorem (`sum_legendreP16_nonneg`), and Chebyshev-basis `bachocVallentin_cheb_bound_with_legendre16` |
| `LeanGeodesy/Spherical/BachocVallentinCert8.lean` | Kernel-decidable exact rational degree-8 + Legendre `P₁..P₁₆` Bachoc–Vallentin SDP certificate verifier (`BVCert8`, `BVCert8.sound`) with trimmed lower-triangular Cholesky (`isCholeskyDDLower`) |
| `LeanGeodesy/Spherical/Tammes18BV8.lean` | Certified rational degree-8 + `P₁..P₁₆` SDP proof of `A(3, 317/500) ≤ 17`, `T(18) < arccos(317/500) < 50.655°`, and `robinson18_strict_improvement` (strictly improves R. M. Robinson 1961's `50.68095°`) |
| `LeanGeodesy/Spherical/GramCode.lean` | Spherical codes in every real inner product space (`IsCodeIn`): Gram matrix facts (unit diagonal, entry sum `‖Σ xᵢ‖²`, distances, isometry invariance, `rank ≤ dim`), realization of every PSD matrix as a Gram matrix in `ℝᴺ` (`exists_gram_eq`) and of rank `≤ d` in `ℝᵈ` (`exists_gram_eq_of_rank_le`), so codes in dimension `d` are exactly PSD matrices with unit diagonal and rank `≤ d` (`exists_code_iff_gram_rank`); simplex bound in every dimension and its tight case (regular simplex, `N ≤ d + 1`); positive definite kernels closed under sums, nonnegative multiples and products (Schur), polynomials with nonnegative coefficients, the degree-2 Gegenbauer polynomial in dimension `d` |
| `LeanGeodesy/Spherical/Certificate.lean` | Common certificate layer: rational `LDLᵀ` PSD certificates (`posSemidef_of_ldlOK`), Gram-matrix SOS (`sos_nonneg`, `sos_nonneg_of_ldlOK`), LP weak duality and Farkas infeasibility with a rational checker (`lpDualOK_sound`), SDP weak duality via `tr(SX) ≥ 0`; the Delsarte LP bound for every positive kernel in every dimension (`delsarte_general`), specializing to the simplex bound, Rankin's `2d` bound for `s = 0`, and the degree-4 Legendre bound of `Delsarte.lean` (`delsarte_bound_of_general`) |
| `LeanGeodesy/HEALPix/Basic.lean` | The HEALPix projection (equatorial Lambert, polar Collignon) on the cylinder `|z| < 1`, its seam, its inverse, its image (the twelve-square staircase), periodicity and hemisphere symmetry |
| `LeanGeodesy/HEALPix/EqualArea.lean` | Archimedes' hat-box theorem in `(λ, z)`; the HEALPix Jacobian is `3π/8` everywhere, so the projection multiplies the area of every measurable set by `3π/8` (`volume_image_proj`) |
| `LeanGeodesy/HEALPix/Pixel.lean` | Cells and pixels: every pixel has area `4π/(12N²)` (`volume_pixel`, `volume_spix`); the `12N²` pixels partition the sphere without its poles; the hierarchy and the NESTED index through Morton codes; pixel centres on `4N - 1` rings of latitude |
| `LeanGeodesy/Tiles/Morton3D.lean` | Morton range queries (monotone codes, box ranges, 64-bit bound) and the 3D Morton code: bijection onto `Fin (8^z)`, octree parents and subtree intervals, monotonicity |
| `LeanGeodesy/S2/Cube.lean` | S2's cube projection (central, inverted on open faces, injective on the unit sphere) and the quadratic `uv ↔ st` transform |
| `LeanGeodesy/S2/CellId.lean` | S2 cell ids: 64-bit layout, injectivity, parents, descendants as one id range, Hilbert ordering with adjacency, nested cells of every point |
| `LeanGeodesy/H3/Aperture7.lean` | H3's aperture-7 hierarchy on the Eisenstein lattice: unique parent and digit, seven children, unique multi-resolution addresses, both rotations |
| `LeanGeodesy/H3/Index.lean` | Twelve pentagons from Euler's formula, `2 + 120 · 7^r` cells per resolution, the 64-bit index layout |
| `LeanGeodesy/Spherical/Covering.lean` | Closed/open caps and distance levels as inner-product sets (`mem_closedCap_iff`, `mem_openCap_iff`, `geoDist_eq_set_inner`), covering as convex-hull support and ball containment, supporting-plane bounds, spherical Voronoi cells, repeated and degenerate configurations; see `docs/COVERING.md` |
| `LeanGeodesy/Spherical/CoveringCert.lean` | Exact rational covering-radius checkers: `CoverTree` subdivisions of the six cube faces, box test `checkCover` and vertex (convex cone) test `checkCoverV` that rejects zero directions, `ratConfig`, soundness theorems; no hull or facet list needed |
| `LeanGeodesy/Spherical/CoveringBenchmarks.lean` | Octahedron (`coveringRadius_octahedron6`) and tetrahedron (`coveringRadius_tetrahedron4`, through the octahedron scaled into its edge midpoints) exact covering radii, hole lower bounds, `*_rejects_above`, vertex-test and zero-vector tests |
| `LeanGeodesy/Spherical/CoveringLowerBound.lean` | Bounds for every configuration from balanced supporting half-spaces (`cos_mul_sum_norm_le_of_halfSpaces`), global optimality `covering_2_optimal`, `covering_3_optimal`, `covering_4_optimal` (regular tetrahedron optimal) |
| `LeanGeodesy/Spherical/Jucovic9.lean` | Jucovič's 9-point covering (1960): quartic root `t⋆`, the nine points and their `D₃h` symmetries, the 14 hull faces as supporting planes, exact covering radius `coveringRadius_jucovicStar = arccos h⋆`, optimality within the symmetric family, and a conditional global statement under the explicit hypothesis `NinePointReduction` |
| `LeanGeodesy/Spherical/NinePoint.lean` | The 9-point problem decomposed: active (`jucovic_active_dist`) and inactive (`jucovic_slope_dist`) faces of Jucovič's configuration; the type by strict supporting planes (`FaceSupport`, `IsTTPSupported`, `IsTTP`) with what it implies (distinct points, non-collinear faces, face distances in `(0, 1]`, distinct face planes) and its invariances; Jucovič's configuration has the type (`isTTP_jucovicStar`); `TTPOptimal` and `OptimalIsTTP` as separate hypotheses with `coveringRadius_jucovicStar_le_of_TTP`; the harmonic-mean bound `arccos_le_coveringRadius_of_harmonic` with `TTPOptimal_of_harmonic`, sharp at Jucovič (`activeSum_jucovicStar`) |
| `LeanGeodesy/Spherical/NinePointReduce.lean` | Eliminating the equatorial points: the Gram condition for two planes through a point of the sphere (`gram_two_planes`), the bound `1/d₁ + 1/d₂ ≥ 2√(2/(1+c))` and its equality case (`inv_add_inv_sq_ge_of_gram`, `eq_of_inv_add_inv_sq_eq`), and equality at Jucovič's configuration (`jucovic_pair_equality`), the degenerate cases `c = ±1` (`gram_parallel`, `gram_antiparallel`) and the bound for planes with arbitrary normals (`face_pair_bound`) |
| `LeanGeodesy/Spherical/NinePointElim.lean` | The elimination of `A₀, A₁, A₂` made formal: the relaxation without the cross-`A` conditions (`RelaxedHarmonic`, a sufficient condition), the split into outer conditions and three independent subproblems (`relaxed_iff`), the reduced inequality in `B`, `C` with infima over the subproblems (`ReducedHarmonic`), `reduced_iff_relaxed`, the chain `TTPOptimal_of_reduced`, and sharpness at Jucovič's configuration (`reducedObjective_jucovicStar_le`, `JucovicSubMinimal`) |
| `LeanGeodesy/Spherical/NinePointAudit.lean` | Counterexamples to the non-strict statement used until 2026-11-28 (`not_TTPHarmonic_allEqual`, `not_TTPHarmonic_smallCircle`, against `TTPHarmonicWeak`) and the regression tests that the repaired type rejects both configurations under every labelling (`not_isTTP_allEqual`, `not_isTTP_smallCircle`) |
| `LeanGeodesy/CRS/Basic.lean` | Geographic and projected CRSs as mathematical objects |
| `LeanGeodesy/CRS/WGS84.lean` | The WGS 84 geographic CRS |
| `LeanGeodesy/CRS/WebMercator.lean` | The Web Mercator projected CRS over WGS 84 |
| `LeanGeodesy/CRS/WebMercatorConversion.lean` | EPSG:4326 geographic 2D to and from EPSG:3857, as a bijection |
| `LeanGeodesy/CRS/Transformation.lean` | Transformations between geographic CRSs through ECEF |
| `LeanGeodesy/CRS/EPSG.lean` | `EPSG:4326` and `EPSG:3857` as labels, used by no proof |
| `LeanGeodesy/AuthalicLatitude.lean` | The authalic latitude: Snyder's `q` and its derivative, monotone and bijective, equal areas of zones, the hat-box theorem of the ellipsoid (`ellipsoidArea_eq_volume_image`), HEALPix pixels of equal area on the ellipsoid (`ellipsoidArea_pixel`), Newton's step back. Convergence of the iteration and rounding are not treated |
| `LeanGeodesy/AuthalicShift.lean` | How far the authalic latitude is from the geodetic one: a bound for every ellipsoid (`authalicLat_shift`), below `0.0023` radians on WGS84 and GRS80 (`authalicLat_shift_earth`). The difference between the authalic latitudes of the two is not treated |
| `LeanGeodesy/ConformalLatitude.lean` | Web Mercator's height from the sine (`mercatorY_eq_half_log_sin`); the isometric latitude, its derivative `M / (N cos φ)` and bijectivity; the conformal latitude as programs compute it (`conformalTan_eq`), its derivative and Newton's step |
| `LeanGeodesy/Tiles/PaddedRange.lean` | Tile ranges with a margin shrink from zoom to zoom: inside at the last zoom means inside at all before, outside at one zoom means outside at all later |
| `LeanGeodesy/Tiles/GlobalId.lean` | One number for a tile of any zoom: injective, without gaps, parents; PMTiles (one face, Hilbert) and twelve faces (Morton), 64-bit bound |
| `LeanGeodesy/Tiles/Parts.lean` | Numbers `4 · 4^k + n` unique over all orders, below `2^53` up to order `24` (`nested_lt_iff`); a face split into files by its tiles of one order: each tile and its children in exactly one (`part_unique`, `part_children`); pixels as cells of a finer order |
| `LeanGeodesy/Tiles/Scheme.lean` | What a tile specification has to settle; rules, renaming, places added by hand, borders |
| `LeanGeodesy/Tiles/AxisRules.lean` | Rounding down, rounding up, staying inside and wrapping along one axis: where they differ |
| `LeanGeodesy/Tiles/WorldRule.lean` | Web Mercator held against `Scheme.Sound`; a rule for all longitudes |
| `LeanGeodesy/Tiles/RowTable.lean` | Rows counted from the south; when a table of tiles has one answer |
| `LeanGeodesy/Tiles/Directory.lean` | Directories of PMTiles: bytes, look-up, halving, leaves, depth of the numbers |
| `LeanGeodesy/Tiles/Lookup.lean` | The look-up of PMTiles readers: halving a list of entries, and leaf directories of any depth |
| `LeanGeodesy/Tiles/Numbers.lean` | Tile numbers apart, their size; positions as whole numbers of `10^-7` degrees |
| `LeanGeodesy/HEALPix/SchemeSound.lean` | The equal-area tiles held against `Scheme.Sound`, with and without the poles |
| `LeanGeodesy/VectorTile/Commands.lean` | Points, lines and rings as lists of numbers, read back; 32 bits |
| `LeanGeodesy/VectorTile/Counts.lean` | The minimum numbers of points of lines and rings, and leaving out repeated points |
| `LeanGeodesy/VectorTile/Seam.lean` | Rounding that fits between neighbouring tiles, lines across a seam, rounding twice |
| `LeanGeodesy/VectorTile/Winding.lean` | The sign of a ring under shifts, flips and rounding; outer rings and holes |
| `LeanGeodesy/VectorTile/Cover.lean` | Rounding a map of areas: no gap with shared points, no overlap when no triangle turns over; leaving out lost rings with their holes |
| `LeanGeodesy/MapLibre/Words.lean` | MapLibre tiles: columns of numbers by differences and runs, numbers as bytes |
| `LeanGeodesy/MapLibre/Topology.lean` | MapLibre tiles: the six kinds of shape in columns, read back in one way |
| `LeanGeodesy/MapLibre/Text.lean` | MapLibre tiles: missing values, strings, dictionaries, frames |
| `LeanGeodesy/MapLibre/Reader.lean` | MapLibre tiles: readers for bytes, and how their statements are joined |
| `LeanGeodesy/MapLibre/Blocks.lean` | MapLibre tiles: numbers in blocks (FastPFOR) |
| `LeanGeodesy/MapLibre/Stream.lean` | MapLibre tiles: streams of numbers, bits and vertices from their bytes |
| `LeanGeodesy/MapLibre/Layer.lean` | MapLibre tiles: a whole layer and a whole tile from their bytes |
| `LeanGeodesy/MapLibre/Trees.lean` | MapLibre tiles, version 2: triangles as trees and closed walks |
| `LeanGeodesy/MapLibre/Predicted.lean` | MapLibre tiles, version 2: vertices as differences from guesses |
| `LeanGeodesy/MapLibre/Lanes.lean` | MapLibre tiles, version 2: FastPFOR with four lanes |
| `LeanGeodesy/MapLibre/Flow.lean` | MapLibre tiles, version 2: streams of numbers, bits, strings and vertices |
| `LeanGeodesy/MapLibre/Layer2.lean` | MapLibre tiles, version 2: a whole layer, and a tile with both versions |
| `LeanGeodesy/MapLibre/Store.lean` | MapLibre tiles, version 2: every good layer can be written |
| `LeanGeodesy/VectorTile/Drop.lean` | Leaving out areas that rounding turned over: no gap for triangles, counterexamples for four corners and for a filled hole |
| `LeanGeodesy/Tiles/Resample.lean` | Weighted means and bilinear interpolation stay between their values, planes are reproduced, the quick mean of four opaque pixels equals the weighted one |
| `LeanGeodesy/Elevation/Residual.lean` | Elevations as rounded differences from a prediction: error bounds, no drift from level to level (`abs_chain_le`), drift when predicting from the originals (`openLoop_error`), zigzag and variable-length numbers |
| `LeanGeodesy/Elevation/TerrainRGB.lean` | Terrarium within `1/512` m and Mapbox Terrain-RGB within `1/20` m, inside the range of each format |
| `LeanGeodesy/Elevation/RangeCoder.lean` | The carry-less range coder with adaptive models: the loop ends, the code stays in the interval, decoding finds exactly the symbols written |
| `LeanGeodesy/Elevation/Predict.lean` | Predicting a tile from an ancestor: which one and which part of it, the offsets from the base-4 digits (`offset_eq`), each pixel read at its own place (`sample_place`), weights as multiples of `1 / 2^(g+1)`, tiles that are left out (`omitted_le`), orders that are held |
| `LeanGeodesy/Elevation/Exact.lean` | Stretching and rounding in 53 binary digits is exact when the height step is a power of two (`bilinear_exact`, `predict_exact`, `mean_exact`); other steps `1/d` have no exact form (`rep_inv_iff`), and storing in 32 bits changes a prediction (`tenth_differs`). Too large and too small numbers are not treated |
| `LeanGeodesy/Elevation/Neighbours.lean` | The gradient-adjusted prediction of CALIC: depends only on the shape (`predict_add`), exact on level ground, a whole number of sixteenths before rounding; the twelve contexts |
| `LeanGeodesy/Elevation/AdaptiveModel.lean` | The adaptive tables, escape symbol and gamma codes of `hpxd` version 4 as a model of the range coder (`hpxdModel`), reading back and injectivity for a whole tile, and the error bound with predictions from decoded neighbours |
| `LeanGeodesy/Axioms.lean` | Axiom audit of the main theorems |
