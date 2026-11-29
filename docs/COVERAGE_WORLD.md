# Coverage ledger: local frames, sampling and world construction

This ledger covers the geodesy needed to place generated worlds on the
Earth (local coordinate frames, local approximation, heights, area measure
and sampling, spherical harmonic analysis). The existing theorem tables are in
`README.md`. Status: **Complete**, **Partial**, **Counterexample**,
**Not Started**, **Blocked**.

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| L1 | ENU frame: orthonormal, right handed, ellipsoid normal | Complete | `east`, `north`, `up`, `inner_east_north`, `inner_east_up`, `inner_north_up`, `norm_east`, `norm_north`, `norm_up`, `east_cross_north`, `up_eq_normal` | |
| L2 | NED frame | Complete | `north_cross_east`, `ned`, `ned_eq_enu`, `norm_ned`, `swapNeg_det` (`LocalFrameTransform.lean`) | NED coordinates are ENU swapped and negated, a proper rotation of coordinates (determinant `+1`) |
| L3 | ECEF ↔ ENU for a fixed origin: reconstruction, isometry, inverse, change of origin and of frame | Complete | `enu`, `enu_reconstruct`, `norm_enu`, `enu_sub`, `dist_enu`; `ofEnu`, `ofEnu_enu`, `enu_ofEnu`, `enu_localToECEF`, `norm_ofEnu`, `enu_change_origin`, `norm_enu_ofEnu` (`LocalFrameTransform.lean`) | exact statements; the local-plane approximation is the separate row L6 |
| L4 | Frame degeneracy at the poles | Counterexample | `pole_frame_not_unique` | |
| L5 | Ellipsoidal vertical vs gravity vertical | Not Started | — | the gravity field and the geoid are not geometric and are not modelled |
| L6 | Local plane approximation: arc vs chord, tangent-plane height error | Partial | `SphereEllipsoid/ChordApprox.lean` (existing); `LocalApproximation.lean`: `drop_le`, `le_drop`, `horizontal_lt`, `sub_cube_lt_horizontal`, `chord_lt`, `arc_sub_chord_lt`, `drop_10km` | sphere only: curvature drop `d²/(2R)` to fourth order, horizontal and chord errors `O(d³/R²)`, 10 km gives 7.84 to 7.85 m; azimuth-dependent normal curvature on the ellipsoid is Euler's formula `normalCurvature_azimuth` with bounds `normalCurvature_bounds` (`SecondFundamentalForm.lean`, existing); a quantitative ellipsoidal drop with error bound is not stated |
| L7 | Area element in latitude–longitude coordinates | Complete | `areaElement_eq` (`M N cos φ`) | |
| L8 | Area-uniform sampling of latitude, bias of uniform latitude; Gaussian directions | Complete (latitude); Partial (directions) | `capFraction`, `uniform_latitude_biased`, `arcsin_sampling_cdf`; `direction`, `map_direction_stdGaussian`, `stdGaussian_singleton_zero`, `ae_norm_direction` (`GaussianDirection.lean`) | the normalised standard Gaussian direction is rotation invariant and almost surely on the sphere; uniqueness of the rotation invariant law on the sphere (hence equality with the uniform law), and the joint latitude–longitude law, not formalised |
| L9 | Orthometric height, geoid undulation, slope, aspect, surface gradient | Not Started | — | |
| L10 | Gegenbauer polynomials, spherical harmonics, addition theorem | Not Started | existing Legendre certificates in `Spherical/` are specialised to packing bounds | |
