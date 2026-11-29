# Coverage ledger: local frames, sampling and world construction

This ledger covers the geodesy needed to place generated worlds on the
Earth (local coordinate frames, local approximation, heights, area measure
and sampling, spherical harmonic analysis). The existing theorem tables are in
`README.md`. Status: **Complete**, **Partial**, **Counterexample**,
**Not Started**, **Blocked**.

| # | Topic | Status | Main names | Limitations |
| --- | --- | --- | --- | --- |
| L1 | ENU frame: orthonormal, right handed, ellipsoid normal | Complete | `east`, `north`, `up`, `inner_east_north`, `inner_east_up`, `inner_north_up`, `norm_east`, `norm_north`, `norm_up`, `east_cross_north`, `up_eq_normal` | |
| L2 | NED frame | Partial | `north_cross_east` | NED coordinates not packaged separately (they are a reordering of `enu`) |
| L3 | ECEF ↔ ENU for a fixed origin: reconstruction, isometry | Complete | `enu`, `enu_reconstruct`, `norm_enu`, `enu_sub`, `dist_enu` | |
| L4 | Frame degeneracy at the poles | Counterexample | `pole_frame_not_unique` | |
| L5 | Ellipsoidal vertical vs gravity vertical | Not Started | — | the gravity field and the geoid are not geometric and are not modelled |
| L6 | Local plane approximation: arc vs chord, tangent-plane height error | Partial | `SphereEllipsoid/ChordApprox.lean` (existing); `LocalApproximation.lean`: `drop_le`, `le_drop`, `horizontal_lt`, `sub_cube_lt_horizontal`, `chord_lt`, `arc_sub_chord_lt`, `drop_10km` | sphere only: curvature drop `d²/(2R)` to fourth order, horizontal and chord errors `O(d³/R²)`, 10 km gives 7.84 to 7.85 m; azimuth-dependent ellipsoidal drop not stated |
| L7 | Area element in latitude–longitude coordinates | Complete | `areaElement_eq` (`M N cos φ`) | |
| L8 | Area-uniform sampling of latitude, bias of uniform latitude | Complete | `capFraction`, `uniform_latitude_biased`, `arcsin_sampling_cdf` | joint law with longitude and rotation invariance of the sphere measure not formalised |
| L9 | Orthometric height, geoid undulation, slope, aspect, surface gradient | Not Started | — | |
| L10 | Gegenbauer polynomials, spherical harmonics, addition theorem | Not Started | existing Legendre certificates in `Spherical/` are specialised to packing bounds | |
