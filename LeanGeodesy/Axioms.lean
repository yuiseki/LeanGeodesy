import LeanGeodesy

/-!
# Axiom audit

Each theorem below may depend only on Lean's three standard axioms, which
come in through Mathlib's construction of the real numbers. If anything in
this project adds an `axiom` or leaves a proof unfinished (which shows up as
`sorryAx`), the expected messages stop matching and `lake build` fails.

This file is not imported by `LeanGeodesy`; the library's glob builds it.
-/

/-- info: 'Geodesy.degToRad_radToDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.degToRad_radToDeg

/-- info: 'Geodesy.radToDeg_degToRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.radToDeg_degToRad

/-- info: 'Geodesy.degToRad_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.degToRad_strictMono

/-- info: 'Geodesy.dms_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.dms_carry

/-- info: 'Geodesy.norm_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_sq_eq

/-- info: 'Geodesy.ellipsoid_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ellipsoid_self

/-- info: 'Geodesy.ReferenceEllipsoid.e2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.e2_eq

/-- info: 'Geodesy.ReferenceEllipsoid.ep2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.ep2_eq

/-- info: 'Geodesy.ReferenceEllipsoid.b_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.b_sq

/-- info: 'Geodesy.ReferenceEllipsoid.isSphere_tfae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.isSphere_tfae

/-- info: 'Geodesy.ReferenceEllipsoid.ofSphere_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.ofSphere_toSet

/-- info: 'Geodesy.wgs84_b_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84_b_bounds

/-- info: 'Geodesy.wgs84_e2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84_e2_bounds

/-- info: 'Geodesy.grs80_b_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.grs80_b_bounds

/-- info: 'Geodesy.wgs84_a_sub_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84_a_sub_b

/-- info: 'Geodesy.wgs84_b_sub_grs80_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84_b_sub_grs80_b

/-- info: 'Geodesy.GeodeticLongitude.toDegrees_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticLongitude.toDegrees_mem

/-- info: 'Geodesy.GeodeticLongitude.antimeridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticLongitude.antimeridian

/-- info: 'Geodesy.GeodeticLongitude.toDegrees_ofDegrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticLongitude.toDegrees_ofDegrees

/-- info: 'Geodesy.GeodeticLongitude.toDegrees_ofDegrees_neg180' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticLongitude.toDegrees_ofDegrees_neg180

/-- info: 'Geodesy.ReferenceEllipsoid.primeVerticalRadius_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.primeVerticalRadius_pi_div_two

/-- info: 'Geodesy.ReferenceEllipsoid.meridianPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianPoint_mem

/-- info: 'Geodesy.ReferenceEllipsoid.meridianNormal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianNormal_eq

/-- info: 'Geodesy.ReferenceEllipsoid.geocentric_tan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.geocentric_tan

/-- info: 'Geodesy.ReferenceEllipsoid.geocentric_tan_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.geocentric_tan_of_sphere

/-- info: 'Geodesy.ReferenceEllipsoid.abs_geocentric_tan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.abs_geocentric_tan_le

/-- info: 'Geodesy.GeodeticCoordinate.norm_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.norm_normal

/-- info: 'Geodesy.GeodeticCoordinate.surfacePoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.surfacePoint_mem

/-- info: 'Geodesy.GeodeticCoordinate.gradient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.gradient_eq

/-- info: 'Geodesy.GeodeticCoordinate.toECEF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.toECEF_eq

/-- info: 'Geodesy.GeodeticCoordinate.toECEF_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.toECEF_of_sphere

/-- info: 'Geodesy.GeodeticCoordinate.norm_toECEF_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.norm_toECEF_of_sphere

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_primeVerticalRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_primeVerticalRadius

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_meridianPoint_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_meridianPoint_fst

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_meridianPoint_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_meridianPoint_snd

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_ellipsoidPoint_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_ellipsoidPoint_lat

/-- info: 'Geodesy.ReferenceEllipsoid.norm_meridianTangent_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.norm_meridianTangent_sq

/-- info: 'Geodesy.ReferenceEllipsoid.inner_meridianTangent_parallelTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.inner_meridianTangent_parallelTangent

/-- info: 'Geodesy.ReferenceEllipsoid.N_div_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.N_div_M

/-- info: 'Geodesy.Projection.gd_mercatorY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.gd_mercatorY

/-- info: 'Geodesy.Projection.mercatorY_gd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercatorY_gd

/-- info: 'Geodesy.Projection.mercatorY_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercatorY_bijOn

/-- info: 'Geodesy.Projection.tendsto_mercatorY_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tendsto_mercatorY_pi_div_two

/-- info: 'Geodesy.Projection.hasDerivAt_mercatorY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_mercatorY

/-- info: 'Geodesy.Projection.mercatorY_eq_log_tan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercatorY_eq_log_tan

/-- info: 'Geodesy.Projection.spherePoint_eq_toECEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.spherePoint_eq_toECEF

/-- info: 'Geodesy.Projection.hasDerivAt_spherePoint_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_spherePoint_lat

/-- info: 'Geodesy.Projection.hasDerivAt_mercator_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_mercator_lat

/-- info: 'Geodesy.Projection.conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.conformal

/-- info: 'Geodesy.Projection.scaleFactor_60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.scaleFactor_60

/-- info: 'Geodesy.Projection.halfExtent_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.halfExtent_bounds

/-- info: 'Geodesy.Projection.x_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.x_mem

/-- info: 'Geodesy.Projection.y_maxLatitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.y_maxLatitude

/-- info: 'Geodesy.Projection.y_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.y_mem_iff

/-- info: 'Geodesy.Projection.webMercatorInverse_webMercator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.webMercatorInverse_webMercator

/-- info: 'Geodesy.Projection.pixel_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.pixel_mem

/-- info: 'Geodesy.Projection.groundResolution_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.groundResolution_eq

/-- info: 'Geodesy.Projection.groundResolution_zero_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.groundResolution_zero_bounds

/-- info: 'Geodesy.Projection.scale_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.scale_ratio

/-- info: 'Geodesy.Projection.meridianScale_eq_parallelScale_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.meridianScale_eq_parallelScale_of_sphere

/-- info: 'Geodesy.Projection.meridianScale_gt_parallelScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.meridianScale_gt_parallelScale

/-- info: 'Geodesy.Projection.wgs84_equator_scale_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.wgs84_equator_scale_ratio

/-- info: 'Geodesy.GeographicCRS.toPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeographicCRS.toPoint_mem

/-- info: 'Geodesy.GeographicCRS.toPoint_eq_toECEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeographicCRS.toPoint_eq_toECEF

/-- info: 'Geodesy.ProjectedCRS.unproject_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ProjectedCRS.unproject_project

/-- info: 'Geodesy.ProjectedCRS.project_unproject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ProjectedCRS.project_unproject

/-- info: 'Geodesy.ProjectedCRS.forward_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ProjectedCRS.forward_bijOn

/-- info: 'Geodesy.ProjectedCRS.inverse_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ProjectedCRS.inverse_bijOn

/-- info: 'Geodesy.ProjectedCRS.toPoint_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ProjectedCRS.toPoint_project

/-- info: 'Geodesy.wgs84Geographic_toPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84Geographic_toPoint_mem

/-- info: 'Geodesy.webMercatorCRS_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.webMercatorCRS_forward

/-- info: 'Geodesy.webMercatorCRS_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.webMercatorCRS_project

/-- info: 'Geodesy.webMercatorCRS_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.webMercatorCRS_domain

/-- info: 'Geodesy.mem_webMercatorCRS_domain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.mem_webMercatorCRS_domain_iff

/-- info: 'Geodesy.northPole_not_mem_webMercatorCRS_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.northPole_not_mem_webMercatorCRS_domain

/-- info: 'Geodesy.webMercatorCRS_unproject_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.webMercatorCRS_unproject_project

/-- info: 'Geodesy.webMercatorCRS_project_unproject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.webMercatorCRS_project_unproject

/-- info: 'Geodesy.Geodesic.angle_le_angle_add_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_le_angle_add_angle

/-- info: 'Geodesy.Geodesic.normal_eq_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.normal_eq_direction

/-- info: 'Geodesy.Geodesic.cos_centralAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.cos_centralAngle

/-- info: 'Geodesy.Geodesic.haversine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.haversine

/-- info: 'Geodesy.Geodesic.centralAngle_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.centralAngle_eq_zero_iff

/-- info: 'Geodesy.Geodesic.centralAngle_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.centralAngle_triangle

/-- info: 'Geodesy.Geodesic.centralAngle_same_meridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.centralAngle_same_meridian

/-- info: 'Geodesy.Geodesic.centralAngle_meridian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.centralAngle_meridian_add

/-- info: 'Geodesy.Geodesic.centralAngle_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.centralAngle_equator

/-- info: 'Geodesy.Geodesic.centralAngle_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.centralAngle_poles

/-- info: 'Geodesy.Geodesic.greatCircleDistance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.greatCircleDistance_le

/-- info: 'Geodesy.Geodesic.greatCircleDistance_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.greatCircleDistance_eq_zero_iff

/-- info: 'Geodesy.Geodesic.greatCircleDistance_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.greatCircleDistance_triangle

/-- info: 'Geodesy.Geodesic.arcMinute_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.arcMinute_bounds

/-- info: 'Geodesy.Projection.cos_maxLatitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cos_maxLatitude

/-- info: 'Geodesy.Projection.exp_pi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.exp_pi_bounds

/-- info: 'Geodesy.Projection.inv_cosh_pi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.inv_cosh_pi_bounds

/-- info: 'Geodesy.Projection.maxLatitude_deg_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.maxLatitude_deg_bounds

/-- info: 'Geodesy.Geodesic.angle_le_sum_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_le_sum_angle

/-- info: 'Geodesy.Geodesic.greatArc_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.greatArc_one

/-- info: 'Geodesy.Geodesic.norm_greatArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.norm_greatArc

/-- info: 'Geodesy.Geodesic.angle_greatArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_greatArc

/-- info: 'Geodesy.Geodesic.sum_angle_greatArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.sum_angle_greatArc

/-- info: 'Geodesy.Geodesic.angle_add_angle_greatArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_add_angle_greatArc

/-- info: 'Geodesy.Geodesic.greatCircleDistance_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.greatCircleDistance_le_sum

/-- info: 'Geodesy.Geodesic.eq_greatArc_of_angle_add_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.eq_greatArc_of_angle_add_angle

/-- info: 'Geodesy.Geodesic.angle_add_angle_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_add_angle_eq_iff

/-- info: 'Geodesy.Geodesic.angle_le_angularLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_le_angularLength

/-- info: 'Geodesy.Geodesic.angularLength_greatArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angularLength_greatArc

/-- info: 'Geodesy.Geodesic.angularLength_greatArc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angularLength_greatArc_le

/-- info: 'Geodesy.Geodesic.mem_greatArc_of_angularLength_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.mem_greatArc_of_angularLength_eq

/-- info: 'Geodesy.ReferenceEllipsoid.meridianRadius_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianRadius_zero

/-- info: 'Geodesy.ReferenceEllipsoid.meridianRadius_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianRadius_pi_div_two

/-- info: 'Geodesy.ReferenceEllipsoid.meridianRadius_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianRadius_mem

/-- info: 'Geodesy.ReferenceEllipsoid.meridianRadius_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianRadius_strictMonoOn

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_meridianArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_meridianArc

/-- info: 'Geodesy.ReferenceEllipsoid.meridianArc_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianArc_strictMono

/-- info: 'Geodesy.ReferenceEllipsoid.meridianArc_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianArc_neg

/-- info: 'Geodesy.ReferenceEllipsoid.meridianArc_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianArc_of_sphere

/-- info: 'Geodesy.ReferenceEllipsoid.meridianArc_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianArc_bounds

/-- info: 'Geodesy.ReferenceEllipsoid.meridianArc_band_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianArc_band_lt

/-- info: 'Geodesy.wgs84_first_degree_lt_last_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84_first_degree_lt_last_degree

/-- info: 'Geodesy.inv_cube_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.inv_cube_bounds

/-- info: 'Geodesy.integral_poly_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.integral_poly_sin

/-- info: 'Geodesy.ReferenceEllipsoid.meridianRadius_poly_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianRadius_poly_bounds

/-- info: 'Geodesy.ReferenceEllipsoid.quarterMeridian_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.quarterMeridian_bounds

/-- info: 'Geodesy.wgs84_quarterMeridian_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84_quarterMeridian_bounds

/-- info: 'Geodesy.GeodeticCoordinate.ecefLongitude_toECEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.ecefLongitude_toECEF

/-- info: 'Geodesy.GeodeticCoordinate.toECEF_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.toECEF_p

/-- info: 'Geodesy.GeodeticCoordinate.latitudeResidual_toECEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.latitudeResidual_toECEF

/-- info: 'Geodesy.GeodeticCoordinate.height_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.height_eq

/-- info: 'Geodesy.exists_latitudeResidual_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.exists_latitudeResidual_eq_zero

/-- info: 'Geodesy.toECEF_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toECEF_surjective

/-- info: 'Geodesy.sphereInverse_toECEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.sphereInverse_toECEF

/-- info: 'Geodesy.Helmert.dist_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Helmert.dist_apply

/-- info: 'Geodesy.Helmert.comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Helmert.comp_apply

/-- info: 'Geodesy.Helmert.inv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Helmert.inv_apply

/-- info: 'Geodesy.Helmert.apply_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Helmert.apply_inv

/-- info: 'Geodesy.norm_cross_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_cross_sq

/-- info: 'Geodesy.norm_smallRotation_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_smallRotation_sq

/-- info: 'Geodesy.norm_smallRotation_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_smallRotation_eq_iff

/-- info: 'Geodesy.norm_smallRotation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_smallRotation_le

/-- info: 'Geodesy.smallRotation_error_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.smallRotation_error_small

/-- info: 'Geodesy.GeographicCRS.toPoint3D_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeographicCRS.toPoint3D_surjective

/-- info: 'Geodesy.CRSTransformation.toPoint3D_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.CRSTransformation.toPoint3D_transform

/-- info: 'Geodesy.CRSTransformation.toPoint3D_inverse_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.CRSTransformation.toPoint3D_inverse_transform

/-- info: 'Geodesy.CRSTransformation.dist_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.CRSTransformation.dist_transform

/-- info: 'Geodesy.Projection.LocalDistortion.tissot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.LocalDistortion.tissot

/-- info: 'Geodesy.Projection.LocalDistortion.areaScale_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.LocalDistortion.areaScale_of_orthogonal

/-- info: 'Geodesy.Projection.LocalDistortion.isConformal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.LocalDistortion.isConformal_iff

/-- info: 'Geodesy.Projection.LocalDistortion.areaScale_of_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.LocalDistortion.areaScale_of_isConformal

/-- info: 'Geodesy.Projection.cylindrical_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cylindrical_h

/-- info: 'Geodesy.Projection.cylindrical_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cylindrical_k

/-- info: 'Geodesy.Projection.cylindrical_areaScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cylindrical_areaScale

/-- info: 'Geodesy.Projection.cylindrical_isConformal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cylindrical_isConformal_iff

/-- info: 'Geodesy.Projection.cylindrical_isEqualArea_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cylindrical_isEqualArea_iff

/-- info: 'Geodesy.Projection.mercator_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercator_isConformal

/-- info: 'Geodesy.Projection.mercator_areaScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercator_areaScale

/-- info: 'Geodesy.Projection.plateCarree_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.plateCarree_h

/-- info: 'Geodesy.Projection.lambert_isEqualArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.lambert_isEqualArea

/-- info: 'Geodesy.Projection.eq_mercatorY_of_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.eq_mercatorY_of_isConformal

/-- info: 'Geodesy.Projection.eq_sin_of_isEqualArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.eq_sin_of_isEqualArea

/-- info: 'Geodesy.Projection.eq_zero_of_isConformal_of_isEqualArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.eq_zero_of_isConformal_of_isEqualArea

/-- info: 'Geodesy.Projection.ellipsoidalMercator_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.ellipsoidalMercator_h

/-- info: 'Geodesy.Projection.ellipsoidalMercator_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.ellipsoidalMercator_k

/-- info: 'Geodesy.Projection.ellipsoidalMercator_not_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.ellipsoidalMercator_not_isConformal

/-- info: 'Geodesy.Projection.tmY_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tmY_central

/-- info: 'Geodesy.Projection.tmB_sq_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tmB_sq_lt_one

/-- info: 'Geodesy.Projection.hasDerivAt_mercatorY_arcsin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_mercatorY_arcsin

/-- info: 'Geodesy.Projection.hasDerivAt_tmX_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_tmX_lat

/-- info: 'Geodesy.Projection.hasDerivAt_tmX_lon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_tmX_lon

/-- info: 'Geodesy.Projection.hasDerivAt_tmY_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_tmY_lat

/-- info: 'Geodesy.Projection.hasDerivAt_tmY_lon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_tmY_lon

/-- info: 'Geodesy.Projection.tm_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tm_orthogonal

/-- info: 'Geodesy.Projection.tm_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tm_h

/-- info: 'Geodesy.Projection.tm_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tm_k

/-- info: 'Geodesy.Projection.tm_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tm_isConformal

/-- info: 'Geodesy.Projection.tmScale_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tmScale_central

/-- info: 'Geodesy.Projection.one_lt_tmScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.one_lt_tmScale

/-- info: 'Geodesy.Projection.utmScale_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.utmScale_bounds

/-- info: 'Geodesy.Projection.utmScale_equator_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.utmScale_equator_eq_one_iff

/-- info: 'Geodesy.toWebMercator_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_pt

/-- info: 'Geodesy.fromWebMercator_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.fromWebMercator_lat

/-- info: 'Geodesy.fromWebMercator_lon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.fromWebMercator_lon

/-- info: 'Geodesy.fromWebMercator_toWebMercator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.fromWebMercator_toWebMercator

/-- info: 'Geodesy.toWebMercator_fromWebMercator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_fromWebMercator

/-- info: 'Geodesy.webMercatorConversion_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.webMercatorConversion_bijOn

/-- info: 'Geodesy.toWebMercator_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_equator

/-- info: 'Geodesy.toWebMercator_primeMeridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_primeMeridian

/-- info: 'Geodesy.toWebMercator_maxLatitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_maxLatitude

/-- info: 'Geodesy.toWebMercator_neg_maxLatitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_neg_maxLatitude

/-- info: 'Geodesy.toWebMercator_antimeridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_antimeridian

/-- info: 'Geodesy.toWebMercator_x_ne_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.toWebMercator_x_ne_left

/-- info: 'Geodesy.Projection.sphereCellArea_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.sphereCellArea_eq

/-- info: 'Geodesy.Projection.lambertCylindrical_preserves_cellArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.lambertCylindrical_preserves_cellArea

/-- info: 'Geodesy.Projection.mercatorY_sub_sin_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercatorY_sub_sin_strictMonoOn

/-- info: 'Geodesy.Projection.mercator_enlarges_cellArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercator_enlarges_cellArea

/-- info: 'Geodesy.Projection.lambertCylindrical_not_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.lambertCylindrical_not_isConformal

/-- info: 'Geodesy.Projection.webMercator_areaScale_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.webMercator_areaScale_gt_one

/-- info: 'Geodesy.Projection.webMercator_not_isEqualArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.webMercator_not_isEqualArea

/-- info: 'Geodesy.Projection.wgs84_webMercator_not_isEqualArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.wgs84_webMercator_not_isEqualArea

/-- info: 'Geodesy.Projection.angle_northPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.angle_northPole

/-- info: 'Geodesy.Projection.arcNormal_northPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.arcNormal_northPole

/-- info: 'Geodesy.Projection.hasDerivAt_greatArc_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_greatArc_zero

/-- info: 'Geodesy.Projection.azimuthalEquidistant_preserves_azimuth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.azimuthalEquidistant_preserves_azimuth

/-- info: 'Geodesy.Projection.azimuthalEquidistant_preserves_distanceFromCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.azimuthalEquidistant_preserves_distanceFromCentre

/-- info: 'Geodesy.Projection.azimuthalEquidistant_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.azimuthalEquidistant_h

/-- info: 'Geodesy.Projection.one_lt_azimuthalEquidistant_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.one_lt_azimuthalEquidistant_k

/-- info: 'Geodesy.Projection.azimuthalEquidistant_not_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.azimuthalEquidistant_not_isConformal

/-- info: 'Geodesy.Projection.azimuthalEquidistant_not_isEqualArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.azimuthalEquidistant_not_isEqualArea

/-- info: 'Geodesy.Projection.mercator_not_preserves_azimuth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercator_not_preserves_azimuth

/-- info: 'Geodesy.Projection.webMercator_not_preserves_azimuth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.webMercator_not_preserves_azimuth

/-- info: 'Geodesy.Projection.hasDerivAt_latitudeCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasDerivAt_latitudeCurve

/-- info: 'Geodesy.Projection.northComponent_latitudeCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.northComponent_latitudeCurve

/-- info: 'Geodesy.Projection.eastComponent_latitudeCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.eastComponent_latitudeCurve

/-- info: 'Geodesy.Projection.hasBearing_latitudeCurve_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.hasBearing_latitudeCurve_iff

/-- info: 'Geodesy.Projection.rhumb_hasBearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumb_hasBearing

/-- info: 'Geodesy.Projection.mercator_rhumb_on_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercator_rhumb_on_line

/-- info: 'Geodesy.Projection.constantBearing_iff_mercatorLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.constantBearing_iff_mercatorLine

/-- info: 'Geodesy.Projection.norm_rhumb_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.norm_rhumb_tangent

/-- info: 'Geodesy.Projection.rhumb_curveLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumb_curveLength

/-- info: 'Geodesy.Projection.parallel_hasBearing_east' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.parallel_hasBearing_east

/-- info: 'Geodesy.Projection.parallel_curveLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.parallel_curveLength

/-- info: 'Geodesy.Projection.centralAngle_A_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.centralAngle_A_B

/-- info: 'Geodesy.Projection.greatCircleDistance_A_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.greatCircleDistance_A_B

/-- info: 'Geodesy.Projection.greatCircle_initial_not_east' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.greatCircle_initial_not_east

/-- info: 'Geodesy.Projection.greatArc_midpoint_not_on_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.greatArc_midpoint_not_on_parallel

/-- info: 'Geodesy.Projection.greatCircleDistance_lt_rhumb_A_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.greatCircleDistance_lt_rhumb_A_B

/-- info: 'Geodesy.Projection.mercator_distance_scaled_A_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercator_distance_scaled_A_B

/-- info: 'Geodesy.Projection.norm_azimuthalEquidistant_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.norm_azimuthalEquidistant_eq_iff

/-- info: 'Geodesy.Projection.aeqd_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.aeqd_preimage

/-- info: 'Geodesy.Projection.image_geodesicCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.image_geodesicCircle

/-- info: 'Geodesy.Projection.image_geodesicDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.image_geodesicDisk

/-- info: 'Geodesy.Projection.mem_geodesicDisk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mem_geodesicDisk_iff

/-- info: 'Geodesy.Projection.capArea_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.capArea_eq

/-- info: 'Geodesy.Projection.volume_closedBall_E2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.volume_closedBall_E2

/-- info: 'Geodesy.Projection.volume_image_geodesicDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.volume_image_geodesicDisk

/-- info: 'Geodesy.Projection.azimuthalEquidistant_enlarges_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.azimuthalEquidistant_enlarges_buffer

/-- info: 'Geodesy.ReferenceEllipsoid.firstFormE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.firstFormE_eq

/-- info: 'Geodesy.ReferenceEllipsoid.firstFormF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.firstFormF_eq

/-- info: 'Geodesy.ReferenceEllipsoid.firstFormG_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.firstFormG_eq

/-- info: 'Geodesy.ReferenceEllipsoid.firstFormG_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.firstFormG_pole

/-- info: 'Geodesy.ReferenceEllipsoid.metric_eq_EFG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.metric_eq_EFG

/-- info: 'Geodesy.ReferenceEllipsoid.metric_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.metric_comm

/-- info: 'Geodesy.ReferenceEllipsoid.metric_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.metric_add_left

/-- info: 'Geodesy.ReferenceEllipsoid.metric_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.metric_smul_left

/-- info: 'Geodesy.ReferenceEllipsoid.firstForm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.firstForm_nonneg

/-- info: 'Geodesy.ReferenceEllipsoid.metric_self_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.metric_self_eq_zero_iff

/-- info: 'Geodesy.ReferenceEllipsoid.firstForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.firstForm_pos

/-- info: 'Geodesy.ReferenceEllipsoid.inner_dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.inner_dr

/-- info: 'Geodesy.ReferenceEllipsoid.norm_dr_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.norm_dr_sq

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_curve

/-- info: 'Geodesy.ReferenceEllipsoid.speed_sq_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.speed_sq_curve

/-- info: 'Geodesy.ReferenceEllipsoid.cos_angle_dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.cos_angle_dr

/-- info: 'Geodesy.ReferenceEllipsoid.metric_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.metric_eq_zero_iff

/-- info: 'Geodesy.ReferenceEllipsoid.areaElement_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.areaElement_eq

/-- info: 'Geodesy.ReferenceEllipsoid.areaElement_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.areaElement_pos

/-- info: 'Geodesy.ReferenceEllipsoid.meridianRadius_ofSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.meridianRadius_ofSphere

/-- info: 'Geodesy.ReferenceEllipsoid.primeVerticalRadius_ofSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.primeVerticalRadius_ofSphere

/-- info: 'Geodesy.ReferenceEllipsoid.firstForm_ofSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.firstForm_ofSphere

/-- info: 'Geodesy.ReferenceEllipsoid.areaElement_ofSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.areaElement_ofSphere

/-- info: 'Geodesy.Projection.norm_sq_latitudeCurve_eq_firstForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.norm_sq_latitudeCurve_eq_firstForm

/-- info: 'Geodesy.Projection.rhumb_speed_sq_eq_firstForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumb_speed_sq_eq_firstForm

/-- info: 'Geodesy.Projection.sphereCellArea_integrand_eq_areaElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.sphereCellArea_integrand_eq_areaElement

/-- info: 'Geodesy.Projection.LocalDistortion.ofEllipsoid_lengths_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.LocalDistortion.ofEllipsoid_lengths_sq

/-- info: 'Geodesy.Projection.isConformal_iff_firstForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.isConformal_iff_firstForm

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.hasDerivAt_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.hasDerivAt_position

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_vel_rLon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_vel_rLon

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_velocity_deriv_parallelTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_velocity_deriv_parallelTangent

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.hasDerivAt_G_mul_lon'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.hasDerivAt_G_mul_lon'

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.clairaut_G_mul_lon'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.clairaut_G_mul_lon'

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_vel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_vel

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_speed_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_speed_const

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.sinAzimuth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.sinAzimuth_eq

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.clairaut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.clairaut

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.isGeodesicAt_of_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.isGeodesicAt_of_conserved

/-- info: 'Geodesy.ReferenceEllipsoid.parallelCurve_isGeodesic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.parallelCurve_isGeodesic_iff

/-- info: 'Geodesy.ReferenceEllipsoid.equator_isGeodesic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.equator_isGeodesic

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_meridianRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_meridianRadius

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_firstFormE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_firstFormE

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_firstFormG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_firstFormG

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.hasDerivAt_rLat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.hasDerivAt_rLat

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_vel_rLat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_vel_rLat

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_vel_rLat'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_vel_rLat'

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_rLat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_rLat

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_latitude_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_latitude_equation

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_longitude_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_longitude_equation

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_latitude_equation_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.geodesic_latitude_equation_christoffel

/-- info: 'Geodesy.ReferenceEllipsoid.parallelCurve_latitude_equation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.parallelCurve_latitude_equation_iff

/-- info: 'Geodesy.Projection.areaScale_ofEllipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.areaScale_ofEllipsoid

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_rLon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_rLon

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.isGeodesicAt_iff_equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.isGeodesicAt_iff_equations

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.isGeodesic_iff_equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.isGeodesic_iff_equations

/-- info: 'Geodesy.Projection.sqrt_firstForm_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.sqrt_firstForm_lat

/-- info: 'Geodesy.Projection.norm_deriv_meridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.norm_deriv_meridian

/-- info: 'Geodesy.Projection.meridianArc_eq_curveLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.meridianArc_eq_curveLength

/-- info: 'Geodesy.Projection.tileX_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileX_spec

/-- info: 'Geodesy.Projection.tileX_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileX_lt

/-- info: 'Geodesy.Projection.tileY_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileY_lt

/-- info: 'Geodesy.Projection.tileX_halfExtent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileX_halfExtent

/-- info: 'Geodesy.Projection.tileX_succ_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileX_succ_div_two

/-- info: 'Geodesy.Projection.tileY_succ_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileY_succ_div_two

/-- info: 'Geodesy.Projection.tileX_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileX_succ_eq

/-- info: 'Geodesy.Tiles.parent_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.parent_eq_iff

/-- info: 'Geodesy.Tiles.card_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.card_children

/-- info: 'Geodesy.Tiles.tileEquivPath_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.tileEquivPath_succ

/-- info: 'Geodesy.Tiles.mortonEquiv_eq_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonEquiv_eq_trans

/-- info: 'Geodesy.Tiles.tile_path_morton_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.tile_path_morton_bijective

/-- info: 'Geodesy.Tiles.mortonEquiv_succ_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonEquiv_succ_val

/-- info: 'Geodesy.Tiles.mortonEquiv_val_eq_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonEquiv_val_eq_path

/-- info: 'Geodesy.Tiles.mortonEquiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonEquiv_val

/-- info: 'Geodesy.Tiles.morton_div_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_div_four

/-- info: 'Geodesy.Tiles.morton_mod_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_mod_four

/-- info: 'Geodesy.Tiles.morton_eq_interleave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_eq_interleave

/-- info: 'Geodesy.Tiles.parent_tileOfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.parent_tileOfPoint

/-- info: 'Geodesy.Tiles.morton_tileOfPoint_succ_div_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_tileOfPoint_succ_div_four

/-- info: 'Geodesy.Tiles.tileOfPoint_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.tileOfPoint_surjective

/-- info: 'Geodesy.Tiles.morton_jumps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_jumps

/-- info: 'Geodesy.Tiles.mortonDecode_morton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonDecode_morton

/-- info: 'Geodesy.Tiles.morton_mortonDecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_mortonDecode

/-- info: 'Geodesy.Tiles.mortonDecode_lt_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonDecode_lt_fst

/-- info: 'Geodesy.Tiles.mortonDecode_lt_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonDecode_lt_snd

/-- info: 'Geodesy.Tiles.hilbertD_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_lt

/-- info: 'Geodesy.Tiles.hilbertD_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_zero

/-- info: 'Geodesy.Tiles.hilbertD_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_last

/-- info: 'Geodesy.Tiles.hilbertD_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_adj

/-- info: 'Geodesy.Tiles.hilbertD_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_inj

/-- info: 'Geodesy.Tiles.hilbertD_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_injective

/-- info: 'Geodesy.Tiles.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.encode_decode

/-- info: 'Geodesy.Tiles.decode_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.decode_encode

/-- info: 'Geodesy.Tiles.hilbert_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbert_adjacent

/-- info: 'Geodesy.Tiles.hilbertD_halve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_halve

/-- info: 'Geodesy.Tiles.parent_hilbert_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.parent_hilbert_decode

/-- info: 'Geodesy.Tiles.morton_not_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_not_adjacent

/-- info: 'Geodesy.Tiles.AdjN.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.AdjN.symm

/-- info: 'Geodesy.Tiles.AdjN.irrefl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.AdjN.irrefl

/-- info: 'Geodesy.Tiles.Adjacent.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Adjacent.symm

/-- info: 'Geodesy.Tiles.Adjacent.ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Adjacent.ne

/-- info: 'Geodesy.Tiles.quadUnplace_quadPlace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.quadUnplace_quadPlace

/-- info: 'Geodesy.Tiles.quadUnplace_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.quadUnplace_spec

/-- info: 'Geodesy.Tiles.hilbertE_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertE_lt

/-- info: 'Geodesy.Tiles.hilbertE_hilbertD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertE_hilbertD

/-- info: 'Geodesy.Tiles.hilbertD_hilbertE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertD_hilbertE

/-- info: 'Geodesy.Tiles.hilbertE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertE

/-- info: 'Geodesy.Tiles.encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.encode

/-- info: 'Geodesy.Tiles.decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.decode

/-- info: 'Geodesy.Tiles.hilbertEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertEquiv

/-- info: 'Geodesy.Tiles.ancestor_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ancestor_val

/-- info: 'Geodesy.Tiles.ancestor_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ancestor_decode

/-- info: 'Geodesy.Tiles.div_eq_iff_mem_interval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.div_eq_iff_mem_interval

/-- info: 'Geodesy.Tiles.ancestor_eq_iff_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ancestor_eq_iff_encode

/-- info: 'Geodesy.Tiles.ancestor_eq_iff_encode_mem_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ancestor_eq_iff_encode_mem_interval

/-- info: 'Geodesy.Tiles.ancestor_decode_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ancestor_decode_eq_iff

/-- info: 'Geodesy.Tiles.subtree_eq_decode_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.subtree_eq_decode_interval

/-- info: 'Geodesy.Tiles.SpatialOrder.index_ancestor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.SpatialOrder.index_ancestor

/-- info: 'Geodesy.Tiles.SpatialOrder.ancestor_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.SpatialOrder.ancestor_eq_iff

/-- info: 'Geodesy.Tiles.SpatialOrder.ancestor_eq_iff_mem_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.SpatialOrder.ancestor_eq_iff_mem_interval

/-- info: 'Geodesy.Tiles.SpatialOrder.ancestor_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.SpatialOrder.ancestor_symm

/-- info: 'Geodesy.Tiles.SpatialOrder.subtree_eq_symm_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.SpatialOrder.subtree_eq_symm_interval

/-- info: 'Geodesy.Tiles.hilbertOrder_isAdjacentOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.hilbertOrder_isAdjacentOrder

/-- info: 'Geodesy.Tiles.mortonOrder_not_isAdjacentOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonOrder_not_isAdjacentOrder

/-- info: 'Geodesy.Tiles.morton_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_ancestor

/-- info: 'Geodesy.Tiles.morton_ancestor_eq_iff_mem_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_ancestor_eq_iff_mem_interval

/-- info: 'Geodesy.Tiles.morton_subtree_eq_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_subtree_eq_interval

/-- info: 'Geodesy.Projection.mercatorHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercatorHomeomorph

/-- info: 'Geodesy.Projection.webMercatorHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.webMercatorHomeomorph

/-- info: 'Geodesy.Projection.webMercatorHomeomorph_eq_webMercator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.webMercatorHomeomorph_eq_webMercator

/-- info: 'Geodesy.Projection.not_continuousAt_webMercatorX_antimeridian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.not_continuousAt_webMercatorX_antimeridian

/-- info: 'Geodesy.Tiles.ancestorN_eq_ancestor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ancestorN_eq_ancestor

/-- info: 'Geodesy.Tiles.parentN_eq_parent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.parentN_eq_parent

/-- info: 'Geodesy.Tiles.mortonInSubtree_iff_interval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonInSubtree_iff_interval

/-- info: 'Geodesy.Tiles.mortonInSubtree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mortonInSubtree_iff

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_unitNormal_lat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_unitNormal_lat

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_unitNormal_lon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_unitNormal_lon

/-- info: 'Geodesy.ReferenceEllipsoid.secondForm_eq_LMN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.secondForm_eq_LMN

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_unitNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.inner_acc_unitNormal

/-- info: 'Geodesy.ReferenceEllipsoid.normalCurvature_azimuth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.normalCurvature_azimuth

/-- info: 'Geodesy.ReferenceEllipsoid.normalCurvature_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.normalCurvature_bounds

/-- info: 'Geodesy.ReferenceEllipsoid.gaussianCurvature_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.gaussianCurvature_eq_det

/-- info: 'Geodesy.ReferenceEllipsoid.gaussianCurvature_eq_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.gaussianCurvature_eq_intrinsic

/-- info: 'Geodesy.GeodeticCoordinate.lat_height_eq_of_toECEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.lat_height_eq_of_toECEF

/-- info: 'Geodesy.GeodeticCoordinate.toECEF_injective_off_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.GeodeticCoordinate.toECEF_injective_off_poles

/-- info: 'Geodesy.ReferenceEllipsoid.EllipsoidCurve.curveLength_eq_integral_firstForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.EllipsoidCurve.curveLength_eq_integral_firstForm

/-- info: 'Geodesy.Projection.stereographicFactor_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.stereographicFactor_bijOn

/-- info: 'Geodesy.Projection.stereographic_isConformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.stereographic_isConformal

/-- info: 'Geodesy.Projection.upsScale_bounds_84' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.upsScale_bounds_84

/-- info: 'Geodesy.Tiles.adjB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.adjB_iff

/-- info: 'Geodesy.Spherical.geoDist_ge_iff_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.geoDist_ge_iff_inner_le

/-- info: 'Geodesy.Spherical.geoDist_ge_iff_chordDist_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.geoDist_ge_iff_chordDist_ge

/-- info: 'Geodesy.Spherical.isSeparated_iff_pairwise_disjoint_openCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isSeparated_iff_pairwise_disjoint_openCap

/-- info: 'Geodesy.Spherical.rankin_simplex_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.rankin_simplex_bound

/-- info: 'Geodesy.Spherical.rankin_orthoplex_bound_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.rankin_orthoplex_bound_finrank

/-- info: 'Geodesy.Spherical.tammes_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tammes_2_optimal

/-- info: 'Geodesy.Spherical.tammes_3_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tammes_3_optimal

/-- info: 'Geodesy.Spherical.tammes_4_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tammes_4_optimal

/-- info: 'Geodesy.Spherical.tammes_5_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tammes_5_optimal

/-- info: 'Geodesy.Spherical.tammes_6_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tammes_6_optimal

/-- info: 'Geodesy.Spherical.rankin_nonpos_bound_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.rankin_nonpos_bound_finrank

/-- info: 'Geodesy.Spherical.isSeparated_lt_pi_div_two_of_seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isSeparated_lt_pi_div_two_of_seven_le

/-- info: 'Geodesy.Spherical.geoDist_topology_equiv_chordDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.geoDist_topology_equiv_chordDist

/-- info: 'Geodesy.Spherical.exists_optimal_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_optimal_packing

/-- info: 'Geodesy.Spherical.exists_optimal_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_optimal_covering

/-- info: 'Geodesy.Spherical.exists_farthestPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_farthestPoint

/-- info: 'Geodesy.Spherical.abs_coveringRadius_sub_le_of_pointwise_geoDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.abs_coveringRadius_sub_le_of_pointwise_geoDist

/-- info: 'Geodesy.Spherical.coveringRadius_le_of_range_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_le_of_range_subset

/-- info: 'Geodesy.Spherical.coveringRadius_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_comp_equiv

/-- info: 'Geodesy.Spherical.coveringRadius_mapUnitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_mapUnitSphere

/-- info: 'Geodesy.Spherical.optimalCoveringRadius_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.optimalCoveringRadius_succ_le

/-- info: 'Geodesy.Spherical.sum_legendreP_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sum_legendreP_nonneg

/-- info: 'Geodesy.Spherical.delsarte_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.delsarte_bound

/-- info: 'Geodesy.Spherical.delsarte_offdiag_zero_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.delsarte_offdiag_zero_of_tight

/-- info: 'Geodesy.Spherical.tammes_12_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tammes_12_optimal

/-- info: 'Geodesy.Spherical.DelsarteCert.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.DelsarteCert.sound

/-- info: 'Geodesy.Spherical.gramMatrix3_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.gramMatrix3_posSemidef

/-- info: 'Geodesy.Spherical.gramDet3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.gramDet3_nonneg

/-- info: 'Geodesy.Spherical.bachocVallentin_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.bachocVallentin_bound

/-- info: 'Geodesy.Spherical.BVCert5.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.BVCert5.sound

/-- info: 'Geodesy.Spherical.sum_legendreP12_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sum_legendreP12_nonneg

/-- info: 'Geodesy.Spherical.bachocVallentin_bound_with_legendre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.bachocVallentin_bound_with_legendre

/-- info: 'Geodesy.Spherical.BVCert6.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.BVCert6.sound

/-- info: 'Geodesy.Spherical.sum_legendreP16_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sum_legendreP16_nonneg

/-- info: 'Geodesy.Spherical.bachocVallentin_cheb_bound_with_legendre16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.bachocVallentin_cheb_bound_with_legendre16

/-- info: 'Geodesy.Spherical.BVCert8.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.BVCert8.sound

/-- info: 'Geodesy.Spherical.mem_closedCap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.mem_closedCap_iff

/-- info: 'Geodesy.Spherical.isCovering_iff_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_iff_inner

/-- info: 'Geodesy.Spherical.isCovering_iff_inner_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_iff_inner_support

/-- info: 'Geodesy.Spherical.configSupport_eq_cos_distToConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.configSupport_eq_cos_distToConfig

/-- info: 'Geodesy.Spherical.cos_coveringRadius_eq_configMinimumSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cos_coveringRadius_eq_configMinimumSupport

/-- info: 'Geodesy.Spherical.hullOf_subset_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hullOf_subset_halfSpace

/-- info: 'Geodesy.Spherical.closedBall_subset_hullOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.closedBall_subset_hullOf_iff

/-- info: 'Geodesy.Spherical.isCovering_iff_closedBall_subset_hullOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_iff_closedBall_subset_hullOf

/-- info: 'Geodesy.Spherical.coveringRadius_le_iff_closedBall_subset_hullOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_le_iff_closedBall_subset_hullOf

/-- info: 'Geodesy.Spherical.cos_le_of_supportPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cos_le_of_supportPlane

/-- info: 'Geodesy.Spherical.mem_voronoiCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.mem_voronoiCell_iff

/-- info: 'Geodesy.Spherical.exists_mem_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_mem_voronoiCell

/-- info: 'Geodesy.Spherical.isCovering_iff_voronoiCell_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_iff_voronoiCell_subset

/-- info: 'Geodesy.Spherical.isCovering_comp_of_range_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_comp_of_range_eq

/-- info: 'Geodesy.Spherical.not_isCovering_of_zero_not_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.not_isCovering_of_zero_not_mem_interior

/-- info: 'Geodesy.Spherical.pi_div_two_le_of_hemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.pi_div_two_le_of_hemisphere

/-- info: 'Geodesy.Spherical.exists_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_face

/-- info: 'Geodesy.Spherical.chk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.chk_sound

/-- info: 'Geodesy.Spherical.checkCover_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.checkCover_sound

/-- info: 'Geodesy.Spherical.isCovering_of_checkCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_of_checkCover

/-- info: 'Geodesy.Spherical.coveringRadius_le_of_checkCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_le_of_checkCover

/-- info: 'Geodesy.Spherical.arccos_le_coveringRadius_of_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.arccos_le_coveringRadius_of_hole

/-- info: 'Geodesy.Spherical.octaCert_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.octaCert_valid

/-- info: 'Geodesy.Spherical.tetraCert_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tetraCert_valid

/-- info: 'Geodesy.Spherical.octahedron6_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.octahedron6_realizes

/-- info: 'Geodesy.Spherical.tetrahedron4_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tetrahedron4_realizes

/-- info: 'Geodesy.Spherical.coveringRadius_octahedron6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_octahedron6

/-- info: 'Geodesy.Spherical.coveringRadius_tetrahedron4_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_tetrahedron4_bounds

/-- info: 'Geodesy.Spherical.octaCert_rejects_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.octaCert_rejects_above

/-- info: 'Geodesy.Spherical.tetraCert_rejects_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tetraCert_rejects_above

/-- info: 'Geodesy.Spherical.octahedron6_scaled_mem_hullOf_tetrahedron4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.octahedron6_scaled_mem_hullOf_tetrahedron4

/-- info: 'Geodesy.Spherical.closedBall_subset_hullOf_octahedron6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.closedBall_subset_hullOf_octahedron6

/-- info: 'Geodesy.Spherical.closedBall_subset_hullOf_tetrahedron4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.closedBall_subset_hullOf_tetrahedron4

/-- info: 'Geodesy.Spherical.coveringRadius_tetrahedron4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_tetrahedron4

/-- info: 'Geodesy.Spherical.cos_mul_norm_le_of_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cos_mul_norm_le_of_halfSpace

/-- info: 'Geodesy.Spherical.cos_mul_sum_norm_le_of_halfSpaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cos_mul_sum_norm_le_of_halfSpaces

/-- info: 'Geodesy.Spherical.inner_E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_E3

/-- info: 'Geodesy.Spherical.cos_le_one_third_of_isCovering_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cos_le_one_third_of_isCovering_four

/-- info: 'Geodesy.Spherical.arccos_one_third_le_coveringRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.arccos_one_third_le_coveringRadius

/-- info: 'Geodesy.Spherical.covering_4_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.covering_4_optimal

/-- info: 'Geodesy.Spherical.coveringRadius_tetrahedron4_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_tetrahedron4_le

/-- info: 'Geodesy.Spherical.cone_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cone_convex

/-- info: 'Geodesy.Spherical.chkV_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.chkV_sound

/-- info: 'Geodesy.Spherical.checkCoverV_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.checkCoverV_sound

/-- info: 'Geodesy.Spherical.isCovering_of_checkCoverV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_of_checkCoverV

/-- info: 'Geodesy.Spherical.coveringRadius_le_of_checkCoverV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_le_of_checkCoverV

/-- info: 'Geodesy.Spherical.realizes_ratConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.realizes_ratConfig

/-- info: 'Geodesy.Spherical.not_realizes_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.not_realizes_of_zero

/-- info: 'Geodesy.Spherical.checkCoverV_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.checkCoverV_nonzero

/-- info: 'Geodesy.Spherical.isCovering_ratConfig_of_checkCoverV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_ratConfig_of_checkCoverV

/-- info: 'Geodesy.Spherical.octaCertV_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.octaCertV_valid

/-- info: 'Geodesy.Spherical.cos_nonpos_of_inner_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cos_nonpos_of_inner_const

/-- info: 'Geodesy.Spherical.cos_nonpos_of_isCovering_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.cos_nonpos_of_isCovering_three

/-- info: 'Geodesy.Spherical.isCovering_pi_div_two_of_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_pi_div_two_of_sum_eq_zero

/-- info: 'Geodesy.Spherical.covering_3_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.covering_3_optimal

/-- info: 'Geodesy.Spherical.covering_2_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.covering_2_optimal

/-- info: 'Geodesy.Spherical.leaps_sphericalCovering_lower_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.leaps_sphericalCovering_lower_two

/-- info: 'Geodesy.Spherical.leaps_sphericalCovering_lower_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.leaps_sphericalCovering_lower_three

/-- info: 'Geodesy.Spherical.leaps_sphericalCovering_lower_four_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.leaps_sphericalCovering_lower_four_exact

/-- info: 'Geodesy.Spherical.leaps_sphericalCovering_upper_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.leaps_sphericalCovering_upper_two

/-- info: 'Geodesy.Spherical.leaps_sphericalCovering_upper_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.leaps_sphericalCovering_upper_three

/-- info: 'Geodesy.Spherical.jucovicQuartic_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovicQuartic_strictMonoOn

/-- info: 'Geodesy.Spherical.exists_jucovicQuartic_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_jucovicQuartic_root

/-- info: 'Geodesy.Spherical.tStar_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tStar_mem

/-- info: 'Geodesy.Spherical.jucovicQuartic_tStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovicQuartic_tStar

/-- info: 'Geodesy.Spherical.eq_tStar_of_jucovicQuartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.eq_tStar_of_jucovicQuartic

/-- info: 'Geodesy.Spherical.tStar_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tStar_bracket

/-- info: 'Geodesy.Spherical.hStar_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hStar_sq

/-- info: 'Geodesy.Spherical.hStar_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hStar_pos

/-- info: 'Geodesy.Spherical.hStar_octic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hStar_octic

/-- info: 'Geodesy.Spherical.norm_jucovicVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.norm_jucovicVec

/-- info: 'Geodesy.Spherical.jucovic_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_injective

/-- info: 'Geodesy.Spherical.inner_symZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_symZ

/-- info: 'Geodesy.Spherical.inner_symS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_symS

/-- info: 'Geodesy.Spherical.inner_symR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_symR

/-- info: 'Geodesy.Spherical.inner_symRi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_symRi

/-- info: 'Geodesy.Spherical.support_of_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.support_of_sym

/-- info: 'Geodesy.Spherical.perm_symZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.perm_symZ

/-- info: 'Geodesy.Spherical.perm_symS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.perm_symS

/-- info: 'Geodesy.Spherical.perm_symR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.perm_symR

/-- info: 'Geodesy.Spherical.perm_symRi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.perm_symRi

/-- info: 'Geodesy.Spherical.face_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.face_support

/-- info: 'Geodesy.Spherical.jucovic_support_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_support_sector

/-- info: 'Geodesy.Spherical.jucovic_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_support

/-- info: 'Geodesy.Spherical.isCovering_jucovicStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCovering_jucovicStar

/-- info: 'Geodesy.Spherical.jucovicStar_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovicStar_hole

/-- info: 'Geodesy.Spherical.coveringRadius_jucovicStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_jucovicStar

/-- info: 'Geodesy.Spherical.jucovic_face_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_face_on

/-- info: 'Geodesy.Spherical.jucovic_face_supporting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_face_supporting

/-- info: 'Geodesy.Spherical.jucovic_top_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_top_valid

/-- info: 'Geodesy.Spherical.jucovic_side_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_side_valid

/-- info: 'Geodesy.Spherical.jucovic_equator_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_equator_hole

/-- info: 'Geodesy.Spherical.jucovic_side_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_side_mono

/-- info: 'Geodesy.Spherical.coveringRadius_jucovicStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_jucovicStar_le

/-- info: 'Geodesy.Spherical.closedBall_subset_hullOf_jucovicStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.closedBall_subset_hullOf_jucovicStar

/-- info: 'Geodesy.Spherical.coveringRadius_jucovicStar_le_of_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_jucovicStar_le_of_reduction

/-- info: 'Geodesy.Spherical.jucovicFaceNormal_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovicFaceNormal_norm_sq

/-- info: 'Geodesy.Spherical.jucovic_active_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_active_dist

/-- info: 'Geodesy.Spherical.jucovic_slope_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_slope_dist

/-- info: 'Geodesy.Spherical.arccos_le_coveringRadius_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.arccos_le_coveringRadius_of_harmonic

/-- info: 'Geodesy.Spherical.isTTP_jucovicStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isTTP_jucovicStar

/-- info: 'Geodesy.Spherical.coveringRadius_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_comp_perm

/-- info: 'Geodesy.Spherical.TTPOptimal_of_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.TTPOptimal_of_harmonic

/-- info: 'Geodesy.Spherical.coveringRadius_jucovicStar_le_of_TTP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringRadius_jucovicStar_le_of_TTP

/-- info: 'Geodesy.Spherical.gram_two_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.gram_two_planes

/-- info: 'Geodesy.Spherical.sum_sq_le_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sum_sq_le_of_gram

/-- info: 'Geodesy.Spherical.inv_add_inv_sq_ge_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inv_add_inv_sq_ge_of_gram

/-- info: 'Geodesy.Spherical.eq_of_inv_add_inv_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.eq_of_inv_add_inv_sq_eq

/-- info: 'Geodesy.Spherical.jucovic_side_normals_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_side_normals_inner

/-- info: 'Geodesy.Spherical.jucovic_pair_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_pair_equality

/-- info: 'Geodesy.Spherical.smallCircle_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.smallCircle_injective

/-- info: 'Geodesy.Spherical.not_TTPHarmonic_allEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.not_TTPHarmonic_allEqual

/-- info: 'Geodesy.Spherical.not_TTPHarmonic_smallCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.not_TTPHarmonic_smallCircle

/-- info: 'Geodesy.Spherical.FaceSupport.offset_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.FaceSupport.offset_le_norm

/-- info: 'Geodesy.Spherical.FaceSupport.dist_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.FaceSupport.dist_mem

/-- info: 'Geodesy.Spherical.exists_face_separating' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_face_separating

/-- info: 'Geodesy.Spherical.exists_vertex_separating' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_vertex_separating

/-- info: 'Geodesy.Spherical.IsTTPSupported.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.IsTTPSupported.injective

/-- info: 'Geodesy.Spherical.FaceSupport.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.FaceSupport.separated

/-- info: 'Geodesy.Spherical.unit_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.unit_collinear

/-- info: 'Geodesy.Spherical.faceSupport_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.faceSupport_smul

/-- info: 'Geodesy.Spherical.norm_smul_div_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.norm_smul_div_mul

/-- info: 'Geodesy.Spherical.faceSupport_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.faceSupport_map

/-- info: 'Geodesy.Spherical.norm_map_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.norm_map_of_inner

/-- info: 'Geodesy.Spherical.isTTP_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isTTP_comp_perm

/-- info: 'Geodesy.Spherical.jucovic_face_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_face_strict

/-- info: 'Geodesy.Spherical.jucovic_faceSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovic_faceSupport

/-- info: 'Geodesy.Spherical.activeSum_jucovicStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.activeSum_jucovicStar

/-- info: 'Geodesy.Spherical.TTPHarmonic_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.TTPHarmonic_of_weak

/-- info: 'Geodesy.Spherical.not_isTTP_allEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.not_isTTP_allEqual

/-- info: 'Geodesy.Spherical.not_isTTP_smallCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.not_isTTP_smallCircle

/-- info: 'Geodesy.Spherical.smallCircleXY_det' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.smallCircleXY_det

/-- info: 'Geodesy.Spherical.inner_eq_of_three_coplanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_eq_of_three_coplanar

/-- info: 'Geodesy.Spherical.gram_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.gram_parallel

/-- info: 'Geodesy.Spherical.gram_antiparallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.gram_antiparallel

/-- info: 'Geodesy.Spherical.face_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.face_pair_bound

/-- info: 'Geodesy.Spherical.TTPHarmonic_of_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.TTPHarmonic_of_relaxed

/-- info: 'Geodesy.Spherical.faceA_of_onFace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.faceA_of_onFace

/-- info: 'Geodesy.Spherical.relaxed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.relaxed_iff

/-- info: 'Geodesy.Spherical.outer_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.outer_congr

/-- info: 'Geodesy.Spherical.sub_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sub_congr

/-- info: 'Geodesy.Spherical.sideVal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sideVal_bound

/-- info: 'Geodesy.Spherical.subValues_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.subValues_congr

/-- info: 'Geodesy.Spherical.reducedObjective_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.reducedObjective_congr

/-- info: 'Geodesy.Spherical.reducedObjective_le_activeSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.reducedObjective_le_activeSum

/-- info: 'Geodesy.Spherical.relaxed_of_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.relaxed_of_reduced

/-- info: 'Geodesy.Spherical.reduced_of_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.reduced_of_relaxed

/-- info: 'Geodesy.Spherical.reduced_iff_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.reduced_iff_relaxed

/-- info: 'Geodesy.Spherical.TTPOptimal_of_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.TTPOptimal_of_reduced

/-- info: 'Geodesy.Spherical.reducedObjective_jucovicStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.reducedObjective_jucovicStar_le

/-- info: 'Geodesy.Spherical.reducedObjective_jucovicStar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.reducedObjective_jucovicStar_eq

/-- info: 'Geodesy.Spherical.jucovicSubMinimal_of_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.jucovicSubMinimal_of_reduced

/-- info: 'Geodesy.SphereEllipsoid.sphere_one_eq_setOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.sphere_one_eq_setOf

/-- info: 'Geodesy.SphereEllipsoid.unitSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.unitSphereHomeomorph

/-- info: 'Geodesy.SphereEllipsoid.sphereScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.sphereScale

/-- info: 'Geodesy.SphereEllipsoid.dist_sphereScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.dist_sphereScale

/-- info: 'Geodesy.SphereEllipsoid.axisScaleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScaleEquiv

/-- info: 'Geodesy.SphereEllipsoid.axisScale_image_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScale_image_sphere

/-- info: 'Geodesy.SphereEllipsoid.axisScale_image_metricSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScale_image_metricSphere

/-- info: 'Geodesy.SphereEllipsoid.sphereEllipsoidHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.sphereEllipsoidHomeomorph

/-- info: 'Geodesy.ReferenceEllipsoid.sphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.sphereHomeomorph

/-- info: 'Geodesy.ReferenceEllipsoid.unitSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.unitSphereHomeomorph

/-- info: 'Geodesy.SphereEllipsoid.dist_axisScale_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.dist_axisScale_bounds

/-- info: 'Geodesy.SphereEllipsoid.lipschitzWith_axisScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.lipschitzWith_axisScale

/-- info: 'Geodesy.SphereEllipsoid.dist_axisScale_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.dist_axisScale_equator

/-- info: 'Geodesy.SphereEllipsoid.dist_axisScale_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.dist_axisScale_poles

/-- info: 'Geodesy.SphereEllipsoid.isCompact_ellipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.isCompact_ellipsoid

/-- info: 'Geodesy.SphereEllipsoid.isConnected_ellipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.isConnected_ellipsoid

/-- info: 'Geodesy.SphereEllipsoid.isClosed_ellipsoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.isClosed_ellipsoid

/-- info: 'Geodesy.ReferenceEllipsoid.isCompact_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.isCompact_toSet

/-- info: 'Geodesy.ReferenceEllipsoid.isConnected_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.isConnected_toSet

/-- info: 'Geodesy.SphereEllipsoid.axisScale_spherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScale_spherePoint

/-- info: 'Geodesy.SphereEllipsoid.axisScale_spherePoint_ne_ellipsoidPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScale_spherePoint_ne_ellipsoidPoint

/-- info: 'Geodesy.SphereEllipsoid.ellipsoidPoint_eq_axisScale_spherePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.ellipsoidPoint_eq_axisScale_spherePoint

/-- info: 'Geodesy.SphereEllipsoid.exists_parametricLatitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.exists_parametricLatitude

/-- info: 'Geodesy.SphereEllipsoid.axisScale_spherePoint_eq_ellipsoidPoint_of_f_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScale_spherePoint_eq_ellipsoidPoint_of_f_eq_zero

/-- info: 'Geodesy.SphereEllipsoid.axisScale_spherePoint_zero_eq_ellipsoidPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScale_spherePoint_zero_eq_ellipsoidPoint

/-- info: 'Geodesy.SphereEllipsoid.axisScale_spherePoint_pi_div_two_eq_ellipsoidPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.axisScale_spherePoint_pi_div_two_eq_ellipsoidPoint

/-- info: 'Geodesy.SphereEllipsoid.exp_mercatorY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.exp_mercatorY

/-- info: 'Geodesy.SphereEllipsoid.stereographic_eq_mercator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.stereographic_eq_mercator

/-- info: 'Geodesy.SphereEllipsoid.stereographic_eq_mercator_fails_at_northPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.stereographic_eq_mercator_fails_at_northPole

/-- info: 'Geodesy.SphereEllipsoid.geoDist_sub_chordDist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.SphereEllipsoid.geoDist_sub_chordDist_le

/-- info: 'Geodesy.up_eq_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.up_eq_normal

/-- info: 'Geodesy.inner_east_north' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.inner_east_north

/-- info: 'Geodesy.inner_east_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.inner_east_up

/-- info: 'Geodesy.inner_north_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.inner_north_up

/-- info: 'Geodesy.norm_east' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_east

/-- info: 'Geodesy.norm_north' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_north

/-- info: 'Geodesy.norm_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_up

/-- info: 'Geodesy.east_cross_north' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.east_cross_north

/-- info: 'Geodesy.north_cross_east' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.north_cross_east

/-- info: 'Geodesy.enu_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.enu_reconstruct

/-- info: 'Geodesy.norm_enu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_enu

/-- info: 'Geodesy.enu_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.enu_sub

/-- info: 'Geodesy.dist_enu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.dist_enu

/-- info: 'Geodesy.pole_frame_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.pole_frame_not_unique

/-- info: 'Geodesy.areaElement_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.areaElement_eq

/-- info: 'Geodesy.capFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.capFraction

/-- info: 'Geodesy.uniform_latitude_biased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.uniform_latitude_biased

/-- info: 'Geodesy.arcsin_sampling_cdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.arcsin_sampling_cdf

/-- info: 'Geodesy.LocalApprox.drop_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.drop_nonneg

/-- info: 'Geodesy.LocalApprox.drop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.drop_le

/-- info: 'Geodesy.LocalApprox.le_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.le_drop

/-- info: 'Geodesy.LocalApprox.horizontal_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.horizontal_lt

/-- info: 'Geodesy.LocalApprox.sub_cube_lt_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.sub_cube_lt_horizontal

/-- info: 'Geodesy.LocalApprox.chord_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.chord_lt

/-- info: 'Geodesy.LocalApprox.arc_sub_chord_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.arc_sub_chord_lt

/-- info: 'Geodesy.LocalApprox.drop_10km' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LocalApprox.drop_10km

/-- info: 'Geodesy.ofEnu_enu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ofEnu_enu

/-- info: 'Geodesy.enu_ofEnu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.enu_ofEnu

/-- info: 'Geodesy.enu_localToECEF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.enu_localToECEF

/-- info: 'Geodesy.norm_ofEnu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_ofEnu

/-- info: 'Geodesy.ned_eq_enu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ned_eq_enu

/-- info: 'Geodesy.norm_ned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_ned

/-- info: 'Geodesy.swapNeg_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.swapNeg_det

/-- info: 'Geodesy.enu_change_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.enu_change_origin

/-- info: 'Geodesy.norm_enu_ofEnu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_enu_ofEnu

/-- info: 'Geodesy.norm_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.norm_direction

/-- info: 'Geodesy.measurable_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.measurable_direction

/-- info: 'Geodesy.direction_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.direction_isometry

/-- info: 'Geodesy.map_direction_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.map_direction_stdGaussian

/-- info: 'Geodesy.stdGaussian_singleton_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.stdGaussian_singleton_zero

/-- info: 'Geodesy.ae_norm_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ae_norm_direction

/-- info: 'Geodesy.Spherical.sum_gram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sum_gram_eq

/-- info: 'Geodesy.Spherical.dist_sq_eq_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.dist_sq_eq_gram

/-- info: 'Geodesy.Spherical.gram_comp_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.gram_comp_isometry

/-- info: 'Geodesy.Spherical.rank_gram_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.rank_gram_le

/-- info: 'Geodesy.Spherical.exists_gram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_gram_eq

/-- info: 'Geodesy.Spherical.exists_code_iff_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_code_iff_gram

/-- info: 'Geodesy.Spherical.sum_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sum_inner_le

/-- info: 'Geodesy.Spherical.simplex_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.simplex_bound

/-- info: 'Geodesy.Spherical.simplex_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.simplex_tight

/-- info: 'Geodesy.Spherical.simplex_tight_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.simplex_tight_card_le

/-- info: 'Geodesy.Spherical.IsPDKernel.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.IsPDKernel.add

/-- info: 'Geodesy.Spherical.IsPDKernel.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.IsPDKernel.smul

/-- info: 'Geodesy.Spherical.IsPDKernel.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.IsPDKernel.mul

/-- info: 'Geodesy.Spherical.isPDKernel_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isPDKernel_const

/-- info: 'Geodesy.Spherical.isPDKernel_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isPDKernel_id

/-- info: 'Geodesy.Spherical.isPDKernel_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isPDKernel_pow

/-- info: 'Geodesy.Spherical.isPDKernel_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isPDKernel_poly

/-- info: 'Geodesy.Spherical.posSemidef_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.posSemidef_sum_nonneg

/-- info: 'Geodesy.Spherical.sum_mul_inner_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sum_mul_inner_sq_ge

/-- info: 'Geodesy.Spherical.isPDKernel_gegenbauer2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isPDKernel_gegenbauer2

/-- info: 'Geodesy.Spherical.posSemidef_of_ldlOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.posSemidef_of_ldlOK

/-- info: 'Geodesy.Spherical.sos_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sos_nonneg

/-- info: 'Geodesy.Spherical.sos_nonneg_of_ldlOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sos_nonneg_of_ldlOK

/-- info: 'Geodesy.Spherical.lp_weak_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.lp_weak_duality

/-- info: 'Geodesy.Spherical.lp_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.lp_infeasible

/-- info: 'Geodesy.Spherical.lpDualOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.lpDualOK_sound

/-- info: 'Geodesy.Spherical.trace_mul_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.trace_mul_nonneg

/-- info: 'Geodesy.Spherical.sdp_weak_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sdp_weak_duality

/-- info: 'Geodesy.Spherical.IsPDKernel.posSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.IsPDKernel.posSum

/-- info: 'Geodesy.Spherical.PosSumKernel.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.PosSumKernel.add

/-- info: 'Geodesy.Spherical.PosSumKernel.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.PosSumKernel.smul

/-- info: 'Geodesy.Spherical.delsarte_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.delsarte_general

/-- info: 'Geodesy.Spherical.simplex_of_delsarte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.simplex_of_delsarte

/-- info: 'Geodesy.Spherical.twice_dim_of_delsarte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.twice_dim_of_delsarte

/-- info: 'Geodesy.Spherical.posSum_legendre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.posSum_legendre

/-- info: 'Geodesy.Spherical.delsarte_bound_of_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.delsarte_bound_of_general

/-- info: 'Geodesy.Spherical.exists_gram_eq_of_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_gram_eq_of_rank_le

/-- info: 'Geodesy.Spherical.exists_code_iff_gram_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_code_iff_gram_rank

/-- info: 'Geodesy.HEALPix.seam_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.seam_x

/-- info: 'Geodesy.HEALPix.seam_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.seam_y

/-- info: 'Geodesy.HEALPix.inv_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.inv_proj

/-- info: 'Geodesy.HEALPix.injOn_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.injOn_proj

/-- info: 'Geodesy.HEALPix.proj_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.proj_inv

/-- info: 'Geodesy.HEALPix.inv_mem_cyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.inv_mem_cyl

/-- info: 'Geodesy.HEALPix.image_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.image_proj

/-- info: 'Geodesy.HEALPix.projX_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.projX_add_two_pi

/-- info: 'Geodesy.HEALPix.projY_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.projY_neg

/-- info: 'Geodesy.HEALPix.projX_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.projX_neg

/-- info: 'Geodesy.HEALPix.det_npDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.det_npDeriv

/-- info: 'Geodesy.HEALPix.det_spDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.det_spDeriv

/-- info: 'Geodesy.HEALPix.volume_image_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_image_proj

/-- info: 'Geodesy.HEALPix.volume_cyl_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_cyl_preimage

/-- info: 'Geodesy.HEALPix.volume_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_dom

/-- info: 'Geodesy.HEALPix.volume_image_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_image_dom

/-- info: 'Geodesy.HEALPix.sphereArea_eq_volume_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.sphereArea_eq_volume_image

/-- info: 'Geodesy.HEALPix.image_arch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.image_arch

/-- info: 'Geodesy.HEALPix.sphereArea_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.sphereArea_preimage

/-- info: 'Geodesy.HEALPix.mem_stair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.mem_stair_iff

/-- info: 'Geodesy.HEALPix.valid_idx_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.valid_idx_iff

/-- info: 'Geodesy.HEALPix.volume_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_cell

/-- info: 'Geodesy.HEALPix.volume_pixel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_pixel

/-- info: 'Geodesy.HEALPix.volume_band_inter_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_band_inter_iUnion

/-- info: 'Geodesy.HEALPix.canon_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.canon_inj

/-- info: 'Geodesy.HEALPix.exists_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.exists_canon

/-- info: 'Geodesy.HEALPix.volume_spix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_spix

/-- info: 'Geodesy.HEALPix.pairwise_disjoint_spix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.pairwise_disjoint_spix

/-- info: 'Geodesy.HEALPix.iUnion_spix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.iUnion_spix

/-- info: 'Geodesy.HEALPix.sum_volume_spix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.sum_volume_spix

/-- info: 'Geodesy.HEALPix.card_mul_pixel_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.card_mul_pixel_area

/-- info: 'Geodesy.HEALPix.card_pixelId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.card_pixelId

/-- info: 'Geodesy.HEALPix.spix_subset_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.spix_subset_parent

/-- info: 'Geodesy.HEALPix.nestEquiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.nestEquiv_val

/-- info: 'Geodesy.HEALPix.nest_succ_div_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.nest_succ_div_four

/-- info: 'Geodesy.HEALPix.spix_subset_nest_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.spix_subset_nest_parent

/-- info: 'Geodesy.HEALPix.inv_cellCenter_mem_pixel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.inv_cellCenter_mem_pixel

/-- info: 'Geodesy.HEALPix.inv_cellCenter_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.inv_cellCenter_z

/-- info: 'Geodesy.HEALPix.ring_z_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.ring_z_injective

/-- info: 'Geodesy.HEALPix.exists_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.exists_valid_iff

/-- info: 'Geodesy.HEALPix.card_rings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.card_rings

/-- info: 'Geodesy.Tiles.morton_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_lt

/-- info: 'Geodesy.Tiles.morton_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_mono

/-- info: 'Geodesy.Tiles.morton_mem_box_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_mem_box_range

/-- info: 'Geodesy.Tiles.morton_box_range_not_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_box_range_not_exact

/-- info: 'Geodesy.Tiles.morton_lt_two_pow_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton_lt_two_pow_64

/-- info: 'Geodesy.Tiles.morton3_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_lt

/-- info: 'Geodesy.Tiles.morton3_div_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_div_eight

/-- info: 'Geodesy.Tiles.morton3_mod_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_mod_eight

/-- info: 'Geodesy.Tiles.morton3Decode_morton3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3Decode_morton3

/-- info: 'Geodesy.Tiles.morton3_morton3Decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_morton3Decode

/-- info: 'Geodesy.Tiles.card_cell3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.card_cell3

/-- info: 'Geodesy.Tiles.morton3_div_eight_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_div_eight_pow

/-- info: 'Geodesy.Tiles.morton3_descends_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_descends_iff

/-- info: 'Geodesy.Tiles.morton3_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_mono

/-- info: 'Geodesy.Tiles.morton3_mem_box_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_mem_box_range

/-- info: 'Geodesy.Tiles.morton3_box_range_not_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_box_range_not_exact

/-- info: 'Geodesy.Tiles.morton3_eq_interleave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_eq_interleave

/-- info: 'Geodesy.Tiles.morton3_lt_two_pow_63' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.morton3_lt_two_pow_63

/-- info: 'Geodesy.S2.axis_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.axis_spec

/-- info: 'Geodesy.S2.coord_axis_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.coord_axis_ne_zero

/-- info: 'Geodesy.S2.face_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.face_lt

/-- info: 'Geodesy.S2.fromUV_toUV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.fromUV_toUV

/-- info: 'Geodesy.S2.abs_toUV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.abs_toUV_le

/-- info: 'Geodesy.S2.toUV_fromUV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.toUV_fromUV

/-- info: 'Geodesy.S2.eq_of_toUV_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.eq_of_toUV_eq

/-- info: 'Geodesy.S2.stToUV_uvToST' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.stToUV_uvToST

/-- info: 'Geodesy.S2.uvToST_stToUV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.uvToST_stToUV

/-- info: 'Geodesy.S2.stToUV_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.stToUV_strictMono

/-- info: 'Geodesy.S2.uvToST_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.uvToST_strictMono

/-- info: 'Geodesy.S2.uvToST_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.uvToST_mem_Icc

/-- info: 'Geodesy.S2.ijOfST_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.ijOfST_lt

/-- info: 'Geodesy.S2.ijOfST_succ_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.ijOfST_succ_div_two

/-- info: 'Geodesy.S2.two_pow_61' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.two_pow_61

/-- info: 'Geodesy.S2.cellId_lt_two_pow_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.cellId_lt_two_pow_64

/-- info: 'Geodesy.S2.cellId_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.cellId_inj

/-- info: 'Geodesy.S2.parentId_cellId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.parentId_cellId

/-- info: 'Geodesy.S2.block_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.block_iff

/-- info: 'Geodesy.S2.mem_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.mem_range_iff

/-- info: 'Geodesy.S2.cellIdOf_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.cellIdOf_injective

/-- info: 'Geodesy.S2.card_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.card_cells

/-- info: 'Geodesy.S2.parentId_cellIdOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.parentId_cellIdOf

/-- info: 'Geodesy.S2.cellIdOf_succ_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.cellIdOf_succ_adjacent

/-- info: 'Geodesy.S2.parent_tileOfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.parent_tileOfPoint

/-- info: 'Geodesy.S2.parentId_cellOfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.parentId_cellOfPoint

/-- info: 'Geodesy.S2.cellOfPoint_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.S2.cellOfPoint_mem_range

/-- info: 'Geodesy.H3.Eis.norm_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.Eis.norm_mul

/-- info: 'Geodesy.H3.norm_unit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.norm_unit

/-- info: 'Geodesy.H3.Aperture7.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.Aperture7.decompose

/-- info: 'Geodesy.H3.Aperture7.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.Aperture7.unique

/-- info: 'Geodesy.H3.Aperture7.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.Aperture7.children

/-- info: 'Geodesy.H3.norm_g_cw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.norm_g_cw

/-- info: 'Geodesy.H3.norm_g_ccw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.norm_g_ccw

/-- info: 'Geodesy.H3.cw_mul_ccw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.cw_mul_ccw

/-- info: 'Geodesy.H3.res_cw_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.res_cw_unit

/-- info: 'Geodesy.H3.address_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.address_apply

/-- info: 'Geodesy.H3.twelve_pentagons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.twelve_pentagons

/-- info: 'Geodesy.H3.pentCount_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.pentCount_succ

/-- info: 'Geodesy.H3.six_mul_pentCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.six_mul_pentCount

/-- info: 'Geodesy.H3.cellCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.cellCount_eq

/-- info: 'Geodesy.H3.cellCount_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.cellCount_zero

/-- info: 'Geodesy.H3.cellCount_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.cellCount_fifteen

/-- info: 'Geodesy.H3.cellCount_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.cellCount_succ

/-- info: 'Geodesy.H3.digitCode_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.digitCode_lt

/-- info: 'Geodesy.H3.digitCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.digitCode_injective

/-- info: 'Geodesy.H3.h3Index_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.h3Index_lt

/-- info: 'Geodesy.H3.h3Index_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.h3Index_inj

/-- info: 'Geodesy.H3.h3Index_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.H3.h3Index_example

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_univ

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_mapUnitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_mapUnitSphere

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_univ_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_univ_ennreal

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_isFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_isFinite

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_apply_le_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_apply_le_univ

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_apply_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_apply_lt_top

/-- info: 'Geodesy.Spherical.isClosed_closedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isClosed_closedCap

/-- info: 'Geodesy.Spherical.isCompact_closedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isCompact_closedCap

/-- info: 'Geodesy.Spherical.measurableSet_closedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_closedCap

/-- info: 'Geodesy.Spherical.isOpen_openCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isOpen_openCap

/-- info: 'Geodesy.Spherical.measurableSet_openCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_openCap

/-- info: 'Geodesy.Spherical.measurableSet_geoDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_geoDist_eq

/-- info: 'Geodesy.Spherical.mem_openCap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.mem_openCap_iff

/-- info: 'Geodesy.Spherical.closedCap_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.closedCap_eq_inner

/-- info: 'Geodesy.Spherical.openCap_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.openCap_eq_inner

/-- info: 'Geodesy.Spherical.geoDist_eq_set_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.geoDist_eq_set_inner

/-- info: 'Geodesy.Spherical.inner_antipode_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_antipode_center

/-- info: 'Geodesy.Spherical.radialCone_subset_openBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.radialCone_subset_openBall

/-- info: 'Geodesy.Spherical.zero_not_mem_radialCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.zero_not_mem_radialCone

/-- info: 'Geodesy.Spherical.volume_toSphere_apply_radialCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.volume_toSphere_apply_radialCone

/-- info: 'Geodesy.Spherical.measurableSet_radialCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_radialCone

/-- info: 'Geodesy.Spherical.measurableSet_unitSphereRadialCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_unitSphereRadialCone

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_apply_eq_three_mul_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_apply_eq_three_mul_volume

/-- info: 'Geodesy.Spherical.isometryBetweenUnitSphere_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isometryBetweenUnitSphere_apply

/-- info: 'Geodesy.Spherical.preimage_closedCap_mapUnitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.preimage_closedCap_mapUnitSphere

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_mapUnitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_mapUnitSphere

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_center_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_center_independent

/-- info: 'Geodesy.Spherical.unitSphereRadialCone_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.unitSphereRadialCone_mem_iff

/-- info: 'Geodesy.Spherical.norm_smul_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.norm_smul_unitSphere

/-- info: 'Geodesy.Spherical.smul_unitSphere_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.smul_unitSphere_ne_zero

/-- info: 'Geodesy.Spherical.unitSphere_eq_norm_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.unitSphere_eq_norm_inv_smul

/-- info: 'Geodesy.Spherical.norm_normalizeUnitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.norm_normalizeUnitSphere

/-- info: 'Geodesy.Spherical.inner_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_normalized

/-- info: 'Geodesy.Spherical.normalized_inner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.normalized_inner_iff

/-- info: 'Geodesy.Spherical.unitSphereRadialCone_closedCap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.unitSphereRadialCone_closedCap_eq

/-- info: 'Geodesy.Spherical.coveringNorthPole_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.coveringNorthPole_coords

/-- info: 'Geodesy.Spherical.inner_coveringNorthPole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.inner_coveringNorthPole

/-- info: 'Geodesy.Spherical.unitSphereRadialCone_northPole_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.unitSphereRadialCone_northPole_eq

/-- info: 'Geodesy.Spherical.unitSphereRadialCone_subset_openBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.unitSphereRadialCone_subset_openBall

/-- info: 'Geodesy.Spherical.zero_not_mem_unitSphereRadialCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.zero_not_mem_unitSphereRadialCone

/-- info: 'Geodesy.Spherical.not_mem_unitSphereRadialCone_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.not_mem_unitSphereRadialCone_of_norm_eq_one

/-- info: 'Geodesy.Spherical.continuous_splitE3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.continuous_splitE3

/-- info: 'Geodesy.Spherical.continuous_splitE3_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.continuous_splitE3_symm

/-- info: 'Geodesy.Spherical.splitE3_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.splitE3_norm_sq

/-- info: 'Geodesy.Spherical.measurePreserving_splitE3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurePreserving_splitE3

/-- info: 'Geodesy.Spherical.measurableSet_unitCoordinateCubeE3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_unitCoordinateCubeE3

/-- info: 'Geodesy.Spherical.volume_unitCoordinateCubeE3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.volume_unitCoordinateCubeE3

/-- info: 'Geodesy.Spherical.measurableSet_horizontalSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_horizontalSection

/-- info: 'Geodesy.Spherical.volume_eq_lintegral_horizontalSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.volume_eq_lintegral_horizontalSection

/-- info: 'Geodesy.Spherical.horizontalSection_unitBall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.horizontalSection_unitBall_eq

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_acute_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_acute_ennreal

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_acute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_acute

/-- info: 'Geodesy.Spherical.areaLowerBound_of_isCovering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.areaLowerBound_of_isCovering

/-- info: 'Geodesy.Spherical.areaLowerBound_le_coveringRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.areaLowerBound_le_coveringRadius

/-- info: 'Geodesy.Spherical.areaLowerBound_le_optimalCoveringRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.areaLowerBound_le_optimalCoveringRadius

/-- info: 'Geodesy.Spherical.areaLowerBoundAngle_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.areaLowerBoundAngle_one

/-- info: 'Geodesy.Spherical.areaLowerBoundAngle_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.areaLowerBoundAngle_two

/-- info: 'Geodesy.Spherical.areaLowerBoundAngle_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.areaLowerBoundAngle_four

/-- info: 'Geodesy.Spherical.horizontalSection_capRadialRegion_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.horizontalSection_capRadialRegion_cases

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_zero

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_singleton_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_singleton_zero

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_openCap_acute_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_openCap_acute_ennreal

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_half_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_half_ennreal

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_ennreal

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_openCap_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_openCap_ennreal

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_openCap_eq_closedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_openCap_eq_closedCap

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_geoDist_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_geoDist_eq_zero

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_greatCircle_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_greatCircle_zero

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_openCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_openCap

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_pi_div_three

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_pi_div_two

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_two_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_two_pi_div_three

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_closedCap_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_closedCap_pi

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_finite_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_finite_zero

/-- info: 'Geodesy.Spherical.closedHemisphere_eq_closedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.closedHemisphere_eq_closedCap

/-- info: 'Geodesy.Spherical.measurableSet_sphericalLune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.measurableSet_sphericalLune

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_boundary_zero

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_eq_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_eq_open

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_self

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_antipode

/-- info: 'Geodesy.Spherical.hemisphereDisagreement_eq_openSphericalLune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hemisphereDisagreement_eq_openSphericalLune

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_hemisphereDisagreement_mapUnitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_hemisphereDisagreement_mapUnitSphere

/-- info: 'Geodesy.Spherical.exists_mapUnitSphere_eq_of_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_mapUnitSphere_eq_of_inner_eq

/-- info: 'Geodesy.Spherical.hemisphereDisagreementArea_eq_of_geoDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hemisphereDisagreementArea_eq_of_geoDist_eq

/-- info: 'Geodesy.Spherical.luneArc_positive_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.luneArc_positive_combination

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_luneArcBoundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_luneArcBoundary_zero

/-- info: 'Geodesy.Spherical.mem_hemisphereDisagreement_luneArc_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.mem_hemisphereDisagreement_luneArc_partition

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_hemisphereDisagreement_luneArc_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_hemisphereDisagreement_luneArc_add

/-- info: 'Geodesy.Spherical.luneArcArea_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.luneArcArea_add

/-- info: 'Geodesy.Spherical.luneArcArea_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.luneArcArea_eq_two_mul

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_hemisphereDisagreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_hemisphereDisagreement

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_ennreal

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_zero_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_zero_width

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_pi_div_three

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_pi_div_two

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_two_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_two_pi_div_three

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_width_pi

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_comm

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_mapUnitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_mapUnitSphere

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_complementary_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_sphericalLune_complementary_sum

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_hemisphereTripleIntersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_hemisphereTripleIntersection

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_hemisphereTripleIntersection_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_hemisphereTripleIntersection_ennreal

/-- info: 'Geodesy.Spherical.geoDist_sum_le_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.geoDist_sum_le_two_pi

/-- info: 'Geodesy.Spherical.sphericalInteriorAngle_eq_pi_sub_normalGeoDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sphericalInteriorAngle_eq_pi_sub_normalGeoDist

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_vertexSphericalTriangle_girard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_vertexSphericalTriangle_girard

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_vertexSphericalTriangle_girard_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_vertexSphericalTriangle_girard_ennreal

/-- info: 'Geodesy.Spherical.vertexSphericalTriangle_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.vertexSphericalTriangle_vertices

/-- info: 'Geodesy.Spherical.exists_mem_open_vertexSphericalTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.exists_mem_open_vertexSphericalTriangle

/-- info: 'Geodesy.Spherical.octant_isPositiveSphericalTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.octant_isPositiveSphericalTriangle

/-- info: 'Geodesy.Spherical.vertexInteriorAngleA_octant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.vertexInteriorAngleA_octant

/-- info: 'Geodesy.Spherical.vertexInteriorAngleB_octant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.vertexInteriorAngleB_octant

/-- info: 'Geodesy.Spherical.vertexInteriorAngleC_octant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.vertexInteriorAngleC_octant

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_octant_girard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_octant_girard

/-- info: 'Geodesy.Spherical.hasDerivAt_isoscelesAreaFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hasDerivAt_isoscelesAreaFunction

/-- info: 'Geodesy.Spherical.hasDerivAt_deriv_isoscelesAreaFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.hasDerivAt_deriv_isoscelesAreaFunction

/-- info: 'Geodesy.Spherical.concaveOn_isoscelesAreaFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.concaveOn_isoscelesAreaFunction

/-- info: 'Geodesy.Spherical.isoscelesAreaFunction_three_angle_jensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesAreaFunction_three_angle_jensen

/-- info: 'Geodesy.Spherical.sphericalCovering_four_lower_70_le_exact_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sphericalCovering_four_lower_70_le_exact_angle

/-- info: 'Geodesy.Spherical.isoscelesAreaFunction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesAreaFunction_zero

/-- info: 'Geodesy.Spherical.isoscelesAreaFunction_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesAreaFunction_pi

/-- info: 'Geodesy.Spherical.isoscelesAreaFunction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesAreaFunction_nonneg

/-- info: 'Geodesy.Spherical.isoscelesNorth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesNorth

/-- info: 'Geodesy.Spherical.isoscelesBaseLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesBaseLeft

/-- info: 'Geodesy.Spherical.isoscelesBaseRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesBaseRight

/-- info: 'Geodesy.Spherical.isoscelesStandard_isPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesStandard_isPositive

/-- info: 'Geodesy.Spherical.isoscelesStandard_apexAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesStandard_apexAngle

/-- info: 'Geodesy.Spherical.sphericalTangent_isosceles_left_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sphericalTangent_isosceles_left_to_apex

/-- info: 'Geodesy.Spherical.sphericalTangent_isosceles_left_to_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sphericalTangent_isosceles_left_to_right

/-- info: 'Geodesy.Spherical.isoscelesStandard_leftBaseAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesStandard_leftBaseAngle

/-- info: 'Geodesy.Spherical.isoscelesStandard_rightBaseAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isoscelesStandard_rightBaseAngle

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard_baseAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard_baseAngle

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard_halfAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard_halfAngle

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard

/-- info: 'Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.surfaceAreaMeasure_isoscelesStandard_ennreal

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_authalicQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_authalicQ

/-- info: 'Geodesy.ReferenceEllipsoid.authalicSin_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.authalicSin_bijOn

/-- info: 'Geodesy.ReferenceEllipsoid.authalicLat_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.authalicLat_bijOn

/-- info: 'Geodesy.ReferenceEllipsoid.authalicLat_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.authalicLat_strictMonoOn

/-- info: 'Geodesy.ReferenceEllipsoid.integral_areaElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.integral_areaElement

/-- info: 'Geodesy.ReferenceEllipsoid.two_pi_mul_integral_areaElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.two_pi_mul_integral_areaElement

/-- info: 'Geodesy.ReferenceEllipsoid.authalic_newton_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.authalic_newton_step

/-- info: 'Geodesy.ReferenceEllipsoid.ellipsoidArea_eq_volume_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.ellipsoidArea_eq_volume_image

/-- info: 'Geodesy.ReferenceEllipsoid.ellipsoidArea_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.ellipsoidArea_preimage

/-- info: 'Geodesy.ReferenceEllipsoid.ellipsoidArea_pixel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.ellipsoidArea_pixel

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_isometricLat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_isometricLat

/-- info: 'Geodesy.ReferenceEllipsoid.isometricLat_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.isometricLat_bijOn

/-- info: 'Geodesy.ReferenceEllipsoid.conformalTan_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.conformalTan_eq

/-- info: 'Geodesy.ReferenceEllipsoid.hasDerivAt_conformalTan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.hasDerivAt_conformalTan

/-- info: 'Geodesy.ReferenceEllipsoid.conformal_newton_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.conformal_newton_step

/-- info: 'Geodesy.mercatorY_eq_half_log_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.mercatorY_eq_half_log_sin

/-- info: 'Geodesy.Tiles.padded_subset_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.padded_subset_of_le

/-- info: 'Geodesy.Tiles.disjoint_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.disjoint_of_le

/-- info: 'Geodesy.Tiles.box_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.box_subset

/-- info: 'Geodesy.Tiles.globalId_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.globalId_injective

/-- info: 'Geodesy.Tiles.exists_globalId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.exists_globalId

/-- info: 'Geodesy.Tiles.globalId_div_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.globalId_div_four

/-- info: 'Geodesy.Tiles.pmtilesId_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pmtilesId_injective

/-- info: 'Geodesy.Tiles.twelveFaceId_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.twelveFaceId_injective

/-- info: 'Geodesy.Tiles.twelveFaceId_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.twelveFaceId_lt

/-- info: 'Geodesy.Tiles.weighted_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.weighted_mem_Icc

/-- info: 'Geodesy.Tiles.bilinear_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.bilinear_affine

/-- info: 'Geodesy.Tiles.bilinear_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.bilinear_mem_Icc

/-- info: 'Geodesy.Tiles.opaque_mean_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.opaque_mean_eq

/-- info: 'Geodesy.Tiles.rounded_mean_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.rounded_mean_err

/-- info: 'Geodesy.Elevation.abs_sub_decode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.abs_sub_decode_le

/-- info: 'Geodesy.Elevation.abs_height_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.abs_height_sub_le

/-- info: 'Geodesy.Elevation.abs_chain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.abs_chain_le

/-- info: 'Geodesy.Elevation.openLoop_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.openLoop_error

/-- info: 'Geodesy.Elevation.unzigzag_zigzag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.unzigzag_zigzag

/-- info: 'Geodesy.Elevation.zigzag_unzigzag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.zigzag_unzigzag

/-- info: 'Geodesy.Elevation.readVarint_writeVarint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.readVarint_writeVarint

/-- info: 'Geodesy.Elevation.joinBytes_splitBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.joinBytes_splitBytes

/-- info: 'Geodesy.Elevation.abs_sub_terrarium_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.abs_sub_terrarium_le

/-- info: 'Geodesy.Elevation.abs_sub_mapbox_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.abs_sub_mapbox_le

/-- info: 'Geodesy.Elevation.RangeCoder.xor_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.xor_lt_iff

/-- info: 'Geodesy.Elevation.RangeCoder.exists_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.exists_shift

/-- info: 'Geodesy.Elevation.RangeCoder.shift_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.shift_unique

/-- info: 'Geodesy.Elevation.RangeCoder.enc_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.enc_mem

/-- info: 'Geodesy.Elevation.RangeCoder.dec_of_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.dec_of_enc

/-- info: 'Geodesy.Elevation.RangeCoder.dec_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.dec_unique

/-- info: 'Geodesy.Elevation.RangeCoder.exists_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.exists_enc

/-- info: 'Geodesy.Elevation.RangeCoder.enc_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.RangeCoder.enc_injective

/-- info: 'Geodesy.HEALPix.faceCol_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.faceCol_table

/-- info: 'Geodesy.HEALPix.faceZ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.faceZ_eq

/-- info: 'Geodesy.HEALPix.faceLon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.faceLon_eq

/-- info: 'Geodesy.HEALPix.faceZ_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.faceZ_strict

/-- info: 'Geodesy.HEALPix.faceLon_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.faceLon_strict

/-- info: 'Geodesy.HEALPix.mem_spix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.mem_spix_iff

/-- info: 'Geodesy.HEALPix.exists_unique_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.exists_unique_face

/-- info: 'Geodesy.HEALPix.floorRow_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.floorRow_eq_iff

/-- info: 'Geodesy.HEALPix.floorRow_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.floorRow_parent

/-- info: 'Geodesy.HEALPix.origin_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.origin_at

/-- info: 'Geodesy.HEALPix.halfOpen_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.halfOpen_misses

/-- info: 'Geodesy.HEALPix.halfOpen_misses_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.halfOpen_misses_pole

/-- info: 'Geodesy.HEALPix.halfOpen_overlaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.halfOpen_overlaps

/-- info: 'Geodesy.HEALPix.halfOpen_overlaps_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.halfOpen_overlaps_pole

/-- info: 'Geodesy.HEALPix.glue_north' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.glue_north

/-- info: 'Geodesy.HEALPix.glue_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.glue_south

/-- info: 'Geodesy.HEALPix.glue_north_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.glue_north_equator

/-- info: 'Geodesy.HEALPix.glue_north_equator'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.glue_north_equator'

/-- info: 'Geodesy.HEALPix.glue_equator_south' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.glue_equator_south

/-- info: 'Geodesy.HEALPix.glue_equator_south'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.glue_equator_south'

/-- info: 'Geodesy.HEALPix.volume_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.volume_edges

/-- info: 'Geodesy.ReferenceEllipsoid.authalicSin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.authalicSin_le

/-- info: 'Geodesy.ReferenceEllipsoid.sub_authalicSin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.sub_authalicSin_le

/-- info: 'Geodesy.ReferenceEllipsoid.authalicLat_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.authalicLat_shift

/-- info: 'Geodesy.ReferenceEllipsoid.authalicLat_shift_earth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ReferenceEllipsoid.authalicLat_shift_earth

/-- info: 'Geodesy.e2_wgs84_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.e2_wgs84_le

/-- info: 'Geodesy.e2_grs80_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.e2_grs80_le

/-- info: 'Geodesy.Tiles.uniq_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.uniq_order

/-- info: 'Geodesy.Tiles.uniq_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.uniq_injective

/-- info: 'Geodesy.Tiles.nested_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.nested_lt_iff

/-- info: 'Geodesy.Tiles.uniq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.uniq_lt

/-- info: 'Geodesy.Tiles.part_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.part_unique

/-- info: 'Geodesy.Tiles.part_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.part_lt

/-- info: 'Geodesy.Tiles.part_children' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.part_children

/-- info: 'Geodesy.Tiles.part_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.part_none

/-- info: 'Geodesy.Tiles.pixel_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pixel_column

/-- info: 'Geodesy.Tiles.pixel_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pixel_centre

/-- info: 'Geodesy.Elevation.Predict.morton_ancestor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.morton_ancestor

/-- info: 'Geodesy.Elevation.Predict.morton_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.morton_sub

/-- info: 'Geodesy.Elevation.Predict.nested_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.nested_ancestor

/-- info: 'Geodesy.Elevation.Predict.offset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.offset_eq

/-- info: 'Geodesy.Elevation.Predict.sample_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.sample_place

/-- info: 'Geodesy.Elevation.Predict.place_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.place_mem

/-- info: 'Geodesy.Elevation.Predict.corner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.corner_le

/-- info: 'Geodesy.Elevation.Predict.frac_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.frac_dyadic

/-- info: 'Geodesy.Elevation.Predict.sum_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.sum_weights

/-- info: 'Geodesy.Elevation.Predict.weight_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.weight_gap

/-- info: 'Geodesy.Elevation.Predict.omitted_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.omitted_le

/-- info: 'Geodesy.Elevation.Predict.omitted_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.omitted_sharp

/-- info: 'Geodesy.Elevation.Predict.held_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.held_ancestor

/-- info: 'Geodesy.Elevation.Predict.mask_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Predict.mask_bytes

/-- info: 'Geodesy.Elevation.Exact.bilinear_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.bilinear_exact

/-- info: 'Geodesy.Elevation.Exact.predict_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.predict_exact

/-- info: 'Geodesy.Elevation.Exact.store_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.store_exact

/-- info: 'Geodesy.Elevation.Exact.floor_robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.floor_robust

/-- info: 'Geodesy.Elevation.Exact.mean_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.mean_exact

/-- info: 'Geodesy.Elevation.Exact.rep_inv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.rep_inv_iff

/-- info: 'Geodesy.Elevation.Exact.tenth_not_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.tenth_not_rep

/-- info: 'Geodesy.Elevation.Exact.stored14_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.stored14_nearest

/-- info: 'Geodesy.Elevation.Exact.tenth_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Exact.tenth_differs

/-- info: 'Geodesy.Elevation.Neighbours.predict_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Neighbours.predict_add

/-- info: 'Geodesy.Elevation.Neighbours.predict_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Neighbours.predict_const

/-- info: 'Geodesy.Elevation.Neighbours.raw_sixteenths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Neighbours.raw_sixteenths

/-- info: 'Geodesy.Elevation.Neighbours.context_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Neighbours.context_lt

/-- info: 'Geodesy.Elevation.Neighbours.context_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Neighbours.context_eq_zero_iff

/-- info: 'Geodesy.Elevation.Neighbours.context_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Neighbours.context_mono

/-- info: 'Geodesy.Elevation.Neighbours.context_reaches' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Neighbours.context_reaches

/-- info: 'Geodesy.Elevation.Adaptive.bump_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.bump_pos

/-- info: 'Geodesy.Elevation.Adaptive.sum_bump_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.sum_bump_le

/-- info: 'Geodesy.Elevation.Adaptive.run_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.run_tokens

/-- info: 'Geodesy.Elevation.Adaptive.exists_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.exists_written

/-- info: 'Geodesy.Elevation.Adaptive.read_of_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.read_of_write

/-- info: 'Geodesy.Elevation.Adaptive.write_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.write_injective

/-- info: 'Geodesy.Elevation.Adaptive.numbers_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.numbers_spec

/-- info: 'Geodesy.Elevation.Adaptive.abs_sub_rebuild_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.abs_sub_rebuild_le

/-- info: 'Geodesy.Elevation.Adaptive.length_rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Elevation.Adaptive.length_rebuild

/-- info: 'Geodesy.Tiles.Scheme.ofRule_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.ofRule_sound

/-- info: 'Geodesy.Tiles.Scheme.Sound.exists_rule' depends on axioms: [Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.Sound.exists_rule

/-- info: 'Geodesy.Tiles.Scheme.Nested.mem_ancestor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.Nested.mem_ancestor

/-- info: 'Geodesy.Tiles.Scheme.Sound.eq_ancestor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.Sound.eq_ancestor

/-- info: 'Geodesy.Tiles.Scheme.Sound.relabel' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.Sound.relabel

/-- info: 'Geodesy.Tiles.Scheme.Sound.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.Sound.extend

/-- info: 'Geodesy.Tiles.Scheme.ofRule_eq_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.ofRule_eq_iff

/-- info: 'Geodesy.Tiles.Scheme.exists_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Scheme.exists_border

/-- info: 'Geodesy.Tiles.floorIx_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floorIx_mem_iff

/-- info: 'Geodesy.Tiles.ceilIx_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ceilIx_mem_iff

/-- info: 'Geodesy.Tiles.cutIx_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.cutIx_mem

/-- info: 'Geodesy.Tiles.wrapIx_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.wrapIx_mem

/-- info: 'Geodesy.Tiles.floorIx_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floorIx_one

/-- info: 'Geodesy.Tiles.ceilIx_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ceilIx_zero

/-- info: 'Geodesy.Tiles.cutIx_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.cutIx_eq

/-- info: 'Geodesy.Tiles.wrapIx_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.wrapIx_eq

/-- info: 'Geodesy.Tiles.floor_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floor_half

/-- info: 'Geodesy.Tiles.floorIx_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floorIx_half

/-- info: 'Geodesy.Tiles.ceilIx_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.ceilIx_half

/-- info: 'Geodesy.Tiles.cutIx_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.cutIx_half

/-- info: 'Geodesy.Tiles.wrapIx_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.wrapIx_half

/-- info: 'Geodesy.Tiles.wrapIx_add_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.wrapIx_add_int

/-- info: 'Geodesy.Tiles.cutIx_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.cutIx_seam

/-- info: 'Geodesy.Tiles.floorIx_eq_ceilIx_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floorIx_eq_ceilIx_iff

/-- info: 'Geodesy.Tiles.flip_floorIx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.flip_floorIx

/-- info: 'Geodesy.Tiles.flip_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.flip_eq_iff

/-- info: 'Geodesy.Tiles.nudge_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.nudge_out

/-- info: 'Geodesy.Tiles.nudge_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.nudge_differs

/-- info: 'Geodesy.Tiles.floorIx_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floorIx_stable

/-- info: 'Geodesy.Tiles.across_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.across_turn

/-- info: 'Geodesy.Tiles.mkTile_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.mkTile_congr

/-- info: 'Geodesy.Tiles.parent_mkTile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.parent_mkTile

/-- info: 'Geodesy.Tiles.cut_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.cut_between

/-- info: 'Geodesy.Tiles.edgeScheme_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.edgeScheme_covers

/-- info: 'Geodesy.Tiles.origin_across' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.origin_across

/-- info: 'Geodesy.Tiles.origin_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.origin_down

/-- info: 'Geodesy.Tiles.edgeScheme_not_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.edgeScheme_not_single

/-- info: 'Geodesy.Tiles.east_across' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.east_across

/-- info: 'Geodesy.Tiles.west_across' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.west_across

/-- info: 'Geodesy.Tiles.down_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.down_equator

/-- info: 'Geodesy.Tiles.floorScheme_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floorScheme_misses

/-- info: 'Geodesy.Tiles.floorScheme_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floorScheme_not_covers

/-- info: 'Geodesy.Tiles.cutScheme_not_respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.cutScheme_not_respects

/-- info: 'Geodesy.Tiles.worldScheme_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.worldScheme_sound

/-- info: 'Geodesy.Tiles.worldScheme_south_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.worldScheme_south_sound

/-- info: 'Geodesy.Tiles.worldScheme_south_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.worldScheme_south_up

/-- info: 'Geodesy.Tiles.worldTile_eq_tileOfPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.worldTile_eq_tileOfPoint

/-- info: 'Geodesy.Tiles.flipRow_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.flipRow_example

/-- info: 'Geodesy.Tiles.flipRow_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.flipRow_lt

/-- info: 'Geodesy.Tiles.flipRow_flipRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.flipRow_flipRow

/-- info: 'Geodesy.Tiles.flipRow_div_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.flipRow_div_two

/-- info: 'Geodesy.Tiles.parent_flipEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.parent_flipEquiv

/-- info: 'Geodesy.Tiles.reads_unique_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.reads_unique_iff

/-- info: 'Geodesy.Tiles.reads_of_keyed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.reads_of_keyed

/-- info: 'Geodesy.Tiles.two_answers' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.two_answers

/-- info: 'Geodesy.Tiles.readIds_writeIds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.readIds_writeIds

/-- info: 'Geodesy.Tiles.readOffsets_writeOffsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.readOffsets_writeOffsets

/-- info: 'Geodesy.Tiles.zipEntries_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.zipEntries_map

/-- info: 'Geodesy.Tiles.readMany_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.readMany_write

/-- info: 'Geodesy.Tiles.writeIds_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.writeIds_length

/-- info: 'Geodesy.Tiles.writeOffsets_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.writeOffsets_length

/-- info: 'Geodesy.Tiles.decodeDir_encodeDir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.decodeDir_encodeDir

/-- info: 'Geodesy.Tiles.find_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.find_mem

/-- info: 'Geodesy.Tiles.find_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.find_iff

/-- info: 'Geodesy.Tiles.Apart.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.Apart.unique

/-- info: 'Geodesy.Tiles.overlap_lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.overlap_lost

/-- info: 'Geodesy.Tiles.search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.search_spec

/-- info: 'Geodesy.Tiles.find_two_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.find_two_levels

/-- info: 'Geodesy.Tiles.count_le_53_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.count_le_53_iff

/-- info: 'Geodesy.Tiles.count_le_64_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.count_le_64_iff

/-- info: 'Geodesy.Tiles.pmtilesId_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pmtilesId_lt

/-- info: 'Geodesy.Tiles.pmtilesId_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pmtilesId_example

/-- info: 'Geodesy.Tiles.pmtiles_numbersApart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pmtiles_numbersApart

/-- info: 'Geodesy.Tiles.twelveFace_numbersApart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.twelveFace_numbersApart

/-- info: 'Geodesy.Tiles.pmtiles_numbersFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pmtiles_numbersFit

/-- info: 'Geodesy.Tiles.twelveFace_numbersFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.twelveFace_numbersFit

/-- info: 'Geodesy.Tiles.pmtilesId_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.pmtilesId_surjective

/-- info: 'Geodesy.Tiles.round_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.round_position

/-- info: 'Geodesy.Tiles.floor_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.floor_position

/-- info: 'Geodesy.Tiles.position_int32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.position_int32

/-- info: 'Geodesy.HEALPix.firstTurn_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.firstTurn_mem

/-- info: 'Geodesy.HEALPix.firstTurn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.firstTurn_eq

/-- info: 'Geodesy.HEALPix.faceScheme_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.faceScheme_sound

/-- info: 'Geodesy.HEALPix.looseScheme_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.looseScheme_not_covers

/-- info: 'Geodesy.HEALPix.looseScheme_not_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.looseScheme_not_single

/-- info: 'Geodesy.HEALPix.corner_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.corner_up

/-- info: 'Geodesy.HEALPix.sphereScheme_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.HEALPix.sphereScheme_sound

/-- info: 'Geodesy.VectorTile.command_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.command_mod

/-- info: 'Geodesy.VectorTile.command_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.command_div

/-- info: 'Geodesy.VectorTile.readSteps_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.readSteps_steps

/-- info: 'Geodesy.VectorTile.readPoints_writePoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.readPoints_writePoints

/-- info: 'Geodesy.VectorTile.readPaths_writePaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.readPaths_writePaths

/-- info: 'Geodesy.VectorTile.zigzag_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.zigzag_lt

/-- info: 'Geodesy.VectorTile.command_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.command_lt

/-- info: 'Geodesy.VectorTile.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.step_bound

/-- info: 'Geodesy.VectorTile.points_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.points_example

/-- info: 'Geodesy.VectorTile.lines_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.lines_example

/-- info: 'Geodesy.VectorTile.polygon_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.polygon_example

/-- info: 'Geodesy.VectorTile.polygons_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.polygons_example

/-- info: 'Geodesy.VectorTile.round_neighbour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.round_neighbour

/-- info: 'Geodesy.VectorTile.same_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.same_place

/-- info: 'Geodesy.VectorTile.place_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.place_near

/-- info: 'Geodesy.VectorTile.evenRound_neighbour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.evenRound_neighbour

/-- info: 'Geodesy.VectorTile.evenRound_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.evenRound_odd

/-- info: 'Geodesy.VectorTile.ceil_eq_of_not_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.ceil_eq_of_not_int

/-- info: 'Geodesy.VectorTile.cut_neighbour_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.cut_neighbour_iff

/-- info: 'Geodesy.VectorTile.cut_neighbour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.cut_neighbour

/-- info: 'Geodesy.VectorTile.awayRound_neighbour_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.awayRound_neighbour_iff

/-- info: 'Geodesy.VectorTile.segment_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.segment_near

/-- info: 'Geodesy.VectorTile.rounded_segment_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.rounded_segment_near

/-- info: 'Geodesy.VectorTile.seam_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.seam_exact

/-- info: 'Geodesy.VectorTile.buffer_gap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.buffer_gap_le

/-- info: 'Geodesy.VectorTile.buffer_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.buffer_gap

/-- info: 'Geodesy.VectorTile.tee_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.tee_gap

/-- info: 'Geodesy.VectorTile.twice_rounded_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.twice_rounded_le

/-- info: 'Geodesy.VectorTile.twice_rounded_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.twice_rounded_differs

/-- info: 'Geodesy.VectorTile.sum_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.sum_next

/-- info: 'Geodesy.VectorTile.area2_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.area2_shift

/-- info: 'Geodesy.VectorTile.area2_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.area2_scale

/-- info: 'Geodesy.VectorTile.area2_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.area2_flip

/-- info: 'Geodesy.VectorTile.area2_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.area2_reverse

/-- info: 'Geodesy.VectorTile.abs_cross_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.abs_cross_le

/-- info: 'Geodesy.VectorTile.abs_area2_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.abs_area2_sub_le

/-- info: 'Geodesy.VectorTile.sign_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.sign_kept

/-- info: 'Geodesy.VectorTile.round_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.round_of

/-- info: 'Geodesy.VectorTile.area2_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.area2_three

/-- info: 'Geodesy.VectorTile.snap_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.snap_three

/-- info: 'Geodesy.VectorTile.rounded_to_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.rounded_to_hole

/-- info: 'Geodesy.VectorTile.rounded_to_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.rounded_to_nothing

/-- info: 'Geodesy.VectorTile.gather_holes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.gather_holes

/-- info: 'Geodesy.VectorTile.gather_groups' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.gather_groups

/-- info: 'Geodesy.VectorTile.classify_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.classify_groups

/-- info: 'Geodesy.VectorTile.hole_to_polygon' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.hole_to_polygon

/-- info: 'Geodesy.VectorTile.outer_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.outer_lost

/-- info: 'Geodesy.VectorTile.hole_to_neighbour' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.hole_to_neighbour

/-- info: 'Geodesy.VectorTile.way_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.way_map

/-- info: 'Geodesy.VectorTile.edges_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.edges_map

/-- info: 'Geodesy.VectorTile.way_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.way_append

/-- info: 'Geodesy.VectorTile.Fits.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.Fits.map

/-- info: 'Geodesy.VectorTile.Fits.total_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.Fits.total_eq

/-- info: 'Geodesy.VectorTile.side_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.side_swap

/-- info: 'Geodesy.VectorTile.pass_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.pass_swap

/-- info: 'Geodesy.VectorTile.Fits.turns_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.Fits.turns_eq

/-- info: 'Geodesy.VectorTile.no_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.no_gap

/-- info: 'Geodesy.VectorTile.pass_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.pass_self

/-- info: 'Geodesy.VectorTile.pass_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.pass_split

/-- info: 'Geodesy.VectorTile.turns_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.turns_insert

/-- info: 'Geodesy.VectorTile.gap_without_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.gap_without_node

/-- info: 'Geodesy.VectorTile.fits_with_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.fits_with_node

/-- info: 'Geodesy.VectorTile.turns_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.turns_three

/-- info: 'Geodesy.VectorTile.side_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.side_sum

/-- info: 'Geodesy.VectorTile.side_height' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.side_height

/-- info: 'Geodesy.VectorTile.one_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.one_above

/-- info: 'Geodesy.VectorTile.one_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.one_below

/-- info: 'Geodesy.VectorTile.turns_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.turns_triangle

/-- info: 'Geodesy.VectorTile.turns_three_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.turns_three_reverse

/-- info: 'Geodesy.VectorTile.turns_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.turns_flat

/-- info: 'Geodesy.VectorTile.one_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.one_of_sum

/-- info: 'Geodesy.VectorTile.exactly_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.exactly_one

/-- info: 'Geodesy.VectorTile.exactly_one_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.exactly_one_triangle

/-- info: 'Geodesy.VectorTile.classify_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.classify_prune

/-- info: 'Geodesy.VectorTile.prune_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.prune_eq

/-- info: 'Geodesy.VectorTile.outer_only' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.outer_only

/-- info: 'Geodesy.Tiles.uniq_eq_twelveFaceId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.uniq_eq_twelveFaceId

/-- info: 'Geodesy.Tiles.uniq_numbersApart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.uniq_numbersApart

/-- info: 'Geodesy.Tiles.uniq_numbersFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.uniq_numbersFit

/-- info: 'Geodesy.Tiles.worldTile_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.worldTile_pole

/-- info: 'Geodesy.VectorTile.sum_keep_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.sum_keep_drop

/-- info: 'Geodesy.VectorTile.keep_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.keep_covers

/-- info: 'Geodesy.VectorTile.turns_triangle_turned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.turns_triangle_turned

/-- info: 'Geodesy.VectorTile.drop_triangles_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.drop_triangles_count

/-- info: 'Geodesy.VectorTile.drop_triangles_no_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.drop_triangles_no_gap

/-- info: 'Geodesy.VectorTile.ringArea_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.ringArea_three

/-- info: 'Geodesy.VectorTile.drop_quad_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.drop_quad_gap

/-- info: 'Geodesy.VectorTile.drop_filling_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.drop_filling_gap

/-- info: 'Geodesy.Tiles.halved_eq_lastFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.halved_eq_lastFrom

/-- info: 'Geodesy.Tiles.lookup_eq_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.lookup_eq_find

/-- info: 'Geodesy.Tiles.lookup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.lookup_iff

/-- info: 'Geodesy.Tiles.follow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.follow_iff

/-- info: 'Geodesy.Tiles.follow_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.follow_leaves

/-- info: 'Geodesy.Tiles.leaf_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.leaf_late

/-- info: 'Geodesy.Tiles.leaf_overlap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.leaf_overlap

/-- info: 'Geodesy.Tiles.follow_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Tiles.follow_self

/-- info: 'Geodesy.VectorTile.exists_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.exists_steps

/-- info: 'Geodesy.VectorTile.pointsForm_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.pointsForm_iff

/-- info: 'Geodesy.VectorTile.sequence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.sequence_iff

/-- info: 'Geodesy.VectorTile.sequence_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.sequence_write

/-- info: 'Geodesy.VectorTile.step_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.step_zero_iff

/-- info: 'Geodesy.VectorTile.skip_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.skip_chain

/-- info: 'Geodesy.VectorTile.line_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.line_enough

/-- info: 'Geodesy.VectorTile.ring_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.ring_tidy

/-- info: 'Geodesy.VectorTile.rings_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.rings_written

/-- info: 'Geodesy.VectorTile.enough_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.enough_flat

/-- info: 'Geodesy.VectorTile.rounded_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.VectorTile.rounded_short

/-- info: 'Geodesy.MapLibre.unzigzag_zigzag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.unzigzag_zigzag

/-- info: 'Geodesy.MapLibre.zigzag_unzigzag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.zigzag_unzigzag

/-- info: 'Geodesy.MapLibre.undelta_delta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.undelta_delta

/-- info: 'Geodesy.MapLibre.delta_undelta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.delta_undelta

/-- info: 'Geodesy.MapLibre.delta_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.delta_wraps

/-- info: 'Geodesy.MapLibre.readRuns_writeRuns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readRuns_writeRuns

/-- info: 'Geodesy.MapLibre.readRuns_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readRuns_sum

/-- info: 'Geodesy.MapLibre.read_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.read_write

/-- info: 'Geodesy.MapLibre.readVertices_writeVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readVertices_writeVertices

/-- info: 'Geodesy.MapLibre.vertices_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.vertices_example

/-- info: 'Geodesy.MapLibre.varint_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.varint_unique

/-- info: 'Geodesy.MapLibre.strict_writeVarint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.strict_writeVarint

/-- info: 'Geodesy.MapLibre.varint_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.varint_32

/-- info: 'Geodesy.MapLibre.varint_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.varint_64

/-- info: 'Geodesy.MapLibre.split_flatten' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.split_flatten

/-- info: 'Geodesy.MapLibre.split_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.split_some

/-- info: 'Geodesy.MapLibre.decode_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.decode_encode

/-- info: 'Geodesy.MapLibre.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.encode_decode

/-- info: 'Geodesy.MapLibre.encode_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.encode_map

/-- info: 'Geodesy.MapLibre.decode_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.decode_map

/-- info: 'Geodesy.MapLibre.threshold_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.threshold_example

/-- info: 'Geodesy.MapLibre.mixed_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.mixed_example

/-- info: 'Geodesy.MapLibre.line_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.line_example

/-- info: 'Geodesy.MapLibre.fill_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.fill_present

/-- info: 'Geodesy.MapLibre.fill_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.fill_some

/-- info: 'Geodesy.MapLibre.toBits_ofBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.toBits_ofBits

/-- info: 'Geodesy.MapLibre.ofBits_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.ofBits_lt

/-- info: 'Geodesy.MapLibre.readBytes_writeRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readBytes_writeRuns

/-- info: 'Geodesy.MapLibre.readBytes_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readBytes_exists

/-- info: 'Geodesy.MapLibre.runs_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.runs_example

/-- info: 'Geodesy.MapLibre.lookup_dictionary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.lookup_dictionary

/-- info: 'Geodesy.MapLibre.symbols_across' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.symbols_across

/-- info: 'Geodesy.MapLibre.symbols_example' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.symbols_example

/-- info: 'Geodesy.MapLibre.readFrames_writeFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readFrames_writeFrames

/-- info: 'Geodesy.MapLibre.frames_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.frames_append

/-- info: 'Geodesy.MapLibre.readNum_writeVarint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readNum_writeVarint

/-- info: 'Geodesy.MapLibre.readStream_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readStream_bytes

/-- info: 'Geodesy.MapLibre.ofLowFirst_lowFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.ofLowFirst_lowFirst

/-- info: 'Geodesy.MapLibre.gives_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_word

/-- info: 'Geodesy.MapLibre.readInts_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readInts_of

/-- info: 'Geodesy.MapLibre.readNats_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readNats_of

/-- info: 'Geodesy.MapLibre.unpack_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.unpack_pack

/-- info: 'Geodesy.MapLibre.readBools_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readBools_of

/-- info: 'Geodesy.MapLibre.readSteps_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readSteps_of

/-- info: 'Geodesy.MapLibre.ofZCode_zCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.ofZCode_zCode

/-- info: 'Geodesy.MapLibre.readCodes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readCodes_of

/-- info: 'Geodesy.MapLibre.gives_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_head

/-- info: 'Geodesy.MapLibre.readStrings_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readStrings_of

/-- info: 'Geodesy.MapLibre.readData_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readData_of

/-- info: 'Geodesy.MapLibre.readPicked_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readPicked_of

/-- info: 'Geodesy.MapLibre.gives_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_shapes

/-- info: 'Geodesy.MapLibre.gives_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_column

/-- info: 'Geodesy.MapLibre.readBody_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readBody_of

/-- info: 'Geodesy.MapLibre.IsBody.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.IsBody.unique

/-- info: 'Geodesy.MapLibre.readTile_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readTile_of

/-- info: 'Geodesy.MapLibre.gives_itemHead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_itemHead

/-- info: 'Geodesy.MapLibre.gives_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_item

/-- info: 'Geodesy.MapLibre.gives_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_items

/-- info: 'Geodesy.MapLibre.gives_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_shared

/-- info: 'Geodesy.MapLibre.readPacked_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readPacked_of

/-- info: 'Geodesy.MapLibre.isPacked_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.isPacked_exists

/-- info: 'Geodesy.MapLibre.pack_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.pack_append

/-- info: 'Geodesy.MapLibre.unpackBits_packBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.unpackBits_packBits

/-- info: 'Geodesy.MapLibre.decodeBlocks_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.decodeBlocks_of

/-- info: 'Geodesy.MapLibre.gives_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_page

/-- info: 'Geodesy.MapLibre.gives_pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.gives_pages

/-- info: 'Geodesy.MapLibre.readLast_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readLast_of

/-- info: 'Geodesy.MapLibre.wordsToBytes_bytesToWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.wordsToBytes_bytesToWords

/-- info: 'Geodesy.MapLibre.readWords_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readWords_of

/-- info: 'Geodesy.MapLibre.holdsBits_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.holdsBits_pack

/-- info: 'Geodesy.MapLibre.readDict_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readDict_of

/-- info: 'Geodesy.MapLibre.triples_placesOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.triples_placesOf

/-- info: 'Geodesy.MapLibre.readMesh_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readMesh_of

/-- info: 'Geodesy.MapLibre.TriTree.visit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.TriTree.visit_eq

/-- info: 'Geodesy.MapLibre.TriTree.sum_edges' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.TriTree.sum_edges

/-- info: 'Geodesy.MapLibre.readForest_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readForest_of

/-- info: 'Geodesy.MapLibre.readForest_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readForest_sound

/-- info: 'Geodesy.MapLibre.exists_forest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.exists_forest

/-- info: 'Geodesy.MapLibre.readPredicted_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.readPredicted_of

/-- info: 'Geodesy.MapLibre.exists_predicted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.exists_predicted

/-- info: 'Geodesy.MapLibre.formTwo_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.formTwo_good

/-- info: 'Geodesy.MapLibre.Two.gives_ints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.gives_ints

/-- info: 'Geodesy.MapLibre.Two.gives_floats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.gives_floats

/-- info: 'Geodesy.MapLibre.Two.gives_strings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.gives_strings

/-- info: 'Geodesy.MapLibre.Two.gives_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.gives_vertices

/-- info: 'Geodesy.MapLibre.Two.pieces_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.pieces_encode

/-- info: 'Geodesy.MapLibre.Two.Tree.gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.Tree.gives

/-- info: 'Geodesy.MapLibre.Two.gives_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.gives_geometry

/-- info: 'Geodesy.MapLibre.Two.readBody_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.readBody_of

/-- info: 'Geodesy.MapLibre.Two.IsBody.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.IsBody.unique

/-- info: 'Geodesy.MapLibre.Two.readTile_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.readTile_of

/-- info: 'Geodesy.MapLibre.Two.exists_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.MapLibre.Two.exists_body

/-- info: 'Geodesy.Geodesic.direction_dest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.direction_dest

/-- info: 'Geodesy.Geodesic.dest_at_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.dest_at_pole

/-- info: 'Geodesy.Geodesic.course_north_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.course_north_pole

/-- info: 'Geodesy.Geodesic.course_bearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.course_bearing

/-- info: 'Geodesy.Geodesic.course_bearing_eq_greatArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.course_bearing_eq_greatArc

/-- info: 'Geodesy.Geodesic.bearing_course' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.bearing_course

/-- info: 'Geodesy.Geodesic.course_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.course_half

/-- info: 'Geodesy.Geodesic.angle_course_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_course_half

/-- info: 'Geodesy.Geodesic.hasDerivAt_course_arrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.hasDerivAt_course_arrival

/-- info: 'Geodesy.Geodesic.course_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.course_backward

/-- info: 'Geodesy.Geodesic.heading_hasBearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.heading_hasBearing

/-- info: 'Geodesy.Geodesic.nearestOnArc_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.nearestOnArc_mem

/-- info: 'Geodesy.Geodesic.angle_nearestOnArc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.angle_nearestOnArc_le

/-- info: 'Geodesy.Geodesic.equidistant_of_foot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.equidistant_of_foot_zero

/-- info: 'Geodesy.Geodesic.cross_foot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.cross_foot

/-- info: 'Geodesy.Geodesic.cross_test_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.cross_test_u

/-- info: 'Geodesy.Geodesic.cross_test_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.cross_test_w

/-- info: 'Geodesy.Projection.rhumbLon_rhumbBearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumbLon_rhumbBearing

/-- info: 'Geodesy.Projection.rhumbDelta_eq_curveLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumbDelta_eq_curveLength

/-- info: 'Geodesy.Projection.rhumbDelta_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumbDelta_comm

/-- info: 'Geodesy.Projection.rhumbDelta_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumbDelta_parallel

/-- info: 'Geodesy.Projection.rhumbDest_on_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.rhumbDest_on_line

/-- info: 'Geodesy.Projection.lonLatRingArea_eq_area2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.lonLatRingArea_eq_area2

/-- info: 'Geodesy.Projection.lonLatRingArea_eq_sum_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.lonLatRingArea_eq_sum_band

/-- info: 'Geodesy.Projection.lonLatRingArea_octant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.lonLatRingArea_octant

/-- info: 'Geodesy.Projection.lonLatRingArea_octant_two_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.lonLatRingArea_octant_two_poles

/-- info: 'Geodesy.Projection.angle_le_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.angle_le_of_lipschitz

/-- info: 'Geodesy.Projection.greatCircleDistance_le_rhumb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.greatCircleDistance_le_rhumb

/-- info: 'Geodesy.surfaceDist_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.surfaceDist_sphere

/-- info: 'Geodesy.ellipsoidDist_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ellipsoidDist_bounds

/-- info: 'Geodesy.ellipsoidDist_bounds_parametric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.ellipsoidDist_bounds_parametric

/-- info: 'Geodesy.wgs84_haversine_mean_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.wgs84_haversine_mean_radius

/-- info: 'Geodesy.Projection.sin_half_sq_eq_mercator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.sin_half_sq_eq_mercator

/-- info: 'Geodesy.Projection.centralAngle_bounds_mercatorDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.centralAngle_bounds_mercatorDist

/-- info: 'Geodesy.Projection.mercator_buffer_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.mercator_buffer_bounds

/-- info: 'Geodesy.AuxiliarySphere.hasDerivAt_auxPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.AuxiliarySphere.hasDerivAt_auxPoint

/-- info: 'Geodesy.AuxiliarySphere.auxTangent_deriv_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.AuxiliarySphere.auxTangent_deriv_normal

/-- info: 'Geodesy.AuxiliarySphere.auxSpeed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.AuxiliarySphere.auxSpeed_eq

/-- info: 'Geodesy.Geodesic.greatArc_mem_hemispheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.greatArc_mem_hemispheres

/-- info: 'Geodesy.PolygonArea.ringArea_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.PolygonArea.ringArea_eq

/-- info: 'Geodesy.PolygonArea.ringArea_around_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.PolygonArea.ringArea_around_pole

/-- info: 'Geodesy.PolygonArea.ringArea_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.PolygonArea.ringArea_between

/-- info: 'Geodesy.PolygonArea.exists_latitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.PolygonArea.exists_latitude

/-- info: 'Geodesy.PolygonArea.sideArea_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.PolygonArea.sideArea_geodesic

/-- info: 'Geodesy.PolygonArea.ellipsoidArea_sdiff_holes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.PolygonArea.ellipsoidArea_sdiff_holes

/-- info: 'Geodesy.Spherical.area_polygonRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.area_polygonRegion

/-- info: 'Geodesy.Spherical.isConvex_of_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.isConvex_of_left

/-- info: 'Geodesy.Spherical.centroidRegion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.centroidRegion_eq

/-- info: 'Geodesy.Spherical.centroidRegion_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.centroidRegion_reverse

/-- info: 'Geodesy.Spherical.lintegral_spherical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.lintegral_spherical

/-- info: 'Geodesy.Spherical.map_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.map_cylinder

/-- info: 'Geodesy.Spherical.share_mul_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.share_mul_cell

/-- info: 'Geodesy.DiscArea.area_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.DiscArea.area_comparison

/-- info: 'Geodesy.DiscArea.geodesicDisc_area_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.DiscArea.geodesicDisc_area_bounds

/-- info: 'Geodesy.Andoyer.lambert_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Andoyer.lambert_first_order

/-- info: 'Geodesy.Andoyer.andoyer_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Andoyer.andoyer_first_order

/-- info: 'Geodesy.Andoyer.sphere_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Andoyer.sphere_ends

/-- info: 'Geodesy.Vincenty.correction_eq_vincenty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Vincenty.correction_eq_vincenty

/-- info: 'Geodesy.Vincenty.abs_deriv_correction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Vincenty.abs_deriv_correction_le

/-- info: 'Geodesy.Vincenty.vincenty_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Vincenty.vincenty_tendsto

/-- info: 'Geodesy.Vincenty.vincenty_tendsto_earth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Vincenty.vincenty_tendsto_earth

/-- info: 'Geodesy.Vincenty.vincenty_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Vincenty.vincenty_equator

/-- info: 'Geodesy.Vincenty.vincenty_equator_not_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Vincenty.vincenty_equator_not_tendsto

/-- info: 'Geodesy.Spherical.sin_angle_rounded_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.sin_angle_rounded_le

/-- info: 'Geodesy.Spherical.angle_rounded_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.angle_rounded_le

/-- info: 'Geodesy.Spherical.tri_rounded_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.tri_rounded_pos

/-- info: 'Geodesy.Geodesic.Shortest.calibration_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.Shortest.calibration_le_length

/-- info: 'Geodesy.Geodesic.Shortest.calibration_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.Shortest.calibration_geodesic

/-- info: 'Geodesy.Geodesic.Shortest.geodesic_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Geodesic.Shortest.geodesic_le_length

/-- info: 'Geodesy.Spherical.closedCap_subset_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.closedCap_subset_regular

/-- info: 'Geodesy.Spherical.regular_subset_closedCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.regular_subset_closedCap

/-- info: 'Geodesy.Spherical.area_regular_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Spherical.area_regular_bounds

/-- info: 'Geodesy.Thomas.thomas_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Thomas.thomas_eq

/-- info: 'Geodesy.Thomas.taylor_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Thomas.taylor_two

/-- info: 'Geodesy.Thomas.thomas_second_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Thomas.thomas_second_order

/-- info: 'Geodesy.LongitudeWrap.wrapLon_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LongitudeWrap.wrapLon_mem

/-- info: 'Geodesy.LongitudeWrap.ofDegrees_wrapLon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LongitudeWrap.ofDegrees_wrapLon

/-- info: 'Geodesy.LongitudeWrap.eq_wrapLon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.LongitudeWrap.eq_wrapLon

/-- info: 'Geodesy.Projection.tileX_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.tileX_exact

/-- info: 'Geodesy.Projection.abs_mercatorY_sub_cubic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.abs_mercatorY_sub_cubic_le

/-- info: 'Geodesy.Projection.cubic_pixel_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cubic_pixel_mid

/-- info: 'Geodesy.Projection.cubic_pixel_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Geodesy.Projection.cubic_pixel_all
