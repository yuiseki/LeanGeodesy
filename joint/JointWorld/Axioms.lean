import JointWorld.SphericalKernel
import JointWorld.Terrain
import JointWorld.World
import JointWorld.Camera
import JointWorld.Aggregation
import JointWorld.Clearance
import JointWorld.WorldV2

/-!
# Axiom audit of the four-library joint theorems

Built only when `LEAN_SPATIAL_STATISTICS` is given to `scripts/joint_check.sh`.
-/

/-- info: 'JointWorld.chordalGaussian_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.chordalGaussian_psd

/-- info: 'JointWorld.centralAngle_equator_arccos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.centralAngle_equator_arccos

/-- info: 'JointWorld.geodesicGaussian_not_psd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.geodesicGaussian_not_psd

/-- info: 'JointWorld.bary_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.bary_sum

/-- info: 'JointWorld.bary_vertex_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.bary_vertex_a

/-- info: 'JointWorld.interp_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.interp_affine

/-- info: 'JointWorld.interp_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.interp_mem_Icc

/-- info: 'JointWorld.bary_on_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.bary_on_edge

/-- info: 'JointWorld.interp_edge_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.interp_edge_agree

/-- info: 'JointWorld.variance_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.variance_interp

/-- info: 'JointWorld.frame_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.frame_isometry

/-- info: 'JointWorld.heights_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.heights_law

/-- info: 'JointWorld.base_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.base_valid

/-- info: 'JointWorld.jitter_base_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.jitter_base_valid

/-- info: 'JointWorld.jitter_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.jitter_preserves

/-- info: 'JointWorld.jitter_ae_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.jitter_ae_valid

/-- info: 'JointWorld.jitter_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.jitter_nontrivial

/-- info: 'JointWorld.observation_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.observation_consistent

/-- info: 'JointWorld.common_motion_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.common_motion_preserves

/-- info: 'JointWorld.dot_ofLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.dot_ofLp

/-- info: 'JointWorld.camCoords_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.camCoords_dist

/-- info: 'JointWorld.georeferenced_epipolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.georeferenced_epipolar

/-- info: 'JointWorld.intersectionWeights_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.intersectionWeights_props

/-- info: 'JointWorld.Clearance.clear_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.Clearance.clear_move

/-- info: 'JointWorld.Clearance.clear_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.Clearance.clear_moves

/-- info: 'JointWorld.Clearance.valid_of_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.Clearance.valid_of_clear

/-- info: 'JointWorld.Clearance.budget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.Clearance.budget_valid

/-- info: 'JointWorld.Clearance.ae_budget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.Clearance.ae_budget_valid

/-- info: 'JointWorld.Clearance.toward_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.Clearance.toward_small

/-- info: 'JointWorld.Clearance.drift_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.Clearance.drift_breaks

/-- info: 'JointWorld.V2.orient₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.orient₁

/-- info: 'JointWorld.V2.orient₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.orient₂

/-- info: 'JointWorld.V2.mesh_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.mesh_covers

/-- info: 'JointWorld.V2.terrainH_eq_interp₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.terrainH_eq_interp₁

/-- info: 'JointWorld.V2.terrainH_eq_interp₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.terrainH_eq_interp₂

/-- info: 'JointWorld.V2.terrainH_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.terrainH_diag

/-- info: 'JointWorld.V2.terrainH_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.terrainH_le

/-- info: 'JointWorld.V2.terrainH_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.terrainH_add_const

/-- info: 'JointWorld.V2.valid_observationConsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.valid_observationConsistent

/-- info: 'JointWorld.V2.downRot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.downRot_mem

/-- info: 'JointWorld.V2.obstacles_follow_terrain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.obstacles_follow_terrain

/-- info: 'JointWorld.V2.generate_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.generate_valid

/-- info: 'JointWorld.V2.generate_observationConsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.generate_observationConsistent

/-- info: 'JointWorld.V2.generate_ae_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.generate_ae_valid

/-- info: 'JointWorld.V2.height0_hasGaussianLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.height0_hasGaussianLaw

/-- info: 'JointWorld.V2.generate_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.generate_nondegenerate

/-- info: 'JointWorld.V2.generate_heights_law_ne_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.generate_heights_law_ne_dirac

/-- info: 'JointWorld.V2.generate_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.generate_nonconstant

/-- info: 'JointWorld.V2.downRot_eq_quatRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.downRot_eq_quatRot

/-- info: 'JointWorld.V2.terrainMesh_oriented_not_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.terrainMesh_oriented_not_closed

/-- info: 'JointWorld.V2.generate_heights_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointWorld.V2.generate_heights_support
