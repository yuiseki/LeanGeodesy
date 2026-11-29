import JointWorld.SphericalKernel
import JointWorld.Terrain
import JointWorld.World
import JointWorld.Camera
import JointWorld.Aggregation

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
