import JointWorld.Terrain
import JointWorld.Camera
import LeanGeospatial

/-!
# JointWorld V2: one world state, one random generator, end-to-end theorems

`World.lean` (V1) proves facts about terrain, Gaussian heights, a jittered
cube and two-view geometry one at a time. This file puts them into **one
world state** and **one generator** `generate : Ω → World`, and proves
validity and observation consistency **for the same generated world**.

## The world (`World`)

* a geodetic origin and local ENU frame (`φ`, `λ`, `origin`); local points are
  vectors `ℝ³` and their ECEF positions are `origin + ofEnu φ λ X`
  (LeanGeodesy);
* a terrain over the unit square, triangulated by the two triangles
  `v₀ v₁ v₂` and `v₀ v₂ v₃` (LeanComputationalGeometry's `orient`), with a height
  at each of the four vertices; the surface is the piecewise affine
  interpolant `terrainH`, equal on each triangle to the joint library's
  barycentric `interp` (`terrainH_eq_interp₁`, `terrainH_eq_interp₂`) and
  continuous across the shared diagonal (`terrainH_diag`);
* two box obstacles (footprint centre, base height, fixed half-width `1/10`
  and height `1`), the solid ground under the terrain, the occupied space and
  the free space (LeanGeospatial's `Disjoint` for non-overlap);
* a camera: position, orientation, pinhole intrinsics
  (LeanComputationalGeometry's `Camera.Intrinsics`), and an observation
  target.

## Validity (`Valid`): every condition explicit

mesh orientation and coverage of the square; ECEF ↔ ENU consistency; obstacle
footprints inside the square; obstacles disjoint; **model condition**: each
obstacle's base is the terrain height at its footprint centre (an explicit
modelling choice; nothing about physical stability is claimed); camera in
free space; camera orientation in `SO(3)`; target on the first obstacle;
target at positive depth and inside the frustum `|x|, |y| ≤ z`; the open
segment from camera to target meets no occupied point (visibility).

## The generator (`generate`)

The sample is `ω = (h, j)`: `h ∈ ℝ⁴` the vertex heights, `j ∈ ℝ⁴` horizontal
jitters of the two obstacles. **Placement depends on the terrain**: each
obstacle's base is read off the generated surface, and the camera altitude
is `Σ|hᵥ| + 2`, above every terrain point and obstacle top whatever the
heights. Heights are unbounded (Gaussian); no truncation is needed because
the placement adapts to them.

## End-to-end theorems

* `generate_valid`: admissible jitters (`|jₖ| ≤ 1/20`) give a valid world, for
  **every** height vector;
* `generate_ae_valid`: under `μ = N(m, S) ⊗ ν` with `ν`-almost surely admissible
  jitters, the generated world is valid almost surely;
* `valid_observationConsistent` and `generate_observationConsistent`: in every
  valid world, in particular in `generate ω`, the target has a valid
  projection, lies in the frustum, is recovered by unprojection, and is
  visible;
* `generate_nondegenerate`: for positive definite `S`, no world is generated
  almost surely (the height of vertex `0` is Gaussian with variance
  `S₀₀ > 0`), so the law of the heights statistic is not a Dirac measure
  (`generate_heights_law_ne_dirac`); nonconstancy follows
  (`generate_nonconstant`), not conversely
  (`Randomization.nonconstant_but_degenerate`);
* `generate_heights_support`: for positive definite `S` the law of the
  generated vertex heights has full support `ℝ⁴`: the generator covers every
  height configuration in the sense of the support (obstacle jitters are
  constrained to the admissible box and are not claimed to cover anything);
* `obstacles_follow_terrain`: raising all heights by `c` raises both obstacle
  bases by `c`;
* `downRot_eq_quatRot`: the camera orientation is the rotation of the unit
  quaternion `i` (LeanComputationalGeometry's `Rotation.lean`);
  `terrainMesh_oriented_not_closed`: the terrain mesh is oriented and has a
  boundary (LeanComputationalGeometry's `Mesh.lean`).

## Trust boundary

Proved: the statements above, by the Lean kernel, about the mathematical
objects defined here. Not proved: that any executable sampler produces
`N(m, S)` (floating point, pseudo-random numbers), physical stability or
realism of the scene, coverage of all valid worlds by the generator, or any
transfer to real data.
-/

namespace JointWorld.V2

open Geodesy SpatialStatistics MeasureTheory ProbabilityTheory Matrix Set
open ComputationalGeometry ComputationalGeometry.Camera

/-! ## Terrain mesh -/

/-- A point of the plane. -/
noncomputable def pt (x y : ℝ) : Point2D := WithLp.toLp 2 ![x, y]

@[simp] theorem pt_x (x y : ℝ) : (pt x y).x = x := by simp [pt, Point2D.x]
@[simp] theorem pt_y (x y : ℝ) : (pt x y).y = y := by simp [pt, Point2D.y]

/-- The mesh vertices: the corners of the unit square. -/
noncomputable def v0 : Point2D := pt 0 0
noncomputable def v1 : Point2D := pt 1 0
noncomputable def v2 : Point2D := pt 1 1
noncomputable def v3 : Point2D := pt 0 1

theorem orient₁ : orient v0 v1 v2 = 1 := by simp [orient_def, v0, v1, v2]
theorem orient₂ : orient v0 v2 v3 = 1 := by simp [orient_def, v0, v2, v3]

/-- The square is covered by the two triangles, with nonnegative barycentric
orientations in the triangle that contains the point. -/
theorem mesh_covers {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (0 ≤ orient (pt x y) v1 v2 ∧ 0 ≤ orient v0 (pt x y) v2 ∧ 0 ≤ orient v0 v1 (pt x y)) ∨
      (0 ≤ orient (pt x y) v2 v3 ∧ 0 ≤ orient v0 (pt x y) v3 ∧ 0 ≤ orient v0 v2 (pt x y)) := by
  simp only [orient_def, v0, v1, v2, v3, pt_x, pt_y]
  rcases le_total y x with h | h
  · left; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · right; refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The piecewise affine terrain height on the square. -/
noncomputable def terrainH (h : Fin 4 → ℝ) (x y : ℝ) : ℝ :=
  if y ≤ x then h 0 + (h 1 - h 0) * x + (h 2 - h 1) * y
  else h 0 + (h 2 - h 3) * x + (h 3 - h 0) * y

/-- **On the first triangle the terrain is the barycentric interpolant.** -/
theorem terrainH_eq_interp₁ (h : Fin 4 → ℝ) {x y : ℝ} (hxy : y ≤ x) :
    terrainH h x y = interp v0 v1 v2 (h 0) (h 1) (h 2) (pt x y) := by
  have e := interp_affine (a := v0) (b := v1) (c := v2) (by rw [orient₁]; norm_num)
    (h 1 - h 0) (h 2 - h 1) (h 0) (pt x y)
  have e2 : interp v0 v1 v2 (h 0) (h 1) (h 2) (pt x y) =
      interp v0 v1 v2 ((h 1 - h 0) * v0.x + (h 2 - h 1) * v0.y + h 0)
        ((h 1 - h 0) * v1.x + (h 2 - h 1) * v1.y + h 0)
        ((h 1 - h 0) * v2.x + (h 2 - h 1) * v2.y + h 0) (pt x y) := by
    congr 1 <;> simp [v0, v1, v2]
  rw [e2, e]; simp only [terrainH, hxy, ↓reduceIte]; simp; ring

/-- **On the second triangle the terrain is the barycentric interpolant.** -/
theorem terrainH_eq_interp₂ (h : Fin 4 → ℝ) {x y : ℝ} (hxy : ¬ y ≤ x) :
    terrainH h x y = interp v0 v2 v3 (h 0) (h 2) (h 3) (pt x y) := by
  have e := interp_affine (a := v0) (b := v2) (c := v3) (by rw [orient₂]; norm_num)
    (h 2 - h 3) (h 3 - h 0) (h 0) (pt x y)
  have e2 : interp v0 v2 v3 (h 0) (h 2) (h 3) (pt x y) =
      interp v0 v2 v3 ((h 2 - h 3) * v0.x + (h 3 - h 0) * v0.y + h 0)
        ((h 2 - h 3) * v2.x + (h 3 - h 0) * v2.y + h 0)
        ((h 2 - h 3) * v3.x + (h 3 - h 0) * v3.y + h 0) (pt x y) := by
    congr 1 <;> simp [v0, v2, v3]
  rw [e2, e]; simp only [terrainH, hxy, ↓reduceIte]; simp; ring

/-- **Continuity across the shared edge**: the two affine pieces agree on the
diagonal. -/
theorem terrainH_diag (h : Fin 4 → ℝ) (x : ℝ) :
    h 0 + (h 1 - h 0) * x + (h 2 - h 1) * x = h 0 + (h 2 - h 3) * x + (h 3 - h 0) * x := by ring

/-- A bound on the terrain from the vertex heights. -/
def heightBound (h : Fin 4 → ℝ) : ℝ := |h 0| + |h 1| + |h 2| + |h 3|

theorem le_heightBound (h : Fin 4 → ℝ) (i : Fin 4) : h i ≤ heightBound h := by
  have := abs_nonneg (h 0); have := abs_nonneg (h 1); have := abs_nonneg (h 2)
  have := abs_nonneg (h 3)
  fin_cases i <;> simp [heightBound] <;> linarith [le_abs_self (h 0), le_abs_self (h 1),
    le_abs_self (h 2), le_abs_self (h 3)]

/-- **The terrain lies below the height bound on the square.** -/
theorem terrainH_le (h : Fin 4 → ℝ) {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    terrainH h x y ≤ heightBound h := by
  have b0 := le_heightBound h 0; have b1 := le_heightBound h 1
  have b2 := le_heightBound h 2; have b3 := le_heightBound h 3
  unfold terrainH
  split_ifs with hxy
  · have e : h 0 + (h 1 - h 0) * x + (h 2 - h 1) * y = (1 - x) * h 0 + (x - y) * h 1 + y * h 2 := by
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left b0 (by linarith : (0 : ℝ) ≤ 1 - x),
      mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ x - y),
      mul_le_mul_of_nonneg_left b2 hy.1]
  · have e : h 0 + (h 2 - h 3) * x + (h 3 - h 0) * y = (1 - y) * h 0 + x * h 2 + (y - x) * h 3 := by
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left b0 (by linarith : (0 : ℝ) ≤ 1 - y),
      mul_le_mul_of_nonneg_left b2 hx.1,
      mul_le_mul_of_nonneg_left b3 (by linarith : (0 : ℝ) ≤ y - x)]

/-- **Shifting all heights shifts the terrain.** -/
theorem terrainH_add_const (h : Fin 4 → ℝ) (c x y : ℝ) :
    terrainH (fun i => h i + c) x y = terrainH h x y + c := by
  unfold terrainH; split_ifs <;> ring

/-! ## The world state -/

/-- Obstacle half-width. -/
noncomputable def halfW : ℝ := 1 / 10
/-- Obstacle height. -/
def obsH : ℝ := 1

/-- A world state. -/
structure World where
  φ : ℝ
  lam : ℝ
  origin : E3
  heights : Fin 4 → ℝ
  anchor : Fin 2 → ℝ × ℝ
  base : Fin 2 → ℝ
  camPos : Vec3
  camRot : Matrix (Fin 3) (Fin 3) ℝ
  K : Intrinsics
  target : Vec3

namespace World

variable (w : World)

/-- ECEF position of a local point. -/
noncomputable def ecef (X : Vec3) : E3 := w.origin + ofEnu w.φ w.lam (WithLp.toLp 2 X)

/-- The `i`-th obstacle. -/
def box (i : Fin 2) : Set Vec3 :=
  {X | |X 0 - (w.anchor i).1| ≤ halfW ∧ |X 1 - (w.anchor i).2| ≤ halfW ∧
    w.base i ≤ X 2 ∧ X 2 ≤ w.base i + obsH}

/-- The column over the square. -/
def column : Set Vec3 := {X | (0 ≤ X 0 ∧ X 0 ≤ 1) ∧ (0 ≤ X 1 ∧ X 1 ≤ 1)}

/-- The solid ground under the terrain. -/
def ground : Set Vec3 := {X | X ∈ column ∧ X 2 ≤ terrainH w.heights (X 0) (X 1)}

/-- Occupied space. -/
def occupied : Set Vec3 := w.box 0 ∪ w.box 1 ∪ w.ground

/-- Free space in the column. -/
def free : Set Vec3 := column \ w.occupied

/-- Camera coordinates of the target. -/
def targetCam : Vec3 := Camera.camCoords w.camRot w.camPos w.target

/-- **Validity**: every condition explicit. -/
structure Valid : Prop where
  mesh : 0 < orient v0 v1 v2 ∧ 0 < orient v0 v2 v3
  frame : ∀ X : Vec3, enu w.φ w.lam (w.ecef X - w.origin) = WithLp.toLp 2 X
  footprint : ∀ i, (halfW ≤ (w.anchor i).1 ∧ (w.anchor i).1 ≤ 1 - halfW) ∧
    (halfW ≤ (w.anchor i).2 ∧ (w.anchor i).2 ≤ 1 - halfW)
  separated : Disjoint (w.box 0) (w.box 1)
  onTerrain : ∀ i, w.base i = terrainH w.heights (w.anchor i).1 (w.anchor i).2
  camFree : w.camPos ∈ w.free
  camPose : w.camRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  targetOn : w.target ∈ w.box 0
  depth : 0 < w.targetCam 2
  frustum : InFrustum 1 w.targetCam
  visible : ∀ τ ∈ Ico (0 : ℝ) 1, w.camPos + τ • (w.target - w.camPos) ∉ w.occupied

/-- **Observation consistency**: the target has a valid projection inside the
image square, unprojection at its depth returns it, and it is visible. -/
def ObservationConsistent : Prop :=
  ∃ x, project? w.targetCam = some x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧
    w.camPos + w.camRotᵀ *ᵥ (w.targetCam 2 • x) = w.target ∧
    ∀ τ ∈ Ico (0 : ℝ) 1, w.camPos + τ • (w.target - w.camPos) ∉ w.occupied

end World

/-- **Every valid world is observation consistent.** -/
theorem valid_observationConsistent {w : World} (hw : w.Valid) : w.ObservationConsistent := by
  have hO : w.camRot ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hw.camPose).1
  have hp : project? w.targetCam = some (Camera.image w.targetCam) :=
    (project?_eq_some_iff _ _).mpr ⟨hw.depth, rfl⟩
  obtain ⟨-, h1, h2⟩ := (inFrustum_iff 1 _).mp hw.frustum
  exact ⟨_, hp, h1, h2, unproject_project hO hp, hw.visible⟩

/-! ## The generator -/

/-- The sample space: vertex heights and obstacle jitters. -/
abbrev Ω := EuclideanSpace ℝ (Fin 4) × (Fin 4 → ℝ)

/-- Admissible samples: jitters at most `1/20` in each coordinate. -/
def Admissible (ω : Ω) : Prop := ∀ k, |ω.2 k| ≤ 1 / 20

/-- The camera orientation: looking straight down. -/
def downRot : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

theorem downRot_mem : downRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [downRot, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [downRot, Matrix.det_fin_three]

/-- **The camera orientation is the rotation of the unit quaternion `i`**
(LeanComputationalGeometry's `quatRot`): a half turn about the east axis. -/
theorem downRot_eq_quatRot : downRot = quatRot ⟨0, 1, 0, 0⟩ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [downRot, quatRot]

/-- The terrain mesh as a combinatorial mesh: consistently oriented, and **not
closed** (it has a boundary), as a surface patch over the square should be. -/
theorem terrainMesh_oriented_not_closed :
    Meshes.Oriented [(0, 1, 2), (0, 2, 3)] = true ∧ Meshes.Closed [(0, 1, 2), (0, 2, 3)] = false := by
  decide

/-- Unit focal length, principal point at the origin. -/
def unitK : Intrinsics := ⟨1, 0, 0, one_pos⟩

/-- **The generator.** -/
noncomputable def generate (φ lam : ℝ) (p₀ : E3) (ω : Ω) : World :=
  let h : Fin 4 → ℝ := fun i => ω.1 i
  let a : Fin 2 → ℝ × ℝ := ![(1 / 4 + ω.2 0, 1 / 2 + ω.2 1), (3 / 4 + ω.2 2, 1 / 2 + ω.2 3)]
  let b : Fin 2 → ℝ := fun i => terrainH h (a i).1 (a i).2
  { φ := φ, lam := lam, origin := p₀, heights := h, anchor := a, base := b,
    camPos := ![(a 0).1, (a 0).2, heightBound h + obsH + 1]
    camRot := downRot
    K := unitK
    target := ![(a 0).1, (a 0).2, b 0 + obsH] }

variable (φ lam : ℝ) (p₀ : E3)

/-- **Obstacles follow the terrain**: raising every height by `c` raises both
obstacle bases by `c`. -/
theorem obstacles_follow_terrain (ω : Ω) (c : ℝ) (i : Fin 2) :
    (generate φ lam p₀ (ω.1 + WithLp.toLp 2 (fun _ => c), ω.2)).base i =
      (generate φ lam p₀ ω).base i + c := by
  simp only [generate]
  rw [← terrainH_add_const]
  rfl

/-- **End-to-end validity**: admissible jitters give a valid world, for every
height vector. -/
theorem generate_valid {ω : Ω} (hω : Admissible ω) : (generate φ lam p₀ ω).Valid := by
  set w := generate φ lam p₀ ω with hwdef
  have j0 := abs_le.mp (hω 0); have j1 := abs_le.mp (hω 1)
  have j2 := abs_le.mp (hω 2); have j3 := abs_le.mp (hω 3)
  set h : Fin 4 → ℝ := fun i => ω.1 i with hh
  have hb0 : w.base 0 ≤ heightBound h :=
    show terrainH h (1 / 4 + ω.2 0) (1 / 2 + ω.2 1) ≤ _ from
    terrainH_le h ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hb1 : w.base 1 ≤ heightBound h :=
    show terrainH h (3 / 4 + ω.2 2) (1 / 2 + ω.2 3) ≤ _ from
    terrainH_le h ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hw0 : w.heights = h := rfl
  have hcam : w.camPos = ![1 / 4 + ω.2 0, 1 / 2 + ω.2 1, heightBound h + obsH + 1] := rfl
  have htgt : w.target = ![1 / 4 + ω.2 0, 1 / 2 + ω.2 1, w.base 0 + obsH] := rfl
  have ha0 : w.anchor 0 = (1 / 4 + ω.2 0, 1 / 2 + ω.2 1) := rfl
  have ha1 : w.anchor 1 = (3 / 4 + ω.2 2, 1 / 2 + ω.2 3) := rfl
  have hR : w.camRot = downRot := rfl
  have hcamTgt : w.targetCam = ![0, 0, heightBound h + 1 - w.base 0] := by
    simp only [World.targetCam, Camera.camCoords, hR, hcam, htgt, downRot]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, obsH]
  have hdepth : 0 < heightBound h + 1 - w.base 0 := by linarith
  have hH : obsH = 1 := rfl
  have hW : halfW = 1 / 10 := rfl
  refine ⟨⟨by rw [orient₁]; norm_num, by rw [orient₂]; norm_num⟩, fun X => enu_localToECEF _ _ _ _,
    ?_, ?_, fun i => rfl, ?_, downRot_mem, ?_, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [ha0, hW]; constructor <;> constructor <;> linarith
    · rw [ha1, hW]; constructor <;> constructor <;> linarith
  · rw [Set.disjoint_left]
    rintro X ⟨hx0, -, -, -⟩ ⟨hx1, -, -, -⟩
    rw [ha0, hW] at hx0; rw [ha1, hW] at hx1
    have := abs_le.mp hx0; have := abs_le.mp hx1
    simp only at *; linarith
  · refine ⟨?_, ?_⟩
    · simp only [World.column, hcam, mem_ofPred_eq]
      simp; constructor <;> constructor <;> linarith
    · rintro ((hX | hX) | hX)
      · obtain ⟨-, -, -, h4⟩ := hX
        rw [hcam] at h4; simp at h4; linarith
      · obtain ⟨-, -, -, h4⟩ := hX
        rw [hcam] at h4; simp at h4; linarith
      · obtain ⟨hc, h3⟩ := hX
        have hc' := hc
        simp only [World.column, mem_ofPred_eq] at hc'
        have := terrainH_le w.heights hc'.1 hc'.2
        rw [hcam] at h3 this; rw [hw0] at h3 this; simp at h3 this; rw [hH] at h3; linarith
  · simp only [World.box, mem_ofPred_eq, htgt, ha0]
    simp [hW, hH]
  · rw [hcamTgt]; simpa using hdepth
  · rw [hcamTgt]
    refine ⟨by simpa using hdepth, ?_, ?_⟩ <;> simp <;> linarith
  · intro τ hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    have hz : w.base 0 + obsH < (w.camPos + τ • (w.target - w.camPos)) 2 := by
      rw [hcam, htgt]; simp
      rw [hH] at *; nlinarith
    have hx : (w.camPos + τ • (w.target - w.camPos)) 0 = 1 / 4 + ω.2 0 := by
      rw [hcam, htgt]; simp
    have hy : (w.camPos + τ • (w.target - w.camPos)) 1 = 1 / 2 + ω.2 1 := by
      rw [hcam, htgt]; simp
    rintro ((hX | hX) | hX)
    · obtain ⟨-, -, -, h4⟩ := hX; linarith
    · obtain ⟨h1, -, -, -⟩ := hX
      rw [hx, ha1, hW] at h1
      have := abs_le.mp h1; simp only at this; linarith
    · obtain ⟨-, h3⟩ := hX
      rw [hx, hy] at h3
      have hb : w.base 0 = terrainH w.heights (1 / 4 + ω.2 0) (1 / 2 + ω.2 1) := rfl
      rw [hH] at hz; linarith

/-- **Observation consistency of the generated world** (the same world as in
`generate_valid`). -/
theorem generate_observationConsistent {ω : Ω} (hω : Admissible ω) :
    (generate φ lam p₀ ω).Valid ∧ (generate φ lam p₀ ω).ObservationConsistent :=
  ⟨generate_valid φ lam p₀ hω, valid_observationConsistent (generate_valid φ lam p₀ hω)⟩

/-! ## The random world -/

variable (m : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (ν : Measure (Fin 4 → ℝ))

/-- The sampling law: correlated Gaussian heights, independent jitters. -/
noncomputable def law : Measure Ω := (multivariateGaussian m S).prod ν

/-- **Almost sure validity.** -/
theorem generate_ae_valid [IsProbabilityMeasure ν] (hν : ∀ᵐ j ∂ν, ∀ k, |j k| ≤ 1 / 20) :
    ∀ᵐ ω ∂(law m S ν), (generate φ lam p₀ ω).Valid ∧ (generate φ lam p₀ ω).ObservationConsistent :=
  (Measure.quasiMeasurePreserving_snd.ae hν).mono fun _ hω =>
    generate_observationConsistent φ lam p₀ hω

/-- The height of vertex `0` under the law is Gaussian with variance `S₀₀`. -/
theorem height0_hasGaussianLaw [IsProbabilityMeasure ν] (hS : S.PosSemidef) :
    HasGaussianLaw (fun ω : Ω => ω.1 0) (law m S ν) ∧ Var[fun ω : Ω => ω.1 0; law m S ν] = S 0 0 := by
  have hmap : (law m S ν).map (fun ω : Ω => ω.1 0) =
      (multivariateGaussian m S).map (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) → ℝ) := by
    rw [law, show (fun ω : Ω => ω.1 0) =
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have : IsGaussian ((law m S ν).map (fun ω : Ω => ω.1 0)) := by rw [hmap]; infer_instance
  refine ⟨IsGaussian.hasGaussianLaw (by fun_prop), ?_⟩
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin 4) => x 0 := by fun_prop
  have e1 := variance_map (X := fun x : EuclideanSpace ℝ (Fin 4) => x 0) (Y := (Prod.fst : Ω → _))
    (μ := law m S ν) hm.aemeasurable measurable_fst.aemeasurable
  rw [show (fun ω : Ω => ω.1 0) = (fun x : EuclideanSpace ℝ (Fin 4) => x 0) ∘ Prod.fst from rfl,
    ← e1, law, Measure.map_fst_prod, measure_univ, one_smul, ← covariance_self (by fun_prop)]
  exact covariance_eval_multivariateGaussian hS 0 0

/-- **The generated world is nondegenerate**: no world is produced almost
surely. -/
theorem generate_nondegenerate [IsProbabilityMeasure ν] (hS : S.PosDef) :
    Randomization.Nondegenerate (law m S ν) (generate φ lam p₀) := by
  obtain ⟨hG, hV⟩ := height0_hasGaussianLaw m S ν hS.posSemidef
  have := Randomization.nondegenerate_of_hasGaussianLaw hG (by rw [hV]; exact (hS.diag_pos).ne')
  exact Randomization.Nondegenerate.of_comp (s := fun w : World => w.heights 0) this

/-- **The law of the generated vertex height is not a Dirac measure.** -/
theorem generate_heights_law_ne_dirac [IsProbabilityMeasure ν] (hS : S.PosDef) (c : ℝ) :
    (law m S ν).map (fun ω => (generate φ lam p₀ ω).heights 0) ≠ Measure.dirac c := by
  obtain ⟨hG, hV⟩ := height0_hasGaussianLaw m S ν hS.posSemidef
  exact Randomization.map_ne_dirac (by fun_prop)
    (Randomization.nondegenerate_of_hasGaussianLaw hG (by rw [hV]; exact (hS.diag_pos).ne')) c

/-- Nonconstancy follows from nondegeneracy (the converse fails,
`Randomization.nonconstant_but_degenerate`). -/
theorem generate_nonconstant (hS : S.PosDef) : Randomization.Nonconstant (generate φ lam p₀) := by
  have : IsProbabilityMeasure (law 0 S (Measure.dirac 0)) := by unfold law; infer_instance
  exact (generate_nondegenerate φ lam p₀ 0 S (Measure.dirac 0) hS).nonconstant

/-- **Coverage of the height configurations**: for positive definite `S` the
law of the generated vertex heights has the whole of `ℝ⁴` as support; every
height vector is a possible outcome in the sense of the support. -/
theorem generate_heights_support [IsProbabilityMeasure ν] (hS : S.PosDef) :
    ((law m S ν).map fun ω => WithLp.toLp 2 (generate φ lam p₀ ω).heights).support = Set.univ := by
  have h : (fun ω : Ω => WithLp.toLp 2 (generate φ lam p₀ ω).heights) = Prod.fst := rfl
  rw [h, law, Measure.map_fst_prod, measure_univ, one_smul]
  exact support_multivariateGaussian m hS

end JointWorld.V2
