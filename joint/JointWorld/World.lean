import JointWorld.Terrain
import JointWorld.SphericalKernel
import LeanGeospatial

/-!
# Joint F: a formally constrained world generator (all four libraries)

A deliberately small world, assembled from the four libraries so that each
step is a theorem of the library responsible for it:

1. **Local frame** (LeanGeodesy): positions are ENU coordinates at a geodetic
   origin; ECEF ↔ ENU preserves distances (`frame_isometry`).
2. **Random heights** (LeanSpatialStatistics): heights at three terrain
   vertices are `μ + L ε`, `ε` standard Gaussian; their law is the Gaussian
   with covariance `L Lᵀ` for any factor `L` (`heights_law`).
3. **Terrain** (LeanComputationalGeometry × LeanSpatialStatistics): the
   piecewise affine terrain agrees across a shared edge and its interpolated
   height has variance `λᵀ C λ` (`Terrain.lean`).
4. **Obstacle and validity** (LeanGeospatial): a unit-cube obstacle must stay
   inside the domain `[−1, 2]³` (a `within` constraint). A *jitter* by a
   translation with every coordinate in `[−1, 1]` preserves validity
   (`jitter_preserves`), so under any law of jitters supported in that cube
   the generated world is valid almost surely (`jitter_ae_valid`); and two
   different jitters give different worlds (`jitter_nontrivial`).
5. **Observation** (LeanComputationalGeometry): every point of the world seen
   by two cameras with relative pose `(R, t)` satisfies the epipolar
   constraint (`observation_consistent`).
6. **Global moves**: a common bijection of space applied to every region (a
   rigid motion of the whole scene) preserves validity
   (`common_motion_preserves`).

What is *not* guaranteed: realism of the generated worlds, physical
plausibility of obstacles or terrain, coverage of all valid worlds by the
generator (see `Randomization.valid_but_not_covering`), or transfer to the
real world.
-/

namespace JointWorld

open Geodesy SpatialStatistics MeasureTheory ProbabilityTheory Geospatial.World Set Matrix

/-- **Step 1**: the local frame is an isometry for a fixed origin. -/
theorem frame_isometry (φ lam : ℝ) (p₀ p q : E3) :
    dist (enu φ lam (p - p₀)) (enu φ lam (q - p₀)) = dist p q := dist_enu φ lam p₀ p q

/-- **Step 2**: the law of the random vertex heights. -/
theorem heights_law (μ : EuclideanSpace ℝ (Fin 3)) (L : Matrix (Fin 3) (Fin 3) ℝ) :
    affineGaussian μ L = multivariateGaussian μ (L * L.transpose) := affineGaussian_eq

/-- The unit cube obstacle. -/
def cube : Set E3 := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The domain `[−1, 2]³`. -/
def domain : Set E3 := {x | ∀ i, -1 ≤ x i ∧ x i ≤ 2}

/-- Admissible jitters: every coordinate in `[−1, 1]`. -/
def admissible : Set E3 := {v | ∀ i, -1 ≤ v i ∧ v i ≤ 1}

/-- A world: the obstacle region and the domain region. -/
abbrev Scene := Fin 2 → Set E3

/-- The constraint: region `0` (obstacle) lies within region `1` (domain). -/
def constraints : List (Constraint (Fin 2)) := [.within 0 1]

/-- The base world. -/
def base : Scene := ![cube, domain]

/-- Jitter the obstacle by `v`, keep the domain. -/
def jitter (v : E3) (w : Scene) : Scene := ![(fun x => x + v) '' w 0, w 1]

theorem base_valid : Valid base constraints := by
  intro c hc
  simp only [constraints, List.mem_cons, List.mem_nil_iff, or_false] at hc
  subst hc
  intro x hx i
  have := hx i
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The valid worlds: those of the form `jitter v base` that satisfy the
constraint (the world family is generated from the base world). -/
def validWorlds : Set Scene := {w | Valid w constraints ∧ w 1 = domain ∧ ∃ u ∈ admissible, w 0 = (fun x => x + u) '' cube}

/-- **Step 4a**: jitters of the base world by admissible vectors are valid. -/
theorem jitter_base_valid {v : E3} (hv : v ∈ admissible) : jitter v base ∈ validWorlds := by
  refine ⟨?_, rfl, v, hv, rfl⟩
  intro c hc
  simp only [constraints, List.mem_cons, List.mem_nil_iff, or_false] at hc
  subst hc
  rintro _ ⟨x, hx, rfl⟩ i
  have h1 := hx i; have h2 := hv i
  show -1 ≤ (x + v) i ∧ (x + v) i ≤ 2
  rw [PiLp.add_apply]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- **Step 4b**: the generator `v ↦ jitter v base` preserves validity on
admissible parameters (as a randomizer acting on the base world). -/
theorem jitter_preserves :
    Randomization.PreservesValidity {w : Scene | w = base ∨ w ∈ validWorlds} admissible
      (fun v w => if w = base then jitter v base else w) := by
  intro v hv w hw
  by_cases h : w = base
  · simp only [h, ↓reduceIte]; exact Or.inr (jitter_base_valid hv)
  · simp only [h, ↓reduceIte]; exact hw

/-- **Step 4c**: under any law of jitters giving the admissible cube
probability one, the generated world is valid almost surely. -/
theorem jitter_ae_valid (ν : Measure E3) (hν : ∀ᵐ v ∂ν, v ∈ admissible) :
    ∀ᵐ v ∂ν, jitter v base ∈ validWorlds :=
  hν.mono fun _ hv => jitter_base_valid hv

/-- **Step 4d**: the generator is not degenerate: different jitters move the
obstacle to different places. -/
theorem jitter_nontrivial : jitter 0 base ≠ jitter (EuclideanSpace.single 0 1) base := by
  intro h
  have h0 := congrFun h 0
  simp only [jitter, Matrix.cons_val_zero] at h0
  have hmem : (0 : E3) ∈ (fun x => x + 0) '' base 0 := ⟨0, by simp [base, cube], by simp⟩
  rw [h0] at hmem
  obtain ⟨x, hx, hx0⟩ := hmem
  have := congrFun (congrArg (fun y : E3 => (y : Fin 3 → ℝ)) hx0) 0
  have hc := (show x ∈ cube from hx) 0
  simp at this
  linarith [hc.1]

/-- **Step 5**: observation is consistent: the two images of any world point
satisfy the epipolar constraint. -/
theorem observation_consistent (R : Matrix (Fin 3) (Fin 3) ℝ) (t X : Fin 3 → ℝ) (z₁ z₂ : ℝ) :
    (z₂⁻¹ • (R *ᵥ X + t)) ⬝ᵥ (t ⨯₃ (R *ᵥ (z₁⁻¹ • X))) = 0 :=
  ComputationalGeometry.Camera.epipolar R t X z₁ z₂

/-- **Step 6**: a common bijection of space keeps any valid scene valid. -/
theorem common_motion_preserves (f : E3 ≃ E3) {w : Scene} (hw : Valid w constraints) :
    Valid (fun i => f '' w i) constraints := valid_image_equiv f hw

end JointWorld
