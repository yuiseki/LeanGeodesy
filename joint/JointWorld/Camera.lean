import LeanGeodesy
import LeanComputationalGeometry

/-!
# Joint D: georeferenced cameras (LeanGeodesy × LeanComputationalGeometry)

World points are given in ECEF (`E3`); a local ENU frame at latitude `φ`,
longitude `λ` and origin `p₀` turns them into local coordinates
(`Geodesy.enu`), and a camera with pose `(R, t)` in that frame sees the camera
coordinates `R d + t` (`ComputationalGeometry.Camera.rigid`).

* **The whole chain preserves distances** for an orthogonal `R`: squared
  distances between camera coordinates equal squared ECEF distances
  (`camCoords_dist`).
* **Two georeferenced cameras are epipolar-consistent**: for poses
  `(R₁, t₁)`, `(R₂, t₂)` in the same frame (`R₁` orthogonal), every world
  point's images satisfy `x₂ ⬝ (t ⨯ R x₁) = 0` with the relative pose
  `R = R₂ R₁ᵀ`, `t = t₂ − R t₁` (`georeferenced_epipolar`).
-/

namespace JointWorld

open Geodesy Matrix ComputationalGeometry.Camera

/-- ENU coordinates of an ECEF point as a plain vector. -/
noncomputable def localVec (φ lam : ℝ) (p₀ p : E3) : Vec3 :=
  WithLp.ofLp (enu φ lam (p - p₀))

/-- Camera coordinates of an ECEF point. -/
noncomputable def camCoords (φ lam : ℝ) (p₀ : E3) (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Vec3) (p : E3) :
    Vec3 := rigid R t (localVec φ lam p₀ p)

theorem dot_ofLp (x : E3) : WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- **The chain ECEF → ENU → camera preserves distances.** -/
theorem camCoords_dist {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (φ lam : ℝ) (p₀ : E3) (t : Vec3) (p q : E3) :
    (camCoords φ lam p₀ R t p - camCoords φ lam p₀ R t q) ⬝ᵥ
      (camCoords φ lam p₀ R t p - camCoords φ lam p₀ R t q) = ‖p - q‖ ^ 2 := by
  rw [camCoords, camCoords, dist_rigid hR, localVec, localVec, ← WithLp.ofLp_sub, dot_ofLp,
    ← dist_eq_norm, dist_enu, dist_eq_norm]

/-- **Georeferenced two-view consistency.** -/
theorem georeferenced_epipolar {R₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₁ : R₁ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (R₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ : Vec3)
    (φ lam : ℝ) (p₀ p : E3) (z₁ z₂ : ℝ) :
    (z₂⁻¹ • camCoords φ lam p₀ R₂ t₂ p) ⬝ᵥ
      ((t₂ - (R₂ * R₁ᵀ) *ᵥ t₁) ⨯₃ ((R₂ * R₁ᵀ) *ᵥ (z₁⁻¹ • camCoords φ lam p₀ R₁ t₁ p))) = 0 := by
  have h : R₁ᵀ * R₁ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR₁
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hX : camCoords φ lam p₀ R₂ t₂ p =
      (R₂ * R₁ᵀ) *ᵥ camCoords φ lam p₀ R₁ t₁ p + (t₂ - (R₂ * R₁ᵀ) *ᵥ t₁) := by
    simp only [camCoords, rigid, mulVec_add, mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]
    abel
  rw [hX]
  exact epipolar _ _ _ z₁ z₂

end JointWorld
