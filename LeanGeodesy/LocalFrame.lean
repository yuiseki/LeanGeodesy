import LeanGeodesy.GeodeticCoordinate
import LeanGeodesy.Curvature
import LeanGeodesy.FirstFundamentalForm
import LeanGeodesy.Helmert
import LeanGeodesy.Geodesic

/-!
# Local tangent frames: ENU and NED

At geodetic latitude `φ` and longitude `λ` the **east, north, up** vectors are

* `east  = (−sin λ, cos λ, 0)`,
* `north = (−sin φ cos λ, −sin φ sin λ, cos φ)`,
* `up    = (cos φ cos λ, cos φ sin λ, sin φ)`,

`up` being the ellipsoid normal of `GeodeticCoordinate.normal` and the `direction` of
`Geodesic.lean` (`up_eq_normal`): the *ellipsoidal* vertical, which is not the direction of
gravity (the plumb line) and not the direction to the Earth's centre on an
ellipsoid; neither can be derived from this geometry alone.

* The frame is orthonormal (`inner_east_north`, …, `norm_up`) and right
  handed: `east × north = up` (`east_cross_north`, with the cross product
  `Geodesy.cross` of `Helmert.lean`). NED (`north, east, −up`)
  is right handed too (`north_cross_east`).
* ENU coordinates of a displacement `d` from the frame origin are its inner
  products with the three vectors (`enu`); `d` is recovered from them
  (`enu_reconstruct`), lengths are preserved (`norm_enu`), hence distances
  between points (`dist_enu`): ECEF ↔ ENU is an isometry for a fixed origin.
* **At the poles the frame is not a function of the point**: at `φ = π/2` all
  longitudes give the same `up` but different `east` vectors
  (`pole_frame_not_unique`).
* `areaElement_eq`: in latitude–longitude coordinates the area element of the
  ellipsoid is `√(EG − F²) = M N cos φ`, from the first fundamental form
  (`firstFormE_eq`, `firstFormF_eq`, `firstFormG_eq`); on the unit sphere it is
  `cos φ`, the density of area-uniform sampling (`SphereSampling.lean`).
-/

namespace Geodesy

open Real

/-- The east unit vector. -/
noncomputable def east (lam : ℝ) : E3 := vec3 (-sin lam) (cos lam) 0

/-- The north unit vector. -/
noncomputable def north (φ lam : ℝ) : E3 := vec3 (-sin φ * cos lam) (-sin φ * sin lam) (cos φ)

/-- The up unit vector (ellipsoid normal): the existing `direction` of
`Geodesic.lean`, under the name used for local frames. -/
noncomputable abbrev up (φ lam : ℝ) : E3 := Geodesic.direction φ lam

theorem up_eq_normal (c : GeodeticCoordinate) (lam : ℝ) (h : c.lon = (lam : Real.Angle)) :
    up c.lat.1 lam = c.normal := by
  simp [up, Geodesic.direction, GeodeticCoordinate.normal, h, Real.Angle.cos_coe, Real.Angle.sin_coe]

theorem inner_east_north (φ lam : ℝ) : inner ℝ (east lam) (north φ lam) = 0 := by
  rw [east, north, inner_vec3]; ring

theorem inner_east_up (φ lam : ℝ) : inner ℝ (east lam) (up φ lam) = 0 := by
  rw [east, up, Geodesic.direction, inner_vec3]; ring

theorem inner_north_up (φ lam : ℝ) : inner ℝ (north φ lam) (up φ lam) = 0 := by
  rw [north, up, Geodesic.direction, inner_vec3]; linear_combination (-(sin φ * cos φ)) * sin_sq_add_cos_sq lam

theorem norm_east (lam : ℝ) : ‖east lam‖ = 1 := by
  have h : ‖east lam‖ ^ 2 = 1 := by
    rw [east, norm_vec3_sq]; nlinarith [sin_sq_add_cos_sq lam]
  nlinarith [norm_nonneg (east lam)]

theorem norm_north (φ lam : ℝ) : ‖north φ lam‖ = 1 := by
  have h : ‖north φ lam‖ ^ 2 = 1 := by
    rw [north, norm_vec3_sq]
    linear_combination (sin φ ^ 2) * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (north φ lam)]

theorem norm_up (φ lam : ℝ) : ‖up φ lam‖ = 1 := by
  have h : ‖up φ lam‖ ^ 2 = 1 := by
    rw [up, Geodesic.direction, norm_vec3_sq]
    linear_combination (cos φ ^ 2) * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (up φ lam)]

/-- **ENU is right handed**: `east × north = up`. -/
theorem east_cross_north (φ lam : ℝ) : cross (east lam) (north φ lam) = up φ lam := by
  simp only [cross, east, north, up, Geodesic.direction, vec3_0, vec3_1, vec3_2]
  apply vec3_congr
  · ring
  · ring
  · linear_combination sin φ * sin_sq_add_cos_sq lam

/-- **NED is right handed**: `north × east = −up` (down). -/
theorem north_cross_east (φ lam : ℝ) : cross (north φ lam) (east lam) = -up φ lam := by
  have : -up φ lam = vec3 (-(cos φ * cos lam)) (-(cos φ * sin lam)) (-sin φ) := by
    ext i; fin_cases i <;> simp [up, Geodesic.direction, vec3]
  rw [this]
  simp only [cross, east, north, vec3_0, vec3_1, vec3_2]
  apply vec3_congr
  · ring
  · ring
  · linear_combination (-sin φ) * sin_sq_add_cos_sq lam

/-- ENU coordinates of a displacement `d`. -/
noncomputable def enu (φ lam : ℝ) (d : E3) : E3 :=
  vec3 (inner ℝ d (east lam)) (inner ℝ d (north φ lam)) (inner ℝ d (up φ lam))

/-- **The displacement is recovered from its ENU coordinates.** -/
theorem enu_reconstruct (φ lam : ℝ) (d : E3) :
    inner ℝ d (east lam) • east lam + inner ℝ d (north φ lam) • north φ lam +
      inner ℝ d (up φ lam) • up φ lam = d := by
  rw [← vec3_eta d]
  set x := d 0; set y := d 1; set z := d 2
  have hφ := sin_sq_add_cos_sq φ
  have hl := sin_sq_add_cos_sq lam
  simp only [east, north, up, Geodesic.direction, inner_vec3, vec3_smul, vec3_add]
  apply vec3_congr
  · linear_combination (x * cos lam ^ 2 + y * sin lam * cos lam) * hφ + x * hl
  · linear_combination (y * sin lam ^ 2 + x * sin lam * cos lam) * hφ + y * hl
  · linear_combination z * hφ

/-- **ENU coordinates preserve length.** -/
theorem norm_enu (φ lam : ℝ) (d : E3) : ‖enu φ lam d‖ = ‖d‖ := by
  have h1 : ‖enu φ lam d‖ ^ 2 = ‖d‖ ^ 2 := by
    have e := congrArg (inner ℝ d) (enu_reconstruct φ lam d)
    simp only [inner_add_right, inner_smul_right] at e
    rw [enu, norm_vec3_sq, ← real_inner_self_eq_norm_sq, ← e]
    ring
  nlinarith [norm_nonneg (enu φ lam d), norm_nonneg d, sq_nonneg (‖enu φ lam d‖ - ‖d‖),
    sq_nonneg (‖enu φ lam d‖ + ‖d‖)]

theorem enu_sub (φ lam : ℝ) (p q : E3) : enu φ lam (p - q) = enu φ lam p - enu φ lam q := by
  simp only [enu, inner_sub_left]
  rw [← vec3_eta (vec3 _ _ _ - vec3 _ _ _)]
  simp [vec3]

/-- **ECEF → ENU (fixed origin `p₀`) preserves distances.** -/
theorem dist_enu (φ lam : ℝ) (p₀ p q : E3) :
    dist (enu φ lam (p - p₀)) (enu φ lam (q - p₀)) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← enu_sub, sub_sub_sub_cancel_right, norm_enu]

/-- **At the poles the local frame is not determined by the point**: at
`φ = π/2` the longitudes `0` and `π/2` give the same up vector but different
east vectors. -/
theorem pole_frame_not_unique :
    up (π / 2) 0 = up (π / 2) (π / 2) ∧ east 0 ≠ east (π / 2) := by
  constructor
  · simp [up, Geodesic.direction]
  · intro h
    have := congrArg (fun v : E3 => v 1) h
    simp [east] at this

/-- **The area element** in latitude–longitude coordinates is `M N cos φ` on the
closed latitudes. -/
theorem areaElement_eq (E : ReferenceEllipsoid) {φ : ℝ} (hφ : -(π / 2) ≤ φ ∧ φ ≤ π / 2)
    (lam : ℝ) :
    Real.sqrt (E.firstFormE φ lam * E.firstFormG φ lam - E.firstFormF φ lam ^ 2) =
      E.meridianRadius φ * E.primeVerticalRadius φ * cos φ := by
  rw [E.firstFormE_eq, E.firstFormF_eq, E.firstFormG_eq]
  have hc : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨hφ.1, hφ.2⟩
  have h1 := E.meridianRadius_pos φ
  have h2 := E.primeVerticalRadius_pos φ
  rw [show E.meridianRadius φ ^ 2 * (E.primeVerticalRadius φ * cos φ) ^ 2 - 0 ^ 2 =
    (E.meridianRadius φ * E.primeVerticalRadius φ * cos φ) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

end Geodesy
