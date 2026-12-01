import LeanGeodesy.Spherical.Covering
import LeanGeodesy.Spherical.SurfaceMeasure

/-!
# Radial cones and spherical caps

Coordinate descriptions of the radial cone over a subset of `UnitSphere`.
-/

namespace Geodesy.Spherical

open Set Real

/-- Membership in a unit-sphere radial cone means lying on a ray through one
of its spherical directions, at a radius strictly between zero and one. -/
theorem unitSphereRadialCone_mem_iff {A : Set UnitSphere} {x : E3} :
    x ∈ unitSphereRadialCone A ↔
      ∃ u ∈ A, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = t • u.1 := by
  change x ∈ radialCone (SphereEllipsoid.unitSphereHomeomorph '' A) ↔ _
  constructor
  · intro hx
    rcases Set.mem_smul.mp hx with ⟨t, ht, y, hy, hxy⟩
    rcases hy with ⟨z, hz, rfl⟩
    rcases hz with ⟨u, hu, rfl⟩
    exact ⟨u, hu, t, ht.1, ht.2,
      by simpa only [SphereEllipsoid.coe_unitSphereHomeomorph] using hxy.symm⟩
  · rintro ⟨u, hu, t, ht0, ht1, rfl⟩
    apply Set.mem_smul.mpr
    refine ⟨t, ⟨ht0, ht1⟩, u.1, ?_, rfl⟩
    exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hu)

/-- Scaling a unit vector by a positive real gives that real as its norm. -/
theorem norm_smul_unitSphere {u : UnitSphere} {t : ℝ} (ht : 0 < t) :
    ‖t • u.1‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, u.2, mul_one]

/-- A positive multiple of a unit vector is nonzero. -/
theorem smul_unitSphere_ne_zero {u : UnitSphere} {t : ℝ} (ht : 0 < t) :
    t • u.1 ≠ 0 := by
  intro h
  have hn := norm_smul_unitSphere (u := u) ht
  rw [h, norm_zero] at hn
  linarith

/-- In a positive radial representation, the radius is the norm of the point
and the spherical direction is recovered by normalization. -/
theorem unitSphere_eq_norm_inv_smul {u : UnitSphere} {t : ℝ} (ht : 0 < t)
    {x : E3} (hxu : x = t • u.1) : u.1 = ‖x‖⁻¹ • x := by
  rw [hxu, norm_smul_unitSphere ht]
  simp [smul_smul, ht.ne']

/-- Normalizing a nonzero vector gives a point of `UnitSphere`. -/
noncomputable def normalizeUnitSphere (x : E3) (hx : x ≠ 0) : UnitSphere :=
  ⟨(‖x‖⁻¹ : ℝ) • x, norm_smul_inv_norm hx⟩

/-- The normalized vector has unit norm. -/
theorem norm_normalizeUnitSphere (x : E3) (hx : x ≠ 0) :
    ‖(normalizeUnitSphere x hx).1‖ = 1 := (normalizeUnitSphere x hx).2

/-- Inner product with a normalized vector is the original inner product
scaled by the reciprocal norm. -/
theorem inner_normalized {c : UnitSphere} {x : E3} (_hx : x ≠ 0) :
    inner ℝ c.1 ((‖x‖⁻¹ : ℝ) • x) = inner ℝ c.1 x / ‖x‖ := by
  rw [real_inner_smul_right]
  simp [div_eq_mul_inv, mul_comm]

/-- The normalized inner-product threshold is equivalent to its homogeneous
form. -/
theorem normalized_inner_iff {c : UnitSphere} {x : E3} (hx : x ≠ 0) (k : ℝ) :
    k ≤ inner ℝ c.1 ((‖x‖⁻¹ : ℝ) • x) ↔ k * ‖x‖ ≤ inner ℝ c.1 x := by
  rw [inner_normalized hx]
  exact le_div_iff₀ (norm_pos_iff.mpr hx)

/-- The radial cone over a cap is described by a homogeneous inner-product
inequality. This is valid for every center and every cap radius in `[0, π]`. -/
theorem unitSphereRadialCone_closedCap_eq {c : UnitSphere} {a : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ π) :
    unitSphereRadialCone (closedCap c a) =
      {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ cos a * ‖x‖ ≤ inner ℝ c.1 x} := by
  ext x
  rw [unitSphereRadialCone_mem_iff]
  constructor
  · rintro ⟨u, hu, t, ht0, ht1, hxu⟩
    have hnorm : ‖x‖ = t := by rw [hxu, norm_smul_unitSphere ht0]
    have hcap : cos a ≤ inner ℝ c.1 u.1 :=
      (mem_closedCap_iff ha0 haπ c u).mp hu
    refine ⟨by rw [hnorm]; exact ht0, by rw [hnorm]; exact ht1, ?_⟩
    calc
      cos a * ‖x‖ = t * cos a := by rw [hnorm]; ring
      _ ≤ t * inner ℝ c.1 u.1 := mul_le_mul_of_nonneg_left hcap ht0.le
      _ = inner ℝ c.1 x := by rw [hxu, real_inner_smul_right]
  · rintro ⟨hx0, hx1, hcos⟩
    have hxne : x ≠ 0 := by
      intro hzero
      simp [hzero] at hx0
    have hunit : cos a ≤ inner ℝ c.1 ((‖x‖⁻¹ : ℝ) • x) := by
      rw [inner_normalized hxne]
      exact (le_div_iff₀ hx0).2 hcos
    let u := normalizeUnitSphere x hxne
    have hu : u ∈ closedCap c a := (mem_closedCap_iff ha0 haπ c u).2 hunit
    refine ⟨u, hu, ‖x‖, hx0, hx1, ?_⟩
    dsimp [u, normalizeUnitSphere]
    calc
      x = (‖x‖ * ‖x‖⁻¹) • x := by rw [mul_inv_cancel₀ (ne_of_gt hx0), one_smul]
      _ = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul]

/-- The existing north pole in `poles2`, viewed in Euclidean coordinates. -/
noncomputable def coveringNorthPole : UnitSphere := poles2 0

theorem coveringNorthPole_coords :
    (coveringNorthPole.1 0 = 0) ∧ (coveringNorthPole.1 1 = 0) ∧
      coveringNorthPole.1 2 = 1 ∧ ‖coveringNorthPole.1‖ = 1 := by
  refine ⟨?_, ?_, ?_, coveringNorthPole.2⟩ <;> simp [coveringNorthPole, poles2, vec3]

/-- The north pole's inner product with a vector is its third coordinate. -/
theorem inner_coveringNorthPole (x : E3) :
    inner ℝ coveringNorthPole.1 x = x 2 := by
  rw [← vec3_eta x]
  simp [coveringNorthPole, poles2, inner_vec3]

/-- For a cap centered at the north pole, its radial cone is the region above
the homogeneous height threshold. -/
theorem unitSphereRadialCone_northPole_eq {a : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π) :
    unitSphereRadialCone (closedCap coveringNorthPole a) =
      {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ cos a * ‖x‖ ≤ x 2} := by
  rw [unitSphereRadialCone_closedCap_eq ha0 haπ]
  congr 1
  ext x
  rw [inner_coveringNorthPole]

/-- A unit-sphere radial cone contains only points strictly inside the open
unit ball. -/
theorem unitSphereRadialCone_subset_openBall (A : Set UnitSphere) :
    unitSphereRadialCone A ⊆ Metric.ball (0 : E3) 1 :=
  radialCone_subset_openBall _

/-- The origin is excluded from every unit-sphere radial cone. -/
theorem zero_not_mem_unitSphereRadialCone (A : Set UnitSphere) :
    (0 : E3) ∉ unitSphereRadialCone A :=
  zero_not_mem_radialCone _

/-- A point of norm one cannot lie in a unit-sphere radial cone. -/
theorem not_mem_unitSphereRadialCone_of_norm_eq_one {A : Set UnitSphere}
    {x : E3} (hx : ‖x‖ = 1) : x ∉ unitSphereRadialCone A := by
  intro h
  have hball := unitSphereRadialCone_subset_openBall A h
  simp [Metric.mem_ball, dist_eq_norm, sub_zero, hx] at hball

example : unitSphereRadialCone (closedCap coveringNorthPole 0) =
    {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖ ≤ x 2} := by
  simpa using unitSphereRadialCone_northPole_eq (a := 0) (by norm_num) (by positivity)

example : unitSphereRadialCone (closedCap coveringNorthPole (Real.pi / 2)) =
    {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ 0 ≤ x 2} := by
  simpa [Real.cos_pi_div_two] using
    unitSphereRadialCone_northPole_eq (a := Real.pi / 2) (by positivity) (by nlinarith [Real.pi_pos])

example : unitSphereRadialCone (closedCap coveringNorthPole Real.pi) =
    {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ -‖x‖ ≤ x 2} := by
  simpa [Real.cos_pi] using
    unitSphereRadialCone_northPole_eq (a := Real.pi) (by positivity) le_rfl

end Geodesy.Spherical
