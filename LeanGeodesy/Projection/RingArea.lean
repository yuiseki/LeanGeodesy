import LeanGeodesy.Projection.EqualArea
import LeanGeodesy.VectorTile.Winding

/-!
# The area of a ring of longitudes and latitudes

Map libraries compute the area of a polygon given in longitude and latitude by one sum over its
corners, `R² / 2 · ∑ (λ_{i+2} - λ_i) sin φ_{i+1}` (`lonLatRingArea`). Which area is that?

* `lonLatRingArea_eq_area2`: it is the area of the straight-sided polygon that Lambert's cylindrical
  equal-area map `(λ, sin φ)` draws through the same corners.
* `lonLatRingArea_eq_sum_band`: so on the sphere **it is exact when the sides are straight on that map**:
  it is the signed sum of the areas between the sides and the equator (`edgeBand`), integrals of the
  area element of the sphere. Sides along a meridian or a parallel are of this kind.
* It is not the area inside the great circles through the corners. For the triangle with two corners
  on the equator a quarter turn apart and the third at the pole, which fills an eighth of the sphere,
  the sum gives **half of the area** (`lonLatRingArea_octant`). With the pole written twice, once for
  each meridian, it gives all of it (`lonLatRingArea_octant_two_poles`).

The sum is positive for clockwise rings; programs take its absolute value. Longitudes are unwrapped
numbers: a ring that crosses the antimeridian has to keep counting.
-/

namespace Geodesy.Projection

open Real Finset

section Ring

variable {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (R : ℝ) (lam φ : ι → ℝ)

/-- The sum over the corners of a ring; `σ` gives the next corner. -/
noncomputable def lonLatRingArea : ℝ :=
  R ^ 2 / 2 * ∑ i, (lam (σ (σ i)) - lam i) * sin (φ (σ i))

/-- **It is the area on Lambert's cylindrical equal-area map**, with the other sign. -/
theorem lonLatRingArea_eq_area2 :
    lonLatRingArea σ R lam φ = -(R ^ 2 / 2 * VectorTile.area2 σ fun i => (lam i, sin (φ i))) := by
  have h := VectorTile.sum_next σ fun i => lam (σ i) * sin (φ i)
  simp only [lonLatRingArea, VectorTile.area2, VectorTile.cross, sub_mul, sum_sub_distrib]
  have h2 : ∑ i, sin (φ i) * lam (σ i) = ∑ i, lam (σ (σ i)) * sin (φ (σ i)) := by
    rw [h]; exact sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]; ring

/-- The height `sin φ` at longitude `x` of the side from `(lam₁, φ₁)` to `(lam₂, φ₂)` that is straight on
the equal-area map. -/
noncomputable def sideHeight (lam₁ φ₁ lam₂ φ₂ x : ℝ) : ℝ :=
  sin φ₁ + (x - lam₁) / (lam₂ - lam₁) * (sin φ₂ - sin φ₁)

/-- The area of the sphere between such a side and the equator: positive to the east and north. -/
noncomputable def edgeBand (R lam₁ φ₁ lam₂ φ₂ : ℝ) : ℝ :=
  ∫ x in lam₁..lam₂, ∫ t in (0 : ℝ)..arcsin (sideHeight lam₁ φ₁ lam₂ φ₂ x), R * (R * cos t)

theorem sideHeight_mem {lam₁ lam₂ x : ℝ} (φ₁ φ₂ : ℝ) (hx : x ∈ Set.uIcc lam₁ lam₂)
    (h : lam₁ ≠ lam₂) : sideHeight lam₁ φ₁ lam₂ φ₂ x ∈ Set.Icc (-1 : ℝ) 1 := by
  have ht : 0 ≤ (x - lam₁) / (lam₂ - lam₁) ∧ (x - lam₁) / (lam₂ - lam₁) ≤ 1 := by
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [Set.uIcc_of_le h'.le] at hx
      exact ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hx.2])⟩
    · rw [Set.uIcc_of_ge h'.le] at hx
      exact ⟨div_nonneg_of_nonpos (by linarith [hx.2]) (by linarith),
        (div_le_one_of_neg (by linarith)).mpr (by linarith [hx.1])⟩
  have a1 := neg_one_le_sin φ₁
  have a2 := sin_le_one φ₁
  have b1 := neg_one_le_sin φ₂
  have b2 := sin_le_one φ₂
  rw [sideHeight]
  constructor <;> nlinarith [ht.1, ht.2]

/-- The band is a trapezoid on the equal-area map. -/
theorem edgeBand_eq (lam₁ φ₁ lam₂ φ₂ : ℝ) :
    edgeBand R lam₁ φ₁ lam₂ φ₂ = R ^ 2 * ((lam₂ - lam₁) * (sin φ₁ + sin φ₂) / 2) := by
  by_cases h : lam₁ = lam₂
  · subst h; simp [edgeBand]
  have h' : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have e : ∀ x ∈ Set.uIcc lam₁ lam₂,
      (∫ t in (0 : ℝ)..arcsin (sideHeight lam₁ φ₁ lam₂ φ₂ x), R * (R * cos t)) =
        R ^ 2 * (sin φ₁ - lam₁ / (lam₂ - lam₁) * (sin φ₂ - sin φ₁)) +
          R ^ 2 * ((sin φ₂ - sin φ₁) / (lam₂ - lam₁)) * x := fun x hx => by
    have hm := sideHeight_mem φ₁ φ₂ hx h
    simp only [intervalIntegral.integral_const_mul, integral_cos, sin_zero, sub_zero,
      sin_arcsin hm.1 hm.2]
    rw [sideHeight]; field_simp; ring
  rw [edgeBand, intervalIntegral.integral_congr e, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  field_simp
  ring

/-- **The sum is exact for sides that are straight on the equal-area map.** -/
theorem lonLatRingArea_eq_sum_band : lonLatRingArea σ R lam φ =
    ∑ i, edgeBand R (lam i) (φ i) (lam (σ i)) (φ (σ i)) := by
  have h := VectorTile.sum_next σ fun i => lam i * sin (φ i)
  rw [lonLatRingArea_eq_area2]
  simp only [edgeBand_eq, VectorTile.area2, VectorTile.cross]
  rw [← mul_sum, ← sum_div]
  have e : ∑ i, (lam (σ i) - lam i) * (sin (φ i) + sin (φ (σ i))) =
      -∑ i, (lam i * sin (φ (σ i)) - sin (φ i) * lam (σ i)) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib]
    have : ∀ i, (lam (σ i) - lam i) * (sin (φ i) + sin (φ (σ i))) +
        (lam i * sin (φ (σ i)) - sin (φ i) * lam (σ i)) =
          lam (σ i) * sin (φ (σ i)) - lam i * sin (φ i) := fun i => by ring
    simp only [this, sum_sub_distrib, h, sub_self]
  rw [e]; ring

end Ring

/-- **An eighth of the sphere, `π / 2 · R²`, counts half**: corners at `(0, 0)`, `(0, 90° E)` and the
pole. The area inside is `Spherical.surfaceAreaMeasure_octant_girard`. -/
theorem lonLatRingArea_octant (R : ℝ) :
    |lonLatRingArea (finRotate 3) R ![0, π / 2, 0] ![0, 0, π / 2]| = π / 2 * R ^ 2 / 2 := by
  have : lonLatRingArea (finRotate 3) R ![0, π / 2, 0] ![0, 0, π / 2] = -(π / 2 * R ^ 2 / 2) := by
    rw [lonLatRingArea_eq_area2]
    simp [VectorTile.area2, VectorTile.cross, Fin.sum_univ_succ, finRotate_apply]
    ring
  rw [this, abs_neg, abs_of_nonneg (by positivity)]

/-- With the pole written once for each meridian, the sides are straight on the map and the area is
right. -/
theorem lonLatRingArea_octant_two_poles (R : ℝ) :
    |lonLatRingArea (finRotate 4) R ![0, π / 2, π / 2, 0] ![0, 0, π / 2, π / 2]| = π / 2 * R ^ 2 := by
  have : lonLatRingArea (finRotate 4) R ![0, π / 2, π / 2, 0] ![0, 0, π / 2, π / 2] =
      -(π / 2 * R ^ 2) := by
    rw [lonLatRingArea_eq_area2]
    simp [VectorTile.area2, VectorTile.cross, Fin.sum_univ_succ, finRotate_apply]
    ring
  rw [this, abs_neg, abs_of_nonneg (by positivity)]

end Geodesy.Projection
