import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The HEALPix projection

HEALPix (Górski et al. 2005) divides the sphere into `12 N²` pixels of equal
area. Calabretta and Roukema (2007) described it as a map projection: a point
of the unit sphere with longitude `λ` and `z = sin φ` (`φ` the latitude) goes
to the plane point `(x, y)` given by

* in the equatorial zone `|z| ≤ 2/3`: `x = λ`, `y = 3π/8 · z`
  (Lambert's cylindrical equal-area projection, scaled);
* in the polar zones `2/3 < |z| < 1`: with `σ = √(3 (1 - |z|))` and `c` the
  middle longitude of the quarter `[kπ/2, (k+1)π/2)` containing `λ`,
  `x = c + (λ - c) σ`, `y = ± π/4 · (2 - σ)` (Collignon's projection on each
  quarter).

This file defines the projection on the open cylinder `|z| < 1` (the sphere
without its poles, unrolled in longitude), its inverse, and its image.

* `seam_x`, `seam_y`: on the circles `|z| = 2/3` the polar formulas give the
  equatorial values (`σ = 1`), so the two zones meet without a gap.
* `inv_proj`: `inv` undoes `proj` on the cylinder, so `proj` is injective
  there (`injOn_proj`).
* `proj_inv`, `inv_mem_cyl`: `proj` undoes `inv` on the staircase `Stair`
  (the band `|y| ≤ π/4` with a triangle on each quarter above and below it).
* `image_proj`: the image of the cylinder is exactly `Stair`.
* `proj_add_period`: moving `2π` east moves the image `2π` along `x`;
  `proj_neg_z`: the projection is symmetric between the hemispheres.
-/

namespace Geodesy.HEALPix

open Real

noncomputable section

/-! ### Definitions -/

/-- `σ(z) = √(3 (1 - |z|))`, which is `1` on the circles `|z| = 2/3` and `0`
at the poles. -/
def sigma (z : ℝ) : ℝ := √(3 * (1 - |z|))

/-- The quarter `[kπ/2, (k+1)π/2)` of longitudes containing `t`. -/
def facet (t : ℝ) : ℤ := ⌊t / (π / 2)⌋

/-- The middle longitude of the quarter `k`. -/
def center (k : ℤ) : ℝ := (k + 1 / 2) * (π / 2)

/-- The `x` coordinate of the HEALPix projection. -/
def projX (lam z : ℝ) : ℝ :=
  if |z| ≤ 2 / 3 then lam else center (facet lam) + (lam - center (facet lam)) * sigma z

/-- The `y` coordinate of the HEALPix projection. -/
def projY (z : ℝ) : ℝ :=
  if |z| ≤ 2 / 3 then 3 * π / 8 * z
  else if 0 < z then π / 4 * (2 - sigma z) else -(π / 4 * (2 - sigma z))

/-- The HEALPix projection of the point with longitude `p 0` and `z = p 1`. -/
def proj (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![projX (p 0) (p 1), projY (p 1)]

/-- The open cylinder `|z| < 1`: the sphere without its poles, unrolled. -/
def Cyl : Set (Fin 2 → ℝ) := {p | |p 1| < 1}

/-- `τ(y) = 2 - 4|y|/π`, which recovers `σ` from `y` in the polar zones. -/
def tau (y : ℝ) : ℝ := 2 - 4 * |y| / π

/-- The `z` of the points with image height `y`. -/
def zOfY (y : ℝ) : ℝ :=
  if |y| ≤ π / 4 then 8 * y / (3 * π)
  else if 0 < y then 1 - tau y ^ 2 / 3 else tau y ^ 2 / 3 - 1

/-- The longitude of the point with image `(x, y)`. -/
def lamOf (x y : ℝ) : ℝ :=
  if |y| ≤ π / 4 then x else center (facet x) + (x - center (facet x)) / tau y

/-- The inverse of the HEALPix projection. -/
def inv (q : Fin 2 → ℝ) : Fin 2 → ℝ := ![lamOf (q 0) (q 1), zOfY (q 1)]

/-- The image of the projection: the band `|y| ≤ π/4`, and above and below it
on each quarter the triangle `|y| < π/2`, `-(π/2 - |y|) ≤ x - c < π/2 - |y|`. -/
def Stair : Set (Fin 2 → ℝ) :=
  {q | |q 1| ≤ π / 4 ∨ (|q 1| < π / 2 ∧ -(π / 2 - |q 1|) ≤ q 0 - center (facet (q 0)) ∧
    q 0 - center (facet (q 0)) < π / 2 - |q 1|)}

/-! ### Quarters -/

theorem facet_spec (t : ℝ) :
    (facet t : ℝ) * (π / 2) ≤ t ∧ t < (facet t + 1) * (π / 2) := by
  have hp : 0 < π / 2 := by positivity
  constructor
  · have := Int.floor_le (t / (π / 2))
    rw [le_div_iff₀ hp] at this
    exact this
  · have := Int.lt_floor_add_one (t / (π / 2))
    rw [div_lt_iff₀ hp] at this
    exact this

theorem facet_eq_of {t : ℝ} {k : ℤ} (h1 : (k : ℝ) * (π / 2) ≤ t) (h2 : t < (k + 1) * (π / 2)) :
    facet t = k := by
  have hp : 0 < π / 2 := by positivity
  rw [facet, Int.floor_eq_iff]
  exact ⟨by rw [le_div_iff₀ hp]; exact h1, by rw [div_lt_iff₀ hp]; exact h2⟩

theorem sub_center_mem (t : ℝ) :
    -(π / 4) ≤ t - center (facet t) ∧ t - center (facet t) < π / 4 := by
  obtain ⟨h1, h2⟩ := facet_spec t
  unfold center
  constructor <;> nlinarith [pi_pos]

theorem facet_add_two_pi (t : ℝ) : facet (t + 2 * π) = facet t + 4 := by
  unfold facet
  rw [show (t + 2 * π) / (π / 2) = t / (π / 2) + ((4 : ℤ) : ℝ) by
    push_cast; field_simp; ring]
  exact Int.floor_add_intCast _ _

theorem center_add_four (k : ℤ) : center (k + 4) = center k + 2 * π := by
  unfold center; push_cast; ring

/-! ### `σ` and `τ` -/

theorem sigma_sq {z : ℝ} (hz : |z| < 1) : sigma z ^ 2 = 3 * (1 - |z|) := by
  unfold sigma
  rw [sq_sqrt (by linarith)]

theorem sigma_pos {z : ℝ} (hz : |z| < 1) : 0 < sigma z := by
  unfold sigma
  exact sqrt_pos.2 (by linarith)

theorem sigma_lt_one {z : ℝ} (hz : 2 / 3 < |z|) : sigma z < 1 := by
  unfold sigma
  rw [sqrt_lt' one_pos]
  linarith

theorem sigma_neg (z : ℝ) : sigma (-z) = sigma z := by
  simp [sigma, abs_neg]

/-! ### The seam between the zones -/

/-- On the circles `|z| = 2/3`, `σ = 1`. -/
theorem sigma_seam {z : ℝ} (hz : |z| = 2 / 3) : sigma z = 1 := by
  unfold sigma
  rw [hz]
  norm_num

/-- On the circles `|z| = 2/3` the polar formula for `x` gives `λ`, the
equatorial value. -/
theorem seam_x (lam : ℝ) {z : ℝ} (hz : |z| = 2 / 3) :
    center (facet lam) + (lam - center (facet lam)) * sigma z = projX lam z := by
  rw [sigma_seam hz, projX, ite_eq_left hz.le]
  ring

/-- On the circles `|z| = 2/3` the polar formula for `y` gives the equatorial
value `± π/4`. -/
theorem seam_y {z : ℝ} (hz : |z| = 2 / 3) :
    (if 0 < z then π / 4 * (2 - sigma z) else -(π / 4 * (2 - sigma z))) = projY z := by
  rw [sigma_seam hz, projY, ite_eq_left hz.le]
  rcases abs_cases z with ⟨h, h0⟩ | ⟨h, h0⟩
  · rw [ite_eq_left (by linarith)]; rw [h] at hz; rw [hz]; ring
  · rw [ite_eq_right (by linarith)]; have : z = -(2 / 3) := by linarith
    rw [this]; ring

/-! ### The height `y` -/

theorem projY_eq {z : ℝ} (hz : |z| ≤ 2 / 3) : projY z = 3 * π / 8 * z := by
  rw [projY, ite_eq_left hz]

theorem abs_projY_eq {z : ℝ} (hz : |z| ≤ 2 / 3) : |projY z| = 3 * π / 8 * |z| := by
  rw [projY_eq hz, abs_mul, abs_of_pos (by positivity)]

theorem abs_projY_polar {z : ℝ} (h1 : 2 / 3 < |z|) (h2 : |z| < 1) :
    |projY z| = π / 4 * (2 - sigma z) := by
  have hs := sigma_lt_one h1
  have hpos : 0 < π / 4 * (2 - sigma z) := by
    have := pi_pos; apply mul_pos <;> linarith
  rw [projY, ite_eq_right (by linarith)]
  split_ifs
  · exact abs_of_pos hpos
  · rw [abs_neg, abs_of_pos hpos]

theorem tau_projY {z : ℝ} (h1 : 2 / 3 < |z|) (h2 : |z| < 1) : tau (projY z) = sigma z := by
  rw [tau, abs_projY_polar h1 h2]
  field_simp
  ring

theorem projY_pos_iff {z : ℝ} (h1 : 2 / 3 < |z|) : 0 < projY z ↔ 0 < z := by
  have hs : sigma z < 2 := by
    have := sigma_lt_one h1; linarith
  have hpos : 0 < π / 4 * (2 - sigma z) := by
    have := pi_pos; apply mul_pos <;> linarith
  rw [projY, ite_eq_right (by linarith)]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => hpos⟩
  · exact ⟨fun h' => by linarith, fun h' => absurd h' h⟩

theorem zOfY_projY {z : ℝ} (hz : |z| < 1) : zOfY (projY z) = z := by
  rcases le_or_gt |z| (2 / 3) with he | hp
  · have hy : |projY z| ≤ π / 4 := by
      rw [abs_projY_eq he]; nlinarith [pi_pos]
    rw [zOfY, ite_eq_left hy, projY_eq he]
    field_simp
  · have hy : ¬ |projY z| ≤ π / 4 := by
      rw [abs_projY_polar hp hz]
      have := sigma_lt_one hp
      nlinarith [pi_pos]
    rw [zOfY, ite_eq_right hy, tau_projY hp hz, sigma_sq hz]
    by_cases h0 : 0 < z
    · rw [ite_eq_left ((projY_pos_iff hp).2 h0), abs_of_pos h0]; ring
    · rw [ite_eq_right (fun h => h0 ((projY_pos_iff hp).1 h)), abs_of_nonpos (not_lt.1 h0)]; ring

/-! ### The longitude -/

theorem projX_eq {lam z : ℝ} (hz : |z| ≤ 2 / 3) : projX lam z = lam := by
  rw [projX, ite_eq_left hz]

theorem projX_polar {lam z : ℝ} (hz : ¬ |z| ≤ 2 / 3) :
    projX lam z = center (facet lam) + (lam - center (facet lam)) * sigma z := by
  rw [projX, ite_eq_right hz]

theorem facet_projX {lam z : ℝ} (h1 : 2 / 3 < |z|) (h2 : |z| < 1) :
    facet (projX lam z) = facet lam := by
  rw [projX_polar (by linarith)]
  have hs1 := sigma_lt_one h1
  have hs0 := sigma_pos h2
  obtain ⟨c1, c2⟩ := sub_center_mem lam
  have hp := pi_pos
  have e1 : -(π / 4) < (lam - center (facet lam)) * sigma z := by
    nlinarith [mul_le_mul_of_nonneg_right c1 hs0.le]
  have e2 : (lam - center (facet lam)) * sigma z < π / 4 := by
    nlinarith [mul_lt_mul_of_pos_right c2 hs0]
  have hc : center (facet lam) = facet lam * (π / 2) + π / 4 := by unfold center; ring
  apply facet_eq_of
  · linarith
  · linarith

theorem lamOf_proj {lam z : ℝ} (hz : |z| < 1) : lamOf (projX lam z) (projY z) = lam := by
  rcases le_or_gt |z| (2 / 3) with he | hp
  · have hy : |projY z| ≤ π / 4 := by
      rw [abs_projY_eq he]; nlinarith [pi_pos]
    rw [lamOf, ite_eq_left hy, projX_eq he]
  · have hy : ¬ |projY z| ≤ π / 4 := by
      rw [abs_projY_polar hp hz]
      have := sigma_lt_one hp
      nlinarith [pi_pos]
    rw [lamOf, ite_eq_right hy, facet_projX hp hz, tau_projY hp hz, projX_polar (by linarith)]
    have := (sigma_pos hz).ne'
    field_simp
    ring

/-! ### The inverse on the cylinder -/

theorem inv_proj {p : Fin 2 → ℝ} (hp : p ∈ Cyl) : inv (proj p) = p := by
  funext i
  fin_cases i
  · simp [inv, proj, lamOf_proj (show |p 1| < 1 from hp)]
  · simp [inv, proj, zOfY_projY (show |p 1| < 1 from hp)]

theorem injOn_proj : Set.InjOn proj Cyl := by
  intro p hp q hq h
  rw [← inv_proj hp, ← inv_proj hq, h]

/-! ### The image -/

theorem proj_mem_stair {p : Fin 2 → ℝ} (hp : p ∈ Cyl) : proj p ∈ Stair := by
  have hz : |p 1| < 1 := hp
  show |projY (p 1)| ≤ π / 4 ∨ (|projY (p 1)| < π / 2 ∧
    -(π / 2 - |projY (p 1)|) ≤ projX (p 0) (p 1) - center (facet (projX (p 0) (p 1))) ∧
    projX (p 0) (p 1) - center (facet (projX (p 0) (p 1))) < π / 2 - |projY (p 1)|)
  rcases le_or_gt |p 1| (2 / 3) with he | hpol
  · left; rw [abs_projY_eq he]; nlinarith [pi_pos]
  · right
    have hs1 := sigma_lt_one hpol
    have hs0 := sigma_pos hz
    obtain ⟨c1, c2⟩ := sub_center_mem (p 0)
    rw [abs_projY_polar hpol hz, facet_projX hpol hz, projX_polar (by linarith)]
    have hp := pi_pos
    refine ⟨by nlinarith, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right c1 hs0.le]
    · nlinarith [mul_lt_mul_of_pos_right c2 hs0]

/-- Facts about `τ` in the polar part of the staircase. -/
theorem tau_bounds {y : ℝ} (h1 : π / 4 < |y|) (h2 : |y| < π / 2) : 0 < tau y ∧ tau y < 1 := by
  unfold tau
  have hp := pi_pos
  constructor
  · rw [sub_pos, div_lt_iff₀ hp]; linarith
  · have : 1 < 4 * |y| / π := by rw [lt_div_iff₀ hp]; linarith
    linarith

theorem abs_zOfY_polar {y : ℝ} (h1 : π / 4 < |y|) (h2 : |y| < π / 2) :
    |zOfY y| = 1 - tau y ^ 2 / 3 := by
  obtain ⟨t0, t1⟩ := tau_bounds h1 h2
  have hpos : 0 < 1 - tau y ^ 2 / 3 := by nlinarith
  rw [zOfY, ite_eq_right (by linarith)]
  split_ifs
  · exact abs_of_pos hpos
  · rw [show tau y ^ 2 / 3 - 1 = -(1 - tau y ^ 2 / 3) by ring, abs_neg, abs_of_pos hpos]

theorem inv_mem_cyl {q : Fin 2 → ℝ} (hq : q ∈ Stair) : inv q ∈ Cyl := by
  show |zOfY (q 1)| < 1
  rcases le_or_gt |q 1| (π / 4) with he | hpol
  · rw [zOfY, ite_eq_left he, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π)]
    rw [div_lt_one (by positivity)]
    have := pi_pos
    nlinarith [abs_nonneg (8 : ℝ), show |(8 : ℝ)| = 8 by norm_num]
  · rcases hq with h | ⟨h2, -, -⟩
    · exact absurd h (not_le.2 hpol)
    obtain ⟨t0, t1⟩ := tau_bounds hpol h2
    rw [abs_zOfY_polar hpol h2]
    nlinarith

theorem proj_inv {q : Fin 2 → ℝ} (hq : q ∈ Stair) : proj (inv q) = q := by
  set x := q 0
  set y := q 1
  have hp := pi_pos
  rcases le_or_gt |y| (π / 4) with he | hpol
  · have hz : zOfY y = 8 * y / (3 * π) := by rw [zOfY, ite_eq_left he]
    have hze : |zOfY y| ≤ 2 / 3 := by
      rw [hz, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π),
        div_le_iff₀ (by positivity)]
      norm_num
      nlinarith
    funext i
    fin_cases i
    · show projX (lamOf x y) (zOfY y) = x
      rw [projX_eq hze, lamOf, ite_eq_left he]
    · show projY (zOfY y) = y
      rw [projY_eq hze, hz]
      field_simp
  · obtain ⟨h2, hlo, hhi⟩ : |y| < π / 2 ∧ -(π / 2 - |y|) ≤ x - center (facet x) ∧
        x - center (facet x) < π / 2 - |y| := by
      rcases hq with h | h
      · exact absurd h (not_le.2 hpol)
      · exact h
    obtain ⟨t0, t1⟩ := tau_bounds hpol h2
    have hzabs := abs_zOfY_polar hpol h2
    have hzp : 2 / 3 < |zOfY y| := by rw [hzabs]; nlinarith
    have hz1 : |zOfY y| < 1 := by rw [hzabs]; nlinarith
    have hsig : sigma (zOfY y) = tau y := by
      unfold sigma
      rw [hzabs, show 3 * (1 - (1 - tau y ^ 2 / 3)) = tau y ^ 2 by ring, sqrt_sq t0.le]
    have hlam : lamOf x y = center (facet x) + (x - center (facet x)) / tau y := by
      rw [lamOf, ite_eq_right (not_le.2 hpol)]
    have hw : π / 2 - |y| = π / 4 * tau y := by unfold tau; field_simp; ring
    have hfac : facet (lamOf x y) = facet x := by
      rw [hlam]
      obtain ⟨f1, f2⟩ := facet_spec x
      rw [hw] at hlo hhi
      have e1 : -(π / 4) ≤ (x - center (facet x)) / tau y := by
        rw [le_div_iff₀ t0]; linarith
      have e2 : (x - center (facet x)) / tau y < π / 4 := by
        rw [div_lt_iff₀ t0]; linarith
      apply facet_eq_of
      · unfold center at e1 ⊢; linarith
      · unfold center at e2 ⊢; linarith
    funext i
    fin_cases i
    · show projX (lamOf x y) (zOfY y) = x
      rw [projX_polar (not_le.2 hzp), hfac, hsig, hlam]
      field_simp
      ring
    · show projY (zOfY y) = y
      rw [projY, ite_eq_right (not_le.2 hzp), hsig]
      have hw' : π / 4 * (2 - tau y) = |y| := by unfold tau; field_simp; ring
      by_cases hy0 : 0 < y
      · have : 0 < zOfY y := by
          rw [zOfY, ite_eq_right (not_le.2 hpol), ite_eq_left hy0]; nlinarith
        rw [ite_eq_left this, hw', abs_of_pos hy0]
      · have : ¬ 0 < zOfY y := by
          rw [zOfY, ite_eq_right (not_le.2 hpol), ite_eq_right hy0]; nlinarith
        rw [ite_eq_right this, hw', abs_of_nonpos (not_lt.1 hy0), neg_neg]

/-- **The image of the cylinder is the staircase.** -/
theorem image_proj : proj '' Cyl = Stair := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact proj_mem_stair hp
  · intro hq
    exact ⟨inv q, inv_mem_cyl hq, proj_inv hq⟩

/-! ### Symmetries -/

/-- Moving `2π` east moves the image `2π` along `x`. -/
theorem projX_add_two_pi (lam z : ℝ) : projX (lam + 2 * π) z = projX lam z + 2 * π := by
  unfold projX
  split_ifs
  · rfl
  · rw [facet_add_two_pi, center_add_four]; ring

/-- The projection is symmetric between the hemispheres. -/
theorem projY_neg (z : ℝ) : projY (-z) = -projY z := by
  unfold projY
  rw [abs_neg, sigma_neg]
  by_cases h1 : |z| ≤ 2 / 3
  · rw [ite_eq_left h1, ite_eq_left h1]; ring
  · rw [ite_eq_right h1, ite_eq_right h1]
    rcases lt_trichotomy z 0 with h | h | h
    · rw [ite_eq_left (by linarith : 0 < -z), ite_eq_right (by linarith : ¬ 0 < z)]; ring
    · rw [h] at h1; norm_num at h1
    · rw [ite_eq_right (by linarith : ¬ 0 < -z), ite_eq_left h]

theorem projX_neg (lam z : ℝ) : projX lam (-z) = projX lam z := by
  simp [projX, abs_neg, sigma_neg]

end

end Geodesy.HEALPix
