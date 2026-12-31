import LeanGeodesy.SphereEllipsoid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bessel's auxiliary sphere

Programs for geodesics on the ellipsoid (Vincenty, Karney) do not integrate the geodesic equation. They follow a
great circle on a sphere and correct the length and the longitude by two integrals. This file proves that the
result is a geodesic.

The great circle crosses the equator with the azimuth `α₀`; put `c = cos α₀`, `s = sin α₀`. After the arc `σ` its
latitude `β` has `sin β = c sin σ`. On the ellipsoid take the point of *parametric* latitude `β` and longitude

  `λ (σ) = ∫₀^σ s w / (a cos² β)`,  with  `w = √(a² sin² β + b² cos² β)`.

* `auxPoint_mem`: the curve lies on the ellipsoid.
* `hasDerivAt_auxPoint`: its velocity is `w` times the unit vector `auxTangent`, so its length is `∫ w`.
* `auxTangent_deriv_normal`: **the unit tangent turns only along the normal of the ellipsoid: the curve is a
  geodesic.**
* `clairaut_aux`: the distance from the axis times the sine of the azimuth is the constant `a sin α₀`.
* `auxSpeed_eq`: `w = b √(1 + k² sin² σ)` with `k² = e'² cos² α₀`, the integrand in the literature.

Meridians, `s = 0`, are left out: their longitude jumps at the poles. That the curve is a shortest one up to the
antipodal region, and the convergence of the iterations of the programs, are not proved here.
-/

namespace Geodesy.AuxiliarySphere

open Real Geodesy.SphereEllipsoid

variable (E : ReferenceEllipsoid) (c s : ℝ)

/-- `sin β`. -/
noncomputable def auxSin (σ : ℝ) : ℝ := c * sin σ

/-- `cos β`. -/
noncomputable def auxCos (σ : ℝ) : ℝ := √(1 - auxSin c σ ^ 2)

/-- The speed `w = √(a² sin² β + b² cos² β)`. -/
noncomputable def auxSpeed (σ : ℝ) : ℝ := √(E.a ^ 2 * auxSin c σ ^ 2 + E.b ^ 2 * auxCos c σ ^ 2)

/-- The longitude on the ellipsoid. -/
noncomputable def auxLon (σ : ℝ) : ℝ := ∫ t in (0 : ℝ)..σ, s * auxSpeed E c t / (E.a * auxCos c t ^ 2)

/-- The point on the ellipsoid. -/
noncomputable def auxPoint (σ : ℝ) : E3 :=
  vec3 (E.a * auxCos c σ * cos (auxLon E c s σ)) (E.a * auxCos c σ * sin (auxLon E c s σ)) (E.b * auxSin c σ)

/-- The unit tangent. -/
noncomputable def auxTangent (σ : ℝ) : E3 :=
  vec3
    (-(E.a * auxSin c σ * (c * cos σ)) / (auxCos c σ * auxSpeed E c σ) * cos (auxLon E c s σ) -
      s / auxCos c σ * sin (auxLon E c s σ))
    (-(E.a * auxSin c σ * (c * cos σ)) / (auxCos c σ * auxSpeed E c σ) * sin (auxLon E c s σ) +
      s / auxCos c σ * cos (auxLon E c s σ))
    (E.b * (c * cos σ) / auxSpeed E c σ)

/-- The outward normal, half the gradient of the equation of the ellipsoid. -/
noncomputable def ellipsoidNormal (x : E3) : E3 := vec3 (x 0 / E.a ^ 2) (x 1 / E.a ^ 2) (x 2 / E.b ^ 2)

variable {c s} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
include hcs hs

omit E in
theorem auxCos_sq (σ : ℝ) : auxCos c σ ^ 2 = 1 - auxSin c σ ^ 2 ∧ 0 < auxCos c σ := by
  have h : 0 < 1 - auxSin c σ ^ 2 := by
    have := sq_pos_of_ne_zero hs
    have h2 := sin_sq_le_one σ
    rw [auxSin, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c)]
  exact ⟨sq_sqrt h.le, sqrt_pos.mpr h⟩

theorem auxSpeed_sq (σ : ℝ) :
    auxSpeed E c σ ^ 2 = E.a ^ 2 * auxSin c σ ^ 2 + E.b ^ 2 * auxCos c σ ^ 2 ∧ 0 < auxSpeed E c σ := by
  have hb := E.b_pos
  have hC := (auxCos_sq hcs hs σ).2
  have h : 0 < E.a ^ 2 * auxSin c σ ^ 2 + E.b ^ 2 * auxCos c σ ^ 2 := by positivity
  exact ⟨sq_sqrt h.le, sqrt_pos.mpr h⟩

/-- The curve lies on the ellipsoid. -/
theorem auxPoint_mem (σ : ℝ) : auxPoint E c s σ ∈ E.toSet := by
  have ha := E.a_pos
  have hb := E.b_pos
  change ((auxPoint E c s σ) 0 ^ 2 + (auxPoint E c s σ) 1 ^ 2) / E.a ^ 2 + (auxPoint E c s σ) 2 ^ 2 / E.b ^ 2 = 1
  simp only [auxPoint, vec3_0, vec3_1, vec3_2]
  have h1 := (auxCos_sq hcs hs σ).1
  have h2 := sin_sq_add_cos_sq (auxLon E c s σ)
  field_simp
  linear_combination auxCos c σ ^ 2 * h2 + h1

/-- **The integrand of the literature.** -/
theorem auxSpeed_eq (σ : ℝ) : auxSpeed E c σ = E.b * √(1 + E.ep2 * c ^ 2 * sin σ ^ 2) := by
  have hb := E.b_pos
  rw [auxSpeed, (auxCos_sq hcs hs σ).1, E.ep2_eq, ← sqrt_sq hb.le, ← sqrt_mul (sq_nonneg _), sqrt_sq hb.le]
  congr 1
  rw [auxSin]; field_simp; ring

omit hcs hs E in
theorem hasDerivAt_auxSin (σ : ℝ) : HasDerivAt (auxSin c) (c * cos σ) σ := (hasDerivAt_sin σ).const_mul c

omit E in
theorem hasDerivAt_auxCos (σ : ℝ) :
    HasDerivAt (auxCos c) (-(auxSin c σ * (c * cos σ)) / auxCos c σ) σ := by
  obtain ⟨h1, h2⟩ := auxCos_sq hcs hs σ
  have h := (((hasDerivAt_auxSin (c := c) σ).pow 2).const_sub 1).sqrt (by
    have := sq_pos_of_pos h2; rw [h1] at this; exact this.ne')
  refine h.congr_deriv ?_
  change _ / (2 * auxCos c σ) = _
  field_simp
  push_cast
  ring

theorem hasDerivAt_auxSpeed (σ : ℝ) :
    HasDerivAt (auxSpeed E c) ((E.a ^ 2 - E.b ^ 2) * auxSin c σ * (c * cos σ) / auxSpeed E c σ) σ := by
  obtain ⟨h1, h2⟩ := auxSpeed_sq E hcs hs σ
  have hC := (auxCos_sq hcs hs σ).2
  have h := ((((hasDerivAt_auxSin (c := c) σ).pow 2).const_mul (E.a ^ 2)).add
    (((hasDerivAt_auxCos hcs hs σ).pow 2).const_mul (E.b ^ 2))).sqrt (by
      have := sq_pos_of_pos h2; rw [h1] at this; exact this.ne')
  refine h.congr_deriv ?_
  change _ / (2 * auxSpeed E c σ) = _
  field_simp
  push_cast
  ring

theorem hasDerivAt_auxLon (σ : ℝ) :
    HasDerivAt (auxLon E c s) (s * auxSpeed E c σ / (E.a * auxCos c σ ^ 2)) σ := by
  have hcont : Continuous fun t => s * auxSpeed E c t / (E.a * auxCos c t ^ 2) := by
    have h1 : Continuous (auxSpeed E c) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_auxSpeed E hcs hs t).continuousAt
    have h2 : Continuous (auxCos c) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_auxCos hcs hs t).continuousAt
    exact (continuous_const.mul h1).div (continuous_const.mul (h2.pow 2)) fun t =>
      mul_ne_zero E.a_pos.ne' (pow_ne_zero 2 (auxCos_sq hcs hs t).2.ne')
  exact (hcont.integral_hasStrictDerivAt 0 σ).hasDerivAt

/-- **The velocity is `w` times the unit tangent.** -/
theorem hasDerivAt_auxPoint (σ : ℝ) :
    HasDerivAt (auxPoint E c s) (auxSpeed E c σ • auxTangent E c s σ) σ := by
  have ha := E.a_pos
  have hC := (auxCos_sq hcs hs σ).2
  have hw := (auxSpeed_sq E hcs hs σ).2
  have dC := (hasDerivAt_auxCos hcs hs σ).const_mul E.a
  have dL := hasDerivAt_auxLon E hcs hs σ
  have h := hasDerivAt_vec3 (dC.mul dL.cos) (dC.mul dL.sin) ((hasDerivAt_auxSin (c := c) σ).const_mul E.b)
  refine h.congr_deriv ?_
  rw [auxTangent, vec3_smul]
  refine vec3_congr ?_ ?_ ?_
  · field_simp; ring
  · field_simp
  · field_simp

theorem norm_auxTangent (σ : ℝ) : ‖auxTangent E c s σ‖ = 1 := by
  have ha := E.a_pos
  obtain ⟨hC2, hC⟩ := auxCos_sq hcs hs σ
  obtain ⟨hw2, hw⟩ := auxSpeed_sq E hcs hs σ
  have h : ‖auxTangent E c s σ‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [auxTangent, vec3_0, vec3_1, vec3_2]
    have h2 := sin_sq_add_cos_sq (auxLon E c s σ)
    have h3 : c ^ 2 * cos σ ^ 2 = auxCos c σ ^ 2 - s ^ 2 := by
      rw [hC2, auxSin]; nlinarith [sin_sq_add_cos_sq σ]
    set L := auxLon E c s σ
    set C := auxCos c σ
    set w := auxSpeed E c σ
    set S := auxSin c σ
    have e : (-(E.a * S * (c * cos σ)) / (C * w) * cos L - s / C * sin L) ^ 2 +
        (-(E.a * S * (c * cos σ)) / (C * w) * sin L + s / C * cos L) ^ 2 + (E.b * (c * cos σ) / w) ^ 2 =
        (E.a ^ 2 * S ^ 2 * (c ^ 2 * cos σ ^ 2) + s ^ 2 * w ^ 2 + E.b ^ 2 * (c ^ 2 * cos σ ^ 2) * C ^ 2) /
          (C ^ 2 * w ^ 2) := by
      field_simp
      linear_combination (E.a ^ 2 * S ^ 2 * c ^ 2 * cos σ ^ 2 + s ^ 2 * w ^ 2) * h2
    rw [e, div_eq_one_iff_eq (by positivity), h3]
    linear_combination -(C ^ 2 - s ^ 2) * hw2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- **Clairaut's relation**: distance from the axis times the eastward part of the unit tangent. -/
theorem clairaut_aux (σ : ℝ) :
    E.a * auxCos c σ * (-sin (auxLon E c s σ) * auxTangent E c s σ 0 +
      cos (auxLon E c s σ) * auxTangent E c s σ 1) = E.a * s := by
  have hC := (auxCos_sq hcs hs σ).2
  have hw := (auxSpeed_sq E hcs hs σ).2
  simp only [auxTangent, vec3_0, vec3_1]
  have h2 := sin_sq_add_cos_sq (auxLon E c s σ)
  field_simp
  linear_combination E.a * s * auxSpeed E c σ * h2

omit E hcs hs in
/-- The identity behind the turning of the unit tangent. -/
theorem turning_identity {a b C w S x s : ℝ} (ha : a ≠ 0) (hC : C ≠ 0) (hw : w ≠ 0) (hS2 : S ^ 2 = 1 - C ^ 2)
    (hx2 : x ^ 2 = C ^ 2 - s ^ 2) (hw2 : w ^ 2 = a ^ 2 * (1 - C ^ 2) + b ^ 2 * C ^ 2) :
    -a * ((x ^ 2 - S ^ 2) / (C * w) + S ^ 2 * x ^ 2 / (C ^ 3 * w) -
        (a ^ 2 - b ^ 2) * S ^ 2 * x ^ 2 / (C * w ^ 3)) =
      s ^ 2 * w / (a * C ^ 3) - b ^ 2 * (a ^ 2 - (a ^ 2 - b ^ 2) * s ^ 2) / w ^ 3 * (C / a) := by
  have hpoly : a ^ 2 * ((x ^ 2 - S ^ 2) * C ^ 2 * w ^ 2 + S ^ 2 * x ^ 2 * w ^ 2 -
      (a ^ 2 - b ^ 2) * S ^ 2 * x ^ 2 * C ^ 2) =
      -(s ^ 2 * (w ^ 2) ^ 2) + b ^ 2 * (a ^ 2 - (a ^ 2 - b ^ 2) * s ^ 2) * C ^ 4 := by
    rw [hw2, hx2, hS2]; ring
  have e1 : -a * ((x ^ 2 - S ^ 2) / (C * w) + S ^ 2 * x ^ 2 / (C ^ 3 * w) -
      (a ^ 2 - b ^ 2) * S ^ 2 * x ^ 2 / (C * w ^ 3)) =
      -(a ^ 2 * ((x ^ 2 - S ^ 2) * C ^ 2 * w ^ 2 + S ^ 2 * x ^ 2 * w ^ 2 -
        (a ^ 2 - b ^ 2) * S ^ 2 * x ^ 2 * C ^ 2)) / (a * C ^ 3 * w ^ 3) := by
    field_simp
  rw [e1, hpoly]
  field_simp
  ring

/-- **The curve is a geodesic**: its unit tangent turns only along the normal of the ellipsoid. -/
theorem auxTangent_deriv_normal (σ : ℝ) :
    HasDerivAt (auxTangent E c s)
      (-(E.b ^ 2 * (E.a ^ 2 - (E.a ^ 2 - E.b ^ 2) * s ^ 2) / auxSpeed E c σ ^ 3) •
        ellipsoidNormal E (auxPoint E c s σ)) σ := by
  have ha := E.a_pos
  have hb := E.b_pos
  obtain ⟨hC2, hC⟩ := auxCos_sq hcs hs σ
  obtain ⟨hw2, hw⟩ := auxSpeed_sq E hcs hs σ
  have dS := hasDerivAt_auxSin (c := c) σ
  have dC := hasDerivAt_auxCos hcs hs σ
  have dw := hasDerivAt_auxSpeed E hcs hs σ
  have dL := hasDerivAt_auxLon E hcs hs σ
  have dc : HasDerivAt (fun t => c * cos t) (-auxSin c σ) σ :=
    ((hasDerivAt_cos σ).const_mul c).congr_deriv (by rw [auxSin]; ring)
  have hS2 : auxSin c σ ^ 2 = 1 - auxCos c σ ^ 2 := by linarith
  have hx2 : (c * cos σ) ^ 2 = auxCos c σ ^ 2 - s ^ 2 := by
    rw [hC2, auxSin]; nlinarith [sin_sq_add_cos_sq σ]
  have hw2' : auxSpeed E c σ ^ 2 = E.a ^ 2 * (1 - auxCos c σ ^ 2) + E.b ^ 2 * auxCos c σ ^ 2 := by
    rw [hw2, hS2]
  have hid := turning_identity ha.ne' hC.ne' hw.ne' hS2 hx2 hw2'
  have dA : HasDerivAt (fun t => -(E.a * auxSin c t * (c * cos t)) / (auxCos c t * auxSpeed E c t))
      (s ^ 2 * auxSpeed E c σ / (E.a * auxCos c σ ^ 3) -
        E.b ^ 2 * (E.a ^ 2 - (E.a ^ 2 - E.b ^ 2) * s ^ 2) / auxSpeed E c σ ^ 3 * (auxCos c σ / E.a)) σ := by
    refine ((((dS.const_mul E.a).mul dc).neg).div (dC.mul dw) (mul_ne_zero hC.ne' hw.ne')).congr_deriv ?_
    rw [← hid]
    simp only [Pi.mul_apply, Pi.neg_apply]
    generalize c * cos σ = x
    field_simp
    ring
  have dB : HasDerivAt (fun t => s / auxCos c t) (s * auxSin c σ * (c * cos σ) / auxCos c σ ^ 3) σ := by
    refine ((hasDerivAt_const σ s).div dC hC.ne').congr_deriv ?_
    field_simp
    ring
  have dz : HasDerivAt (fun t => E.b * (c * cos t) / auxSpeed E c t)
      (-(E.b ^ 2 * (E.a ^ 2 - (E.a ^ 2 - E.b ^ 2) * s ^ 2) / auxSpeed E c σ ^ 3) * (auxSin c σ / E.b)) σ := by
    refine ((dc.const_mul E.b).div dw hw.ne').congr_deriv ?_
    have h1 : auxSpeed E c σ ^ 2 + (E.a ^ 2 - E.b ^ 2) * (c * cos σ) ^ 2 =
        E.a ^ 2 - (E.a ^ 2 - E.b ^ 2) * s ^ 2 := by rw [hw2', hx2]; ring
    rw [← h1]
    generalize c * cos σ = x
    field_simp
    ring
  have h := hasDerivAt_vec3 ((dA.mul dL.cos).sub (dB.mul dL.sin)) ((dA.mul dL.sin).add (dB.mul dL.cos)) dz
  refine h.congr_deriv ?_
  rw [ellipsoidNormal, vec3_smul]
  simp only [auxPoint, vec3_0, vec3_1, vec3_2]
  refine vec3_congr ?_ ?_ ?_
  · field_simp; ring
  · field_simp; ring
  · field_simp

end Geodesy.AuxiliarySphere
