import LeanGeodesy.Spherical.ConvexPolygon
import LeanGeodesy.Spherical.CapAreaAll
import LeanGeodesy.Spherical.NinePointAudit

/-!
# A circle on the sphere drawn with `n` points

Programs draw a circle of angular radius `r` as the polygon with `n` vertices on it at equal distances, joined by
great circles.

* `closedCap_subset_regular`, `regular_subset_closedCap`: **the polygon contains the circle of radius `ρ` with
  `tan ρ = tan r · cos (π / n)` and lies in the circle of radius `r`** (`inradius`);
* `area_regular_bounds`: **so its area is between `2 π (1 - cos ρ)` and `2 π (1 - cos r)`.**

The radius is less than a quarter of a great circle and `n ≥ 3`. The circle lies around the pole; a rotation takes
it anywhere.
-/

namespace Geodesy.Spherical

open Real Set MeasureTheory

/-- The vertices. -/
noncomputable def regularVertex (r : ℝ) (n i : ℕ) : UnitSphere :=
  ⟨vec3 (sin r * cos (2 * π * i / n)) (sin r * sin (2 * π * i / n)) (cos r), by
    have h := norm_vec3_sq (sin r * cos (2 * π * i / n)) (sin r * sin (2 * π * i / n)) (cos r)
    have h1 : ‖vec3 (sin r * cos (2 * π * i / n)) (sin r * sin (2 * π * i / n)) (cos r)‖ ^ 2 = 1 := by
      rw [h]
      linear_combination sin r ^ 2 * sin_sq_add_cos_sq (2 * π * i / n) + sin_sq_add_cos_sq r
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1⟩

/-- The polygon: the vertices are `0, …, n - 1`. -/
noncomputable def regular (r : ℝ) (n : ℕ) : Set UnitSphere := polygonRegion (regularVertex r n) (n - 1)

/-- The radius of the inner circle. -/
noncomputable def inradius (r : ℝ) (n : ℕ) : ℝ := arctan (tan r * cos (π / n))

variable {r : ℝ} {n : ℕ}

/-- The condition of one side. -/
theorem tri_regular (hn : n ≠ 0) (i : ℕ) (x : E3) :
    tri (regularVertex r n i).1 (regularVertex r n (i + 1)).1 x = 2 * sin r * sin (π / n) *
      (sin r * cos (π / n) * x 2 -
        cos r * (x 0 * cos (2 * π * i / n + π / n) + x 1 * sin (2 * π * i / n + π / n))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e1 : 2 * π * i / n = (2 * π * i / n + π / n) - π / n := by ring
  have e2 : 2 * π * ((i + 1 : ℕ) : ℝ) / n = (2 * π * i / n + π / n) + π / n := by push_cast; field_simp; ring
  rw [tri_eq]
  simp only [regularVertex, vec3_0, vec3_1, vec3_2, e2]
  generalize hm : 2 * π * i / n + π / n = m at *
  rw [e1]
  simp only [cos_sub, sin_sub, cos_add, sin_add]
  linear_combination (2 * sin r ^ 2 * sin (π / n) * cos (π / n) * x 2) * sin_sq_add_cos_sq m

theorem regularVertex_self (hn : n ≠ 0) : regularVertex r n n = regularVertex r n 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  apply Subtype.ext
  simp [regularVertex, mul_div_cancel_right₀ _ hn']

/-- The points of the polygon. -/
theorem mem_regular (hn : 3 ≤ n) (hr : r ∈ Ioo 0 (π / 2)) (x : UnitSphere) :
    x ∈ regular r n ↔ ∀ i < n, cos r * (x.1 0 * cos (2 * π * i / n + π / n) + x.1 1 * sin (2 * π * i / n + π / n)) ≤
      sin r * cos (π / n) * x.1 2 := by
  have hn0 : n ≠ 0 := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < sin r := sin_pos_of_mem_Ioo ⟨hr.1, by linarith [hr.2, pi_pos]⟩
  have h2 : 0 < sin (π / n) := by
    refine sin_pos_of_mem_Ioo ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  have side : ∀ i, 0 ≤ tri (regularVertex r n i).1 (regularVertex r n (i + 1)).1 x.1 ↔
      cos r * (x.1 0 * cos (2 * π * i / n + π / n) + x.1 1 * sin (2 * π * i / n + π / n)) ≤
        sin r * cos (π / n) * x.1 2 := fun i => by
    rw [tri_regular hn0, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
  constructor
  · rintro ⟨h3, h4⟩ i hi
    rw [← side]
    rcases (by omega : i < n - 1 ∨ i = n - 1) with h | rfl
    · exact h3 i h
    · rwa [Nat.sub_add_cancel (by omega), regularVertex_self hn0]
  · intro h
    refine ⟨fun i hi => (side i).mpr (h i (by omega)), ?_⟩
    have h3 := (side (n - 1)).mpr (h (n - 1) (by omega))
    rwa [Nat.sub_add_cancel (by omega), regularVertex_self hn0] at h3

theorem mem_closedCap_north {a : ℝ} (ha : a ∈ Icc 0 π) (x : UnitSphere) : x ∈ closedCap northPole a ↔ cos a ≤ x.1 2 := by
  have hi : inner ℝ northPole.1 x.1 = x.1 2 := by
    simp [northPole, vec3, PiLp.inner_apply, Fin.sum_univ_three]
  have hz : |x.1 2| ≤ 1 := by
    rw [← hi]
    exact (abs_real_inner_le_norm _ _).trans (by rw [northPole.2, x.2, mul_one])
  change geoDist northPole x ≤ a ↔ _
  rw [geoDist_eq_arccos_inner, hi]
  constructor
  · intro h
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) ha.2 h
    rwa [cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2] at this
  · intro h
    have := antitone_arccos h
    rwa [arccos_cos ha.1 ha.2] at this

theorem coord_sq (x : UnitSphere) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.1
  rw [x.2, Fin.sum_univ_three] at h
  simpa using h.symm

theorem cos_pi_div_pos (hn : 3 ≤ n) : 0 < cos (π / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine cos_pos_of_mem_Ioo ⟨by have : 0 < π / n := by positivity
                                linarith [pi_pos], ?_⟩
  rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]

/-- **The polygon contains the inner circle.** -/
theorem closedCap_subset_regular (hn : 3 ≤ n) (hr : r ∈ Ioo 0 (π / 2)) :
    closedCap northPole (inradius r n) ⊆ regular r n := by
  intro x hx
  have hc := cos_pi_div_pos hn
  have h1 : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], hr.2⟩
  have h2 : 0 < sin r := sin_pos_of_mem_Ioo ⟨hr.1, by linarith [hr.2, pi_pos]⟩
  set t := tan r * cos (π / n) with ht
  have ht0 : 0 ≤ t := by rw [ht, tan_eq_sin_div_cos]; positivity
  have hin : inradius r n ∈ Icc 0 π :=
    ⟨arctan_nonneg.mpr ht0, by have := arctan_lt_pi_div_two t; rw [inradius]; linarith [pi_pos]⟩
  rw [mem_closedCap_north hin, inradius, cos_arctan, div_le_iff₀ (by positivity)] at hx
  have hq := sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity)
  have hz : 0 < x.1 2 := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (sqrt_nonneg (1 + t ^ 2))
    linarith
  have hx2 : 1 ≤ x.1 2 ^ 2 * (1 + t ^ 2) := by
    rw [← hq, ← mul_pow]; nlinarith
  have hc2 := coord_sq x
  rw [mem_regular hn hr]
  intro i _
  generalize 2 * π * i / n + π / n = m
  have h3 : (x.1 0 * cos m + x.1 1 * sin m) ≤ t * x.1 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : x.1 0 ^ 2 + x.1 1 ^ 2 - (x.1 0 * cos m + x.1 1 * sin m) ^ 2 = (x.1 0 * sin m - x.1 1 * cos m) ^ 2 := by
      linear_combination (-(x.1 0 ^ 2 + x.1 1 ^ 2)) * sin_sq_add_cos_sq m
    nlinarith [sq_nonneg (x.1 0 * sin m - x.1 1 * cos m)]
  calc cos r * (x.1 0 * cos m + x.1 1 * sin m) ≤ cos r * (t * x.1 2) := by gcongr
    _ = sin r * cos (π / n) * x.1 2 := by rw [ht, tan_eq_sin_div_cos]; field_simp

/-- In some sector the direction is at most `π / n` from the middle. -/
theorem exists_sector (hn : 3 ≤ n) (X Y : ℝ) :
    ∃ i < n, √(X ^ 2 + Y ^ 2) * cos (π / n) ≤ X * cos (2 * π * i / n + π / n) + Y * sin (2 * π * i / n + π / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨φ, hφ, hX, hY⟩ : ∃ φ ∈ Ico 0 (2 * π), X = √(X ^ 2 + Y ^ 2) * cos φ ∧ Y = √(X ^ 2 + Y ^ 2) * sin φ := by
    set z : ℂ := ⟨X, Y⟩
    have hz : ‖z‖ = √(X ^ 2 + Y ^ 2) := by rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
    have hx : X = √(X ^ 2 + Y ^ 2) * cos z.arg := by rw [← hz]; exact (Complex.norm_mul_cos_arg z).symm
    have hy : Y = √(X ^ 2 + Y ^ 2) * sin z.arg := by rw [← hz]; exact (Complex.norm_mul_sin_arg z).symm
    rcases le_or_gt 0 z.arg with h | h
    · exact ⟨z.arg, ⟨h, by linarith [Complex.arg_le_pi z, pi_pos]⟩, hx, hy⟩
    · refine ⟨z.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_, ?_⟩
      · rwa [cos_add_two_pi]
      · rwa [sin_add_two_pi]
  have hk : 0 ≤ φ * n / (2 * π) := by have := hφ.1; positivity
  refine ⟨⌊φ * n / (2 * π)⌋₊, ?_, ?_⟩
  · rw [Nat.floor_lt hk, div_lt_iff₀ (by positivity)]
    nlinarith [hφ.2]
  · have f1 := Nat.floor_le hk
    have f2 := Nat.lt_floor_add_one (φ * n / (2 * π))
    set i : ℝ := (⌊φ * n / (2 * π)⌋₊ : ℝ)
    rw [le_div_iff₀ (by positivity)] at f1
    rw [div_lt_iff₀ (by positivity)] at f2
    have g1 : 2 * π * i / n ≤ φ := by rw [div_le_iff₀ hn0]; linarith
    have g2 : φ ≤ 2 * π * i / n + 2 * (π / n) := by
      rw [show 2 * π * i / n + 2 * (π / n) = (i + 1) * (2 * π) / n by ring, le_div_iff₀ hn0]; exact f2.le
    have e : X * cos (2 * π * i / n + π / n) + Y * sin (2 * π * i / n + π / n) =
        √(X ^ 2 + Y ^ 2) * cos (φ - (2 * π * i / n + π / n)) := by
      rw [cos_sub]
      linear_combination cos (2 * π * i / n + π / n) * hX + sin (2 * π * i / n + π / n) * hY
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    rw [← cos_abs (φ - _)]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [div_le_iff₀ hn0]; nlinarith [pi_pos]

/-- **The polygon lies in the circle through its vertices.** -/
theorem regular_subset_closedCap (hn : 3 ≤ n) (hr : r ∈ Ioo 0 (π / 2)) : regular r n ⊆ closedCap northPole r := by
  intro x hx
  have hc := cos_pi_div_pos hn
  have h1 : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], hr.2⟩
  have h2 : 0 < sin r := sin_pos_of_mem_Ioo ⟨hr.1, by linarith [hr.2, pi_pos]⟩
  rw [mem_closedCap_north ⟨hr.1.le, by linarith [hr.2, pi_pos]⟩]
  obtain ⟨i, hi, hs⟩ := exists_sector hn (x.1 0) (x.1 1)
  have h3 := ((mem_regular hn hr x).mp hx i hi)
  have hq := sq_sqrt (show 0 ≤ x.1 0 ^ 2 + x.1 1 ^ 2 by positivity)
  set R := √(x.1 0 ^ 2 + x.1 1 ^ 2)
  have hR : 0 ≤ R := sqrt_nonneg _
  have h4 : cos r * R ≤ sin r * x.1 2 := by
    refine le_of_mul_le_mul_right ?_ hc
    nlinarith [mul_le_mul_of_nonneg_left hs h1.le]
  have hz : 0 ≤ x.1 2 := nonneg_of_mul_nonneg_right ((mul_nonneg h1.le hR).trans h4) h2
  have h5 : (cos r * R) ^ 2 ≤ (sin r * x.1 2) ^ 2 := by gcongr
  refine le_of_sq_le_sq ?_ hz
  have hc2 := coord_sq x
  have h6 : R ^ 2 = 1 - x.1 2 ^ 2 := by rw [hq]; linarith
  rw [mul_pow, mul_pow, h6] at h5
  nlinarith [sin_sq_add_cos_sq r]

/-- **The area of the polygon is between those of the two circles.** -/
theorem area_regular_bounds (hn : 3 ≤ n) (hr : r ∈ Ioo 0 (π / 2)) :
    ENNReal.ofReal (2 * π * (1 - cos (inradius r n))) ≤ surfaceAreaMeasure (regular r n) ∧
      surfaceAreaMeasure (regular r n) ≤ ENNReal.ofReal (2 * π * (1 - cos r)) := by
  have hc := cos_pi_div_pos hn
  have ht0 : 0 ≤ tan r * cos (π / n) := mul_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two hr.1.le hr.2.le) hc.le
  constructor
  · have h0 : 0 ≤ inradius r n := arctan_nonneg.mpr ht0
    have h1 : inradius r n ≤ π := by
      have := arctan_lt_pi_div_two (tan r * cos (π / n)); unfold inradius; linarith [pi_pos]
    rw [← surfaceAreaMeasure_closedCap_ennreal (c := northPole) h0 h1]
    exact measure_mono (closedCap_subset_regular hn hr)
  · rw [← surfaceAreaMeasure_closedCap_ennreal (c := northPole) hr.1.le (by linarith [hr.2, pi_pos])]
    exact measure_mono (regular_subset_closedCap hn hr)

end Geodesy.Spherical
