import LeanGeodesy.SphereEllipsoid
import LeanGeodesy.Projection.RhumbLonger
import LeanGeodesy.WGS84
import LeanGeodesy.Helmert
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Distance on the ellipsoid, and how far the haversine formula is from it

The distance between two points of a surface is the least length of a curve on the surface that joins them
(`surfaceDist`). The length of a curve is the supremum of the lengths of its inscribed polygons, so curves need
only be continuous.

* `surfaceDist_sphere`: on the unit sphere it is the central angle, antipodes included.
* `dist_gaussInv_le`, `dist_gauss_le`: the point of the ellipsoid with a given normal moves by at most
  `a² / b` times what the normal moves, and by at least `b² / a` times. These are the largest and the least
  radius of curvature.
* `ellipsoidDist_bounds`: **with `σ` the central angle of the geodetic latitudes and longitudes,
  `(b² / a) σ ≤ d ≤ (a² / b) σ`.**
* `ellipsoidDist_bounds_parametric`: **with the parametric (reduced) latitudes, `b σ ≤ d ≤ a σ`**, a third of
  the width.
* `haversine_relative_error`: for a sphere of radius `R` the haversine distance is within
  `max (R a / b² - 1) (1 - R b / a²)` of `d`, relatively.
* `wgs84_haversine_mean_radius`: **on WGS 84 with `R = 6371008.8 m` the error is below `0.57 %`**, for every
  two points.
* `wgs84_haversine_equatorial_radius`: with `R = a` it is below `0.68 %`.
-/

namespace Geodesy

open Real InnerProductGeometry Set Projection Geodesic SphereEllipsoid

open scoped ENNReal NNReal

/-! ## The distance within a set -/

/-- The least length of a curve in `S` from `p` to `q`. -/
noncomputable def surfaceDist (S : Set E3) (p q : E3) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → E3) (_ : ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) S ∧ γ 0 = p ∧ γ 1 = q),
    eVariationOn γ (Icc 0 1)

theorem surfaceDist_le {S : Set E3} {γ : ℝ → E3} (hc : ContinuousOn γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) S) :
    surfaceDist S (γ 0) (γ 1) ≤ eVariationOn γ (Icc 0 1) :=
  iInf₂_le γ ⟨hc, hm, rfl, rfl⟩

/-- A map that stretches chords at most `K` times stretches distances at most `K` times. -/
theorem surfaceDist_map_le {S T : Set E3} {f : E3 → E3} {K : ℝ≥0} (hK : K ≠ 0) (hf : LipschitzOnWith K f S)
    (hm : MapsTo f S T) (p q : E3) : surfaceDist T (f p) (f q) ≤ K * surfaceDist S p q := by
  have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  rw [← ENNReal.div_le_iff' hK' ENNReal.coe_ne_top]
  refine le_iInf₂ fun γ hγ => ?_
  obtain ⟨hc, hS, rfl, rfl⟩ := hγ
  rw [ENNReal.div_le_iff' hK' ENNReal.coe_ne_top]
  exact (surfaceDist_le (γ := f ∘ γ) (hf.continuousOn.comp hc hS) (hm.comp hS)).trans
    (hf.comp_eVariationOn_le hS)

/-! ## The unit sphere -/

/-- For short chords the angle is hardly longer than the chord. -/
theorem exists_angle_le_mul_chord {K : ℝ} (hK : 1 < K) :
    ∃ δ > 0, ∀ u v : E3, ‖u‖ = 1 → ‖v‖ = 1 → ‖u - v‖ < δ → angle u v ≤ K * ‖u - v‖ := by
  have hd : HasDerivAt arcsin 1 0 := by
    simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have h := hd.isLittleO.def (show (0 : ℝ) < K - 1 by linarith)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun u v hu hv huv => ?_⟩
  have h2 : dist (‖u - v‖ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith [norm_nonneg (u - v)]
  have := hb h2
  simp only [arcsin_zero, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs] at this
  rw [abs_of_nonneg (show 0 ≤ ‖u - v‖ / 2 by positivity)] at this
  rw [angle_eq_two_arcsin hu hv]
  linarith [le_abs_self (arcsin (‖u - v‖ / 2) - ‖u - v‖ / 2)]

/-- **A continuous curve on the unit sphere is at least as long as the angle between its ends.** -/
theorem angle_le_eVariationOn {γ : ℝ → E3} (hc : ContinuousOn γ (Icc 0 1)) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1) :
    ENNReal.ofReal (angle (γ 0) (γ 1)) ≤ eVariationOn γ (Icc 0 1) := by
  by_cases htop : eVariationOn γ (Icc 0 1) = ⊤
  · rw [htop]; exact le_top
  set L := (eVariationOn γ (Icc 0 1)).toReal with hL
  have key : ∀ K : ℝ, 1 < K → angle (γ 0) (γ 1) ≤ K * L := by
    intro K hK
    obtain ⟨δ, hδ, hb⟩ := exists_angle_le_mul_chord hK
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
    have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / η).trans hn
    let τ : ℕ → ℝ := fun i => (min i n : ℕ) / n
    have hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast min_le_right i n⟩
    have hmono : Monotone τ := fun i j hij => by
      simp only [τ]; gcongr
    have hs := angle_le_sum_angle (fun i => γ (τ i)) (fun i => h1 _ (hτ i)) n
    have e0 : τ 0 = 0 := by simp [τ]
    have en : τ n = 1 := by simp only [τ, min_self]; exact div_self hn0.ne'
    simp only [e0, en] at hs
    have hstep : ∀ i ∈ Finset.range n, angle (γ (τ i)) (γ (τ (i + 1))) ≤ K * dist (γ (τ (i + 1))) (γ (τ i)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [dist_comm, dist_eq_norm]
      refine hb _ _ (h1 _ (hτ i)) (h1 _ (hτ _)) ?_
      rw [← dist_eq_norm]
      refine hu _ (hτ i) _ (hτ _) ?_
      have e : τ i - τ (i + 1) = -(1 / n) := by
        simp only [τ, min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi')]
        push_cast; field_simp; ring
      rw [Real.dist_eq, e, abs_neg, abs_of_pos (by positivity), div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hη] at hn; linarith
    have hvar : ∑ i ∈ Finset.range n, dist (γ (τ (i + 1))) (γ (τ i)) ≤ L := by
      have := eVariationOn.sum_le (f := γ) (s := Icc (0 : ℝ) 1) (n := n) hmono hτ
      rw [hL, ← ENNReal.ofReal_le_iff_le_toReal htop, ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
      simpa only [edist_dist] using this
    calc angle (γ 0) (γ 1) ≤ _ := hs
      _ ≤ ∑ i ∈ Finset.range n, K * dist (γ (τ (i + 1))) (γ (τ i)) := Finset.sum_le_sum hstep
      _ = K * ∑ i ∈ Finset.range n, dist (γ (τ (i + 1))) (γ (τ i)) := by rw [Finset.mul_sum]
      _ ≤ K * L := mul_le_mul_of_nonneg_left hvar (by linarith)
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  have hlim : Filter.Tendsto (fun K : ℝ => K * L) (nhdsWithin 1 (Ioi 1)) (nhds (1 * L)) :=
    ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with K hK using key K hK)

/-- Some unit vector is perpendicular to a given one. -/
theorem exists_unit_perp (u : E3) : ∃ v : E3, ‖v‖ = 1 ∧ (inner ℝ u v : ℝ) = 0 := by
  by_cases h : u 0 ^ 2 + u 1 ^ 2 = 0
  · refine ⟨vec3 1 0 0, ?_, ?_⟩
    · have : ‖vec3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    · rw [inner_eq_components]; simp; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · have hp : 0 < u 0 ^ 2 + u 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set r := √(u 0 ^ 2 + u 1 ^ 2) with hr
    have hr0 : 0 < r := sqrt_pos.mpr hp
    have hr2 : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := sq_sqrt hp.le
    refine ⟨vec3 (-(u 1) / r) (u 0 / r) 0, ?_, ?_⟩
    · have : ‖vec3 (-(u 1) / r) (u 0 / r) 0‖ ^ 2 = 1 := by
        rw [norm_sq_eq]; simp only [vec3_0, vec3_1, vec3_2]; field_simp; linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    · rw [inner_eq_components]; simp only [vec3_0, vec3_1, vec3_2]; field_simp; ring

/-- Two unit vectors `θ` apart are the ends of an arc of a great circle of length `θ`. -/
theorem exists_perp_decomposition {u w : E3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ v : E3, ‖v‖ = 1 ∧ (inner ℝ u v : ℝ) = 0 ∧ w = cos (angle u w) • u + sin (angle u w) • v := by
  have hcos : cos (angle u w) = inner ℝ u w := by rw [cos_angle, hu, hw, mul_one, div_one]
  have huu : (inner ℝ u u : ℝ) = 1 := inner_self_of_norm_one hu
  have hww : (inner ℝ w w : ℝ) = 1 := inner_self_of_norm_one hw
  have hwu : (inner ℝ w u : ℝ) = inner ℝ u w := real_inner_comm _ _
  have hs := sin_sq_add_cos_sq (angle u w)
  have hn : ‖w - cos (angle u w) • u‖ ^ 2 = sin (angle u w) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hu, hw, inner_smul_right, hwu, ← hcos, mul_one, Real.norm_eq_abs, sq_abs]
    linarith
  by_cases h0 : sin (angle u w) = 0
  · obtain ⟨v, hv, huv⟩ := exists_unit_perp u
    refine ⟨v, hv, huv, ?_⟩
    rw [h0, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hn
    rw [h0, zero_smul, add_zero]; exact hn
  · refine ⟨(sin (angle u w))⁻¹ • (w - cos (angle u w) • u), ?_, ?_, ?_⟩
    · have : ‖(sin (angle u w))⁻¹ • (w - cos (angle u w) • u)‖ ^ 2 = 1 := by
        rw [norm_smul, mul_pow, hn, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, huu, hcos]; ring
    · rw [smul_inv_smul₀ h0]; abel

/-- **On the unit sphere the least length of a curve is the central angle.** -/
theorem surfaceDist_sphere {u w : E3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    surfaceDist (sphere 1) u w = ENNReal.ofReal (angle u w) := by
  apply le_antisymm
  · obtain ⟨v, hv, huv, hwv⟩ := exists_perp_decomposition hu hw
    set θ := angle u w
    have hθ : 0 ≤ θ := angle_nonneg _ _
    have huu : (inner ℝ u u : ℝ) = 1 := inner_self_of_norm_one hu
    have hvv : (inner ℝ v v : ℝ) = 1 := inner_self_of_norm_one hv
    have hvu : (inner ℝ v u : ℝ) = 0 := by rw [real_inner_comm]; exact huv
    let c : ℝ → E3 := fun t => cos (θ * t) • u + sin (θ * t) • v
    have hin : ∀ s t, (inner ℝ (c s) (c t) : ℝ) = cos (θ * (s - t)) := by
      intro s t
      simp only [c, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huu, hvv, huv, hvu,
        conj_trivial]
      rw [mul_sub, cos_sub]; ring
    have hn : ∀ t, ‖c t‖ = 1 := fun t => by
      have : ‖c t‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hin, sub_self, mul_zero, cos_zero]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    have hlip : LipschitzWith ⟨θ, hθ⟩ c := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_eq_norm, Real.dist_eq]
      refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hθ (abs_nonneg _))).2
      change ‖c s - c t‖ ^ 2 ≤ (θ * |s - t|) ^ 2
      rw [norm_sub_sq_real, hn, hn, hin, mul_pow, sq_abs]
      have := one_sub_sq_div_two_le_cos (x := θ * (s - t))
      nlinarith
    have h0 : c 0 = u := by simp [c]
    have h1 : c 1 = w := by simp only [c, mul_one]; exact hwv.symm
    have hS : MapsTo c (Icc 0 1) (sphere 1) := fun t _ => by
      rw [sphere, mem_sphere_zero_iff_norm]; exact hn t
    have h2 := surfaceDist_le hlip.continuous.continuousOn hS
    rw [h0, h1] at h2
    refine h2.trans ?_
    have h3 := hlip.lipschitzOnWith (s := univ) |>.comp_eVariationOn_le (g := (id : ℝ → ℝ)) (s := Icc (0 : ℝ) 1)
      (mapsTo_univ _ _)
    have h4 := (monotone_id (α := ℝ)).monotoneOn (Icc (0 : ℝ) 1) |>.eVariationOn_eq
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [inter_self] at h4
    refine (h3.trans (mul_le_mul_right h4.le _)).trans_eq ?_
    simp only [id, sub_zero, ENNReal.ofReal_one, mul_one]
    exact congrArg ENNReal.ofNNReal (Real.toNNReal_of_nonneg hθ).symm
  · refine le_iInf₂ fun γ hγ => ?_
    obtain ⟨hc, hS, rfl, rfl⟩ := hγ
    exact angle_le_eVariationOn hc fun t ht => by
      have := hS ht; rwa [sphere, mem_sphere_zero_iff_norm] at this

/-! ## From the normal to the point and back -/

theorem norm_axisScale_le {p q c : ℝ} (hc : 0 ≤ c) (hp : p ^ 2 ≤ c ^ 2) (hq : q ^ 2 ≤ c ^ 2) (v : E3) :
    ‖axisScale p q v‖ ≤ c * ‖v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_axisScale_sq, mul_pow, norm_sq_eq]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem le_norm_axisScale {p q c : ℝ} (hp : c ^ 2 ≤ p ^ 2) (hq : c ^ 2 ≤ q ^ 2) (v : E3) :
    c * ‖v‖ ≤ ‖axisScale p q v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [norm_axisScale_sq, mul_pow, norm_sq_eq]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Outside the ball of radius `r`, making vectors unit shrinks chords at least `r` times. -/
theorem norm_unit_sub_unit_le {x y : E3} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ / r := by
  have hx0 := hr.trans_le hx
  have hy0 := hr.trans_le hy
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have e : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 = (‖x - y‖ ^ 2 - (‖x‖ - ‖y‖) ^ 2) / (‖x‖ * ‖y‖) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      norm_inv, norm_inv, norm_norm, norm_norm, conj_trivial]
    field_simp
    ring
  rw [e, div_pow]
  exact div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]) (by positivity) (by nlinarith)

variable (E : ReferenceEllipsoid)

/-- The point of the ellipsoid with the unit normal `n`. -/
noncomputable def gaussInv (n : E3) : E3 :=
  axisScale E.a E.b (‖axisScale E.a E.b n‖⁻¹ • axisScale E.a E.b n)

/-- The unit normal of the ellipsoid at `x`. -/
noncomputable def gauss (x : E3) : E3 :=
  ‖axisScale E.a⁻¹ E.b⁻¹ (axisScale E.a⁻¹ E.b⁻¹ x)‖⁻¹ • axisScale E.a⁻¹ E.b⁻¹ (axisScale E.a⁻¹ E.b⁻¹ x)

theorem mem_toSet_iff_norm (x : E3) : x ∈ E.toSet ↔ ‖axisScale E.a⁻¹ E.b⁻¹ x‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_axisScale_sq]
  change (x 0 ^ 2 + x 1 ^ 2) / E.a ^ 2 + x 2 ^ 2 / E.b ^ 2 = 1 ↔ _
  rw [inv_pow, inv_pow, div_eq_inv_mul, div_eq_inv_mul]

/-- **The point moves by at most `a² / b` times what the normal moves.** -/
theorem dist_gaussInv_le {m n : E3} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) :
    dist (gaussInv E m) (gaussInv E n) ≤ E.a ^ 2 / E.b * dist m n := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hba := E.b_le_a
  have hl : ∀ v : E3, ‖v‖ = 1 → E.b ≤ ‖axisScale E.a E.b v‖ := fun v hv => by
    simpa [hv] using le_norm_axisScale (pow_le_pow_left₀ hb.le hba 2) le_rfl v
  have hu : ∀ v : E3, ‖axisScale E.a E.b v‖ ≤ E.a * ‖v‖ :=
    norm_axisScale_le ha.le le_rfl (pow_le_pow_left₀ hb.le hba 2)
  rw [dist_eq_norm, dist_eq_norm, gaussInv, gaussInv, ← axisScale_sub]
  refine (hu _).trans ?_
  have h1 := norm_unit_sub_unit_le hb (hl m hm) (hl n hn)
  rw [← axisScale_sub] at h1
  calc E.a * _ ≤ E.a * (E.a * ‖m - n‖ / E.b) :=
        mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right (hu _) hb.le)) ha.le
    _ = _ := by ring

/-- **The normal moves by at most `a / b²` times what the point moves.** -/
theorem dist_gauss_le {x y : E3} (hx : x ∈ E.toSet) (hy : y ∈ E.toSet) :
    dist (gauss E x) (gauss E y) ≤ E.a / E.b ^ 2 * dist x y := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hba := E.b_le_a
  have hinv : E.a⁻¹ ≤ E.b⁻¹ := inv_anti₀ hb hba
  have ha' : 0 < E.a⁻¹ := inv_pos.mpr ha
  have hb' : 0 < E.b⁻¹ := inv_pos.mpr hb
  rw [mem_toSet_iff_norm] at hx hy
  have hl : ∀ v : E3, ‖v‖ = 1 → E.a⁻¹ ≤ ‖axisScale E.a⁻¹ E.b⁻¹ v‖ := fun v hv => by
    simpa [hv] using le_norm_axisScale le_rfl (pow_le_pow_left₀ ha'.le hinv 2) v
  have hu : ∀ v : E3, ‖axisScale E.a⁻¹ E.b⁻¹ v‖ ≤ E.b⁻¹ * ‖v‖ :=
    norm_axisScale_le hb'.le (pow_le_pow_left₀ ha'.le hinv 2) le_rfl
  rw [dist_eq_norm, dist_eq_norm, gauss, gauss]
  refine (norm_unit_sub_unit_le ha' (hl _ hx) (hl _ hy)).trans ?_
  rw [← axisScale_sub, ← axisScale_sub]
  calc _ ≤ E.b⁻¹ * (E.b⁻¹ * ‖x - y‖) / E.a⁻¹ :=
        div_le_div_of_nonneg_right ((hu _).trans (mul_le_mul_of_nonneg_left (hu _) hb'.le)) ha'.le
    _ = _ := by field_simp

theorem gaussInv_mem {n : E3} (hn : ‖n‖ = 1) : gaussInv E n ∈ E.toSet := by
  have ha := E.a_pos.ne'
  have hb := E.b_pos.ne'
  have h0 : ‖axisScale E.a E.b n‖ ≠ 0 := by
    have := le_norm_axisScale (pow_le_pow_left₀ E.b_pos.le E.b_le_a 2) le_rfl n
    rw [hn, mul_one] at this
    exact (E.b_pos.trans_le this).ne'
  rw [mem_toSet_iff_norm, gaussInv, axisScale_axisScale, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb,
    axisScale_one_one, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]

theorem gauss_gaussInv {n : E3} (hn : ‖n‖ = 1) : gauss E (gaussInv E n) = n := by
  have ha := E.a_pos.ne'
  have hb := E.b_pos.ne'
  have h0 : 0 < ‖axisScale E.a E.b n‖ := by
    have := le_norm_axisScale (pow_le_pow_left₀ E.b_pos.le E.b_le_a 2) le_rfl n
    rw [hn, mul_one] at this
    exact E.b_pos.trans_le this
  have e : axisScale E.a⁻¹ E.b⁻¹ (axisScale E.a⁻¹ E.b⁻¹ (gaussInv E n)) = ‖axisScale E.a E.b n‖⁻¹ • n := by
    rw [gaussInv, axisScale_axisScale E.a⁻¹ E.b⁻¹ E.a E.b, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb,
      axisScale_one_one, axisScale_smul, axisScale_axisScale, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb,
      axisScale_one_one]
  rw [gauss, e, norm_smul, hn, mul_one, norm_inv, norm_norm, inv_inv, smul_inv_smul₀ h0.ne']

/-- The point with geodetic latitude `φ` and longitude `lam` is the one whose normal has that direction. -/
theorem gaussInv_direction (φ lam : ℝ) : gaussInv E (direction φ lam) = E.ellipsoidPoint φ lam := by
  have ha := E.a_pos
  have hp := E.one_sub_e2_sin_sq_pos φ
  have hs : 0 < √(1 - E.e2 * sin φ ^ 2) := sqrt_pos.mpr hp
  have hn : ‖axisScale E.a E.b (direction φ lam)‖ = E.a * √(1 - E.e2 * sin φ ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_axisScale_sq, mul_pow, sq_sqrt hp.le, E.b_sq]
    simp only [direction, vec3_0, vec3_1, vec3_2]
    linear_combination E.a ^ 2 * cos φ ^ 2 * sin_sq_add_cos_sq lam + E.a ^ 2 * sin_sq_add_cos_sq φ
  rw [gaussInv, hn, ReferenceEllipsoid.ellipsoidPoint, axisScale_smul]
  rw [← vec3_eta ((E.a * √(1 - E.e2 * sin φ ^ 2))⁻¹ • axisScale E.a E.b (axisScale E.a E.b (direction φ lam)))]
  simp only [PiLp.smul_apply, smul_eq_mul, axisScale_apply_0, axisScale_apply_1, axisScale_apply_2, direction,
    vec3_0, vec3_1, vec3_2, ReferenceEllipsoid.primeVerticalRadius]
  refine vec3_congr ?_ ?_ ?_
  · field_simp
  · field_simp
  · have hb2 : E.b * (E.b * sin φ) = E.a ^ 2 * (1 - E.e2) * sin φ := by rw [← E.b_sq]; ring
    rw [hb2]; field_simp

/-! ## The distance on the ellipsoid -/

/-- The distance on the ellipsoid between two places given by geodetic latitude and longitude: the least
length of a curve on the ellipsoid. -/
noncomputable def ellipsoidDist (φ₁ lam₁ φ₂ lam₂ : ℝ) : ℝ :=
  (surfaceDist E.toSet (E.ellipsoidPoint φ₁ lam₁) (E.ellipsoidPoint φ₂ lam₂)).toReal

/-- Distances of a surface that maps to and from the sphere with bounded stretching. -/
theorem surfaceDist_toReal_bounds {T : Set E3} {f g : E3 → E3} {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hf : ∀ u ∈ sphere 1, ∀ v ∈ sphere 1, dist (f u) (f v) ≤ K * dist u v) (hfm : MapsTo f (sphere 1) T)
    (hg : ∀ x ∈ T, ∀ y ∈ T, dist (g x) (g y) ≤ L * dist x y) (hgm : MapsTo g T (sphere 1))
    (hgf : ∀ u ∈ sphere 1, g (f u) = u) {u w : E3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    angle u w / L ≤ (surfaceDist T (f u) (f w)).toReal ∧
      (surfaceDist T (f u) (f w)).toReal ≤ K * angle u w := by
  have hu' : u ∈ sphere 1 := by rw [sphere, mem_sphere_zero_iff_norm]; exact hu
  have hw' : w ∈ sphere 1 := by rw [sphere, mem_sphere_zero_iff_norm]; exact hw
  have h1 := surfaceDist_map_le (K := ⟨K, hK.le⟩) (fun h => hK.ne' (congrArg NNReal.toReal h))
    (LipschitzOnWith.of_dist_le_mul hf) hfm u w
  have h2 := surfaceDist_map_le (K := ⟨L, hL.le⟩) (fun h => hL.ne' (congrArg NNReal.toReal h))
    (LipschitzOnWith.of_dist_le_mul hg) hgm (f u) (f w)
  rw [hgf u hu', hgf w hw'] at h2
  rw [surfaceDist_sphere hu hw] at h1 h2
  have htop : surfaceDist T (f u) (f w) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
  constructor
  · rw [div_le_iff₀' hL]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top htop) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (angle_nonneg _ _)] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (angle_nonneg _ _)] at this

/-- **The distance on the ellipsoid against the central angle of the geodetic coordinates.** -/
theorem ellipsoidDist_bounds (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    E.b ^ 2 / E.a * centralAngle φ₁ lam₁ φ₂ lam₂ ≤ ellipsoidDist E φ₁ lam₁ φ₂ lam₂ ∧
      ellipsoidDist E φ₁ lam₁ φ₂ lam₂ ≤ E.a ^ 2 / E.b * centralAngle φ₁ lam₁ φ₂ lam₂ := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hs : ∀ u : E3, u ∈ sphere 1 → ‖u‖ = 1 := fun u h => by rwa [sphere, mem_sphere_zero_iff_norm] at h
  have h := surfaceDist_toReal_bounds (T := E.toSet) (f := gaussInv E) (g := gauss E)
    (K := E.a ^ 2 / E.b) (L := E.a / E.b ^ 2) (by positivity) (by positivity)
    (fun u hu v hv => dist_gaussInv_le E (hs u hu) (hs v hv)) (fun u hu => gaussInv_mem E (hs u hu))
    (fun x hx y hy => dist_gauss_le E hx hy)
    (fun x hx => by
      rw [sphere, mem_sphere_zero_iff_norm, gauss, norm_smul, norm_inv, norm_norm]
      refine inv_mul_cancel₀ fun h0 => ?_
      rw [mem_toSet_iff_norm] at hx
      have := le_norm_axisScale le_rfl
        (pow_le_pow_left₀ (inv_pos.mpr ha).le (inv_anti₀ hb E.b_le_a) 2) (axisScale E.a⁻¹ E.b⁻¹ x)
      rw [hx, h0, mul_one] at this
      exact absurd (inv_pos.mpr ha) (not_lt.mpr this))
    (fun u hu => gauss_gaussInv E (hs u hu)) (norm_direction φ₁ lam₁) (norm_direction φ₂ lam₂)
  rw [gaussInv_direction, gaussInv_direction] at h
  refine ⟨?_, h.2⟩
  refine le_trans (le_of_eq ?_) h.1
  rw [centralAngle]; field_simp

/-- **With the parametric (reduced) latitudes the bounds are `b` and `a`.** -/
theorem ellipsoidDist_bounds_parametric {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Ioo (-(π / 2)) (π / 2)) (lam₁ lam₂ : ℝ) :
    E.b * centralAngle (parametricLatitude E φ₁) lam₁ (parametricLatitude E φ₂) lam₂ ≤
        ellipsoidDist E φ₁ lam₁ φ₂ lam₂ ∧
      ellipsoidDist E φ₁ lam₁ φ₂ lam₂ ≤
        E.a * centralAngle (parametricLatitude E φ₁) lam₁ (parametricLatitude E φ₂) lam₂ := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hs : ∀ u : E3, u ∈ sphere 1 → ‖u‖ = 1 := fun u h => by rwa [sphere, mem_sphere_zero_iff_norm] at h
  have hinv : ∀ v : E3, axisScale E.a⁻¹ E.b⁻¹ (axisScale E.a E.b v) = v := fun v => by
    rw [axisScale_axisScale, inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne', axisScale_one_one]
  have h := surfaceDist_toReal_bounds (T := E.toSet) (f := axisScale E.a E.b) (g := axisScale E.a⁻¹ E.b⁻¹)
    (K := E.a) (L := E.b⁻¹) ha (inv_pos.mpr hb)
    (fun u _ v _ => by
      rw [dist_eq_norm, dist_eq_norm, ← axisScale_sub]
      exact norm_axisScale_le ha.le le_rfl (pow_le_pow_left₀ hb.le E.b_le_a 2) _)
    (fun u hu => by rw [mem_toSet_iff_norm, hinv]; exact hs u hu)
    (fun x _ y _ => by
      rw [dist_eq_norm, dist_eq_norm, ← axisScale_sub]
      exact norm_axisScale_le (inv_pos.mpr hb).le
        (pow_le_pow_left₀ (inv_pos.mpr ha).le (inv_anti₀ hb E.b_le_a) 2) le_rfl _)
    (fun x hx => by rw [sphere, mem_sphere_zero_iff_norm]; exact (mem_toSet_iff_norm E x).mp hx)
    (fun u _ => hinv u) (norm_direction (parametricLatitude E φ₁) lam₁)
    (norm_direction (parametricLatitude E φ₂) lam₂)
  rw [← spherePoint_one, ← spherePoint_one, ← ellipsoidPoint_eq_axisScale_spherePoint E h₁.1 h₁.2,
    ← ellipsoidPoint_eq_axisScale_spherePoint E h₂.1 h₂.2, spherePoint_one, spherePoint_one] at h
  refine ⟨?_, h.2⟩
  refine le_trans (le_of_eq ?_) h.1
  rw [centralAngle, div_inv_eq_mul]; ring

/-- **The relative error of the haversine formula** on a sphere of radius `R`. -/
theorem haversine_relative_error {R ε : ℝ} (hR : 0 ≤ R) (h1 : R * E.a / E.b ^ 2 ≤ 1 + ε)
    (h2 : 1 - ε ≤ R * E.b / E.a ^ 2) (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    |greatCircleDistance R φ₁ lam₁ φ₂ lam₂ - ellipsoidDist E φ₁ lam₁ φ₂ lam₂| ≤
      ε * ellipsoidDist E φ₁ lam₁ φ₂ lam₂ := by
  have ha := E.a_pos
  have hb := E.b_pos
  obtain ⟨hl, hu⟩ := ellipsoidDist_bounds E φ₁ lam₁ φ₂ lam₂
  set d := ellipsoidDist E φ₁ lam₁ φ₂ lam₂
  have hσ := centralAngle_nonneg φ₁ lam₁ φ₂ lam₂
  rw [greatCircleDistance]
  set σ := centralAngle φ₁ lam₁ φ₂ lam₂
  have hd : 0 ≤ d := le_trans (by positivity) hl
  have e1 : R * σ ≤ R * E.a / E.b ^ 2 * d := by
    calc R * σ = R * E.a / E.b ^ 2 * (E.b ^ 2 / E.a * σ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have e2 : R * E.b / E.a ^ 2 * d ≤ R * σ := by
    calc _ ≤ R * E.b / E.a ^ 2 * (E.a ^ 2 / E.b * σ) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = R * σ := by field_simp
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 hd]
  · nlinarith [mul_le_mul_of_nonneg_right h1 hd]

/-- **On WGS 84 the haversine distance with the radius `6371008.8 m` is within `0.57 %`.** -/
theorem wgs84_haversine_mean_radius (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    |greatCircleDistance 6371008.8 φ₁ lam₁ φ₂ lam₂ - ellipsoidDist wgs84 φ₁ lam₁ φ₂ lam₂| ≤
      0.0057 * ellipsoidDist wgs84 φ₁ lam₁ φ₂ lam₂ := by
  refine haversine_relative_error wgs84 (by norm_num) ?_ ?_ φ₁ lam₁ φ₂ lam₂ <;>
  · simp only [ReferenceEllipsoid.b, wgs84_a, wgs84_f]; norm_num

/-- **With the equatorial radius it is within `0.68 %`.** -/
theorem wgs84_haversine_equatorial_radius (φ₁ lam₁ φ₂ lam₂ : ℝ) :
    |greatCircleDistance 6378137 φ₁ lam₁ φ₂ lam₂ - ellipsoidDist wgs84 φ₁ lam₁ φ₂ lam₂| ≤
      0.0068 * ellipsoidDist wgs84 φ₁ lam₁ φ₂ lam₂ := by
  refine haversine_relative_error wgs84 (by norm_num) ?_ ?_ φ₁ lam₁ φ₂ lam₂ <;>
  · simp only [ReferenceEllipsoid.b, wgs84_a, wgs84_f]; norm_num

end Geodesy
