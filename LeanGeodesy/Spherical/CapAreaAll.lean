import LeanGeodesy.Spherical.CapArea

/-!
# Spherical cap area for all radii

This module extends the acute-cap calculation to degenerate, hemispherical,
and obtuse radii, and records nullity of cap boundaries.
-/

namespace Geodesy.Spherical

open Real Set MeasureTheory Filter

/-- Closed caps are monotone in their radius. -/
theorem closedCap_mono_radius {c : UnitSphere} {a b : ℝ} (hab : a ≤ b) :
    closedCap c a ⊆ closedCap c b := by
  intro x hx
  exact hx.trans hab

/-- Open caps are monotone in their radius. -/
theorem openCap_mono_radius {c : UnitSphere} {a b : ℝ} (hab : a ≤ b) :
    openCap c a ⊆ openCap c b := by
  intro x hx
  exact hx.trans_le hab

/-- A closed cap of strictly smaller radius lies in the corresponding open cap. -/
theorem closedCap_subset_openCap {c : UnitSphere} {a b : ℝ} (hab : a < b) :
    closedCap c a ⊆ openCap c b := by
  intro x hx
  exact lt_of_le_of_lt hx hab

/-- Every open cap is contained in the closed cap of the same radius. -/
theorem openCap_subset_closedCap (c : UnitSphere) (a : ℝ) :
    openCap c a ⊆ closedCap c a := by
  intro x hx
  change geoDist c x < a at hx
  exact hx.le

/-- The boundary of a closed cap is exactly its distance level set. -/
theorem closedCap_sdiff_openCap_eq_geoDist_level (c : UnitSphere) (a : ℝ) :
    closedCap c a \ openCap c a = {x | geoDist c x = a} := by
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, closedCap, openCap]
  constructor
  · rintro ⟨hle, hnot⟩
    exact le_antisymm hle (le_of_not_gt hnot)
  · intro h
    exact ⟨h.le, fun hlt => (ne_of_lt hlt) h⟩

/-- A radius-zero closed cap contains only its centre. -/
theorem closedCap_zero_eq_singleton (c : UnitSphere) :
    closedCap c 0 = {c} := by
  ext x
  change geoDist c x ≤ 0 ↔ x = c
  constructor
  · intro h
    exact ((geoDist_eq_zero_iff c x).mp
      (le_antisymm h (geoDist_nonneg c x))).symm
  · rintro rfl
    rw [geoDist_self]

/-- The area of a radius-zero cap vanishes, by squeezing it inside acute caps
whose radii tend to zero. -/
theorem surfaceAreaMeasure_closedCap_zero (c : UnitSphere) :
    surfaceAreaMeasure (closedCap c 0) = 0 := by
  let b : ℕ → ℝ := fun n => (Real.pi / 2) * (((n : ℝ) + 2)⁻¹)
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    simpa using Filter.tendsto_atTop_add_const_right atTop 2
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hb : Tendsto b atTop (nhds 0) := by
    simpa [b] using hinv.const_mul (Real.pi / 2)
  have hrhs : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (b n))))
      atTop (nhds 0) := by
    have hcont : Continuous fun x : ℝ => 2 * Real.pi * (1 - Real.cos x) :=
      continuous_const.mul (continuous_const.sub Real.continuous_cos)
    have hreal : Tendsto (fun n : ℕ => 2 * Real.pi * (1 - Real.cos (b n))) atTop (nhds 0) := by
      have := hcont.continuousAt.tendsto.comp hb
      simpa [Function.comp_def] using this
    have := ENNReal.tendsto_ofReal hreal
    simpa using this
  have hle : ∀ n, surfaceAreaMeasure (closedCap c 0) ≤
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (b n))) := by
    intro n
    have hbnpos : 0 < b n := by
      simp [b]
      positivity
    have hbnlt : b n < Real.pi / 2 := by
      have hn : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
      have hsmall : ((n : ℝ) + 2)⁻¹ < 1 := by
        have hdenlt : 1 < (n : ℝ) + 2 := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        exact (inv_lt_one₀ (by positivity)).2 hdenlt
      have hmul := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < Real.pi / 2)
      dsimp [b]
      nlinarith [hmul]
    have hsub : closedCap c 0 ⊆ closedCap c (b n) :=
      closedCap_mono_radius (le_of_lt hbnpos)
    calc
      surfaceAreaMeasure (closedCap c 0) ≤ surfaceAreaMeasure (closedCap c (b n)) :=
        measure_mono hsub
      _ = ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (b n))) :=
        surfaceAreaMeasure_closedCap_acute_ennreal hbnpos hbnlt
  have hzero : surfaceAreaMeasure (closedCap c 0) ≤ 0 := ge_of_tendsto' hrhs hle
  exact le_antisymm hzero bot_le

/-- Every singleton has zero surface area. -/
theorem surfaceAreaMeasure_singleton_zero (c : UnitSphere) :
    surfaceAreaMeasure ({c} : Set UnitSphere) = 0 := by
  rw [← closedCap_zero_eq_singleton]
  exact surfaceAreaMeasure_closedCap_zero c

/-- Radii increasing to a positive target radius from below. -/
noncomputable def capRadiusApprox (a : ℝ) (n : ℕ) : ℝ := a * ((n : ℝ) / ((n : ℝ) + 1))

theorem capRadiusApprox_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ capRadiusApprox a n := by
  dsimp [capRadiusApprox]
  positivity

theorem capRadiusApprox_lt {a : ℝ} (ha : 0 < a) (n : ℕ) :
    capRadiusApprox a n < a := by
  dsimp [capRadiusApprox]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hratio : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one₀ hden).2 (by linarith)
  nlinarith [mul_lt_mul_of_pos_left hratio ha]

theorem capRadiusApprox_mono {a : ℝ} (ha : 0 ≤ a) :
    Monotone (capRadiusApprox a) := by
  intro m n hmn
  dsimp [capRadiusApprox]
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hdenm : 0 < (m : ℝ) + 1 := by positivity
  have hdenn : 0 < (n : ℝ) + 1 := by positivity
  apply mul_le_mul_of_nonneg_left _ ha
  rw [div_le_div_iff₀ hdenm hdenn]
  nlinarith

theorem tendsto_capRadiusApprox {a : ℝ} :
    Tendsto (capRadiusApprox a) atTop (nhds a) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 1)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    convert hsub using 1
    · funext n
      field_simp
      ring
    · norm_num
  change Tendsto (fun n : ℕ => a * ((n : ℝ) / ((n : ℝ) + 1))) atTop (nhds a)
  simpa using hratio.const_mul a

theorem openCap_eq_iUnion_approx {c : UnitSphere} {a : ℝ} (ha : 0 < a) :
    openCap c a = ⋃ n : ℕ, closedCap c (capRadiusApprox a n) := by
  ext x
  change geoDist c x < a ↔ x ∈ ⋃ n : ℕ, closedCap c (capRadiusApprox a n)
  constructor
  · intro hx
    have hev : ∀ᶠ n : ℕ in atTop, geoDist c x < capRadiusApprox a n :=
      (tendsto_capRadiusApprox (a := a)).eventually (Ioi_mem_nhds hx)
    obtain ⟨n, hn⟩ := Filter.Eventually.exists hev
    exact Set.mem_iUnion.2 ⟨n, hn.le⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
    exact lt_of_le_of_lt hn (capRadiusApprox_lt ha n)

theorem surfaceAreaMeasure_openCap_acute_ennreal {c : UnitSphere} {a : ℝ}
    (ha0 : 0 < a) (haπ2 : a ≤ Real.pi / 2) :
    surfaceAreaMeasure (openCap c a) = ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)) := by
  have hmono : Monotone (fun n : ℕ => closedCap c (capRadiusApprox a n)) := by
    intro m n hmn
    exact closedCap_mono_radius (capRadiusApprox_mono ha0.le hmn)
  have hmeasure := tendsto_measure_iUnion_atTop (μ := surfaceAreaMeasure) hmono
  rw [← openCap_eq_iUnion_approx ha0] at hmeasure
  have hseq : Tendsto (fun n : ℕ => ENNReal.ofReal
      (2 * Real.pi * (1 - Real.cos (capRadiusApprox a n)))) atTop
      (nhds (ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)))) := by
    have hcont : Continuous fun x : ℝ => 2 * Real.pi * (1 - Real.cos x) :=
      continuous_const.mul (continuous_const.sub Real.continuous_cos)
    have hreal := hcont.continuousAt.tendsto.comp (tendsto_capRadiusApprox (a := a))
    exact ENNReal.tendsto_ofReal hreal
  have heq : ∀ n : ℕ, surfaceAreaMeasure (closedCap c (capRadiusApprox a n)) =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (capRadiusApprox a n))) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [capRadiusApprox, surfaceAreaMeasure_closedCap_zero]
    · have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      have hrpos : 0 < capRadiusApprox a n := by
        dsimp [capRadiusApprox]
        positivity
      have hrlt : capRadiusApprox a n < Real.pi / 2 := by
        exact lt_of_lt_of_le (capRadiusApprox_lt ha0 n) haπ2
      exact surfaceAreaMeasure_closedCap_acute_ennreal hrpos hrlt
  have hmeasure' := hmeasure.congr heq
  exact tendsto_nhds_unique hmeasure' hseq

/-- Real-valued area formula for an open cap of acute or hemispherical radius. -/
theorem surfaceAreaMeasure_openCap_acute {c : UnitSphere} {a : ℝ}
    (ha0 : 0 < a) (haπ2 : a ≤ Real.pi / 2) :
    (surfaceAreaMeasure (openCap c a)).toReal = 2 * Real.pi * (1 - Real.cos a) := by
  rw [surfaceAreaMeasure_openCap_acute_ennreal ha0 haπ2]
  rw [ENNReal.toReal_ofReal]
  have hcos : Real.cos a ≤ 1 := Real.cos_le_one a
  positivity

/-- Every finite subset of the sphere has zero surface area. -/
theorem surfaceAreaMeasure_finite_zero {s : Set UnitSphere} (hs : s.Finite) :
    surfaceAreaMeasure s = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert c s hcs hs ih =>
      rw [Set.insert_eq]
      exact measure_union_null (surfaceAreaMeasure_singleton_zero c) ih

/-- The antipode of a point on the unit sphere. -/
def antipode (c : UnitSphere) : UnitSphere := ⟨-c.1, by simpa using c.2⟩

/-- The distance from an antipodal point equals `π` minus the original distance. -/
theorem geoDist_antipode (c x : UnitSphere) :
    geoDist (antipode c) x = Real.pi - geoDist c x := by
  rw [geoDist_eq_arccos_inner, geoDist_eq_arccos_inner]
  change Real.arccos (inner ℝ (-c.1) x.1) = _
  rw [inner_antipode_center, Real.arccos_neg]

/-- A closed cap is the complement of the opposite open cap. -/
theorem closedCap_compl_eq_antipode_openCap (c : UnitSphere) (a : ℝ) :
    (closedCap c a)ᶜ = openCap (antipode c) (Real.pi - a) := by
  ext x
  change (¬ geoDist c x ≤ a) ↔ geoDist (antipode c) x < Real.pi - a
  rw [geoDist_antipode]
  constructor <;> intro h <;> linarith

/-- An open cap is the complement of the opposite closed cap. -/
theorem openCap_compl_eq_antipode_closedCap (c : UnitSphere) (a : ℝ) :
    (openCap c a)ᶜ = closedCap (antipode c) (Real.pi - a) := by
  ext x
  change (¬ geoDist c x < a) ↔ geoDist (antipode c) x ≤ Real.pi - a
  rw [geoDist_antipode]
  constructor <;> intro h <;> linarith

/-- Exact ENNReal area of a closed hemisphere. -/
theorem surfaceAreaMeasure_closedCap_half_ennreal (c : UnitSphere) :
    surfaceAreaMeasure (closedCap c (Real.pi / 2)) = ENNReal.ofReal (2 * Real.pi) := by
  have hsum := measure_add_measure_compl (μ := surfaceAreaMeasure)
    (measurableSet_closedCap c (Real.pi / 2))
  have hrad : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [closedCap_compl_eq_antipode_openCap, hrad,
    surfaceAreaMeasure_openCap_acute_ennreal (c := antipode c) (a := Real.pi / 2)
      (by positivity) (le_of_eq rfl), Real.cos_pi_div_two, sub_zero, mul_one,
    surfaceAreaMeasure_univ_ennreal] at hsum
  have hb : ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (4 * Real.pi) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hsum' : surfaceAreaMeasure (closedCap c (Real.pi / 2)) + ENNReal.ofReal (2 * Real.pi) =
      ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) := by
    rw [hb]
    exact hsum
  rw [add_comm (surfaceAreaMeasure (closedCap c (Real.pi / 2)))
      (ENNReal.ofReal (2 * Real.pi))] at hsum'
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum'

/-- The closed cap of radius `π` is the whole unit sphere. -/
theorem closedCap_pi_eq_univ (c : UnitSphere) :
    closedCap c Real.pi = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  exact geoDist_le_pi c x

/-- Exact cap area for all radii in `[0, π]`. -/
theorem surfaceAreaMeasure_closedCap_ennreal {c : UnitSphere} {a : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi) :
    surfaceAreaMeasure (closedCap c a) = ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)) := by
  by_cases ha0eq : a = 0
  · subst a
    rw [surfaceAreaMeasure_closedCap_zero]
    simp
  by_cases haacute : a < Real.pi / 2
  · exact surfaceAreaMeasure_closedCap_acute_ennreal (lt_of_le_of_ne ha0 (Ne.symm ha0eq)) haacute
  by_cases haeq : a = Real.pi / 2
  · subst a
    rw [surfaceAreaMeasure_closedCap_half_ennreal, Real.cos_pi_div_two]
    congr 1
    ring
  by_cases hapieq : a = Real.pi
  · subst a
    rw [closedCap_pi_eq_univ, surfaceAreaMeasure_univ_ennreal, Real.cos_pi]
    congr 1
    ring
  have haobtuse : Real.pi / 2 < a := lt_of_le_of_ne (le_of_not_gt haacute) (Ne.symm haeq)
  have haltpi : a < Real.pi := lt_of_le_of_ne haπ hapieq
  have htheta0 : 0 < Real.pi - a := by linarith
  have hthetaπ2 : Real.pi - a < Real.pi / 2 := by linarith
  have hsum := measure_add_measure_compl (μ := surfaceAreaMeasure) (measurableSet_closedCap c a)
  rw [closedCap_compl_eq_antipode_openCap, surfaceAreaMeasure_openCap_acute_ennreal
      (c := antipode c) htheta0 hthetaπ2.le, surfaceAreaMeasure_univ_ennreal] at hsum
  have htarget_nonneg : 0 ≤ 2 * Real.pi * (1 - Real.cos a) := by
    have hcos : Real.cos a ≤ 1 := Real.cos_le_one a
    positivity
  have hother_nonneg : 0 ≤ 2 * Real.pi * (1 - Real.cos (Real.pi - a)) := by
    have hcos : Real.cos (Real.pi - a) ≤ 1 := Real.cos_le_one _
    positivity
  have hreal : 2 * Real.pi * (1 - Real.cos a) +
      2 * Real.pi * (1 - Real.cos (Real.pi - a)) = 4 * Real.pi := by
    rw [Real.cos_pi_sub]
    ring
  have hsum' : surfaceAreaMeasure (closedCap c a) +
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (Real.pi - a))) =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)) +
        ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (Real.pi - a))) := by
    rw [← ENNReal.ofReal_add htarget_nonneg hother_nonneg, hreal] at *
    exact hsum
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsum'

/-- Exact ENNReal area of an open cap for radii in `[0, π]`. -/
theorem surfaceAreaMeasure_openCap_ennreal {c : UnitSphere} {a : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi) :
    surfaceAreaMeasure (openCap c a) = ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)) := by
  by_cases haeq : a = 0
  · subst a
    have hempty : openCap c 0 = ∅ := by
      ext x
      simp [openCap, geoDist_nonneg]
    rw [hempty, measure_empty]
    simp
  have hsum := measure_add_measure_compl (μ := surfaceAreaMeasure) (measurableSet_openCap c a)
  rw [openCap_compl_eq_antipode_closedCap] at hsum
  have htheta0 : 0 ≤ Real.pi - a := by linarith [haπ]
  have hthetaπ : Real.pi - a ≤ Real.pi := by linarith [ha0]
  rw [surfaceAreaMeasure_closedCap_ennreal htheta0 hthetaπ,
    surfaceAreaMeasure_univ_ennreal] at hsum
  have htarget_nonneg : 0 ≤ 2 * Real.pi * (1 - Real.cos a) := by
    have hcos : Real.cos a ≤ 1 := Real.cos_le_one a
    positivity
  have hother_nonneg : 0 ≤ 2 * Real.pi * (1 - Real.cos (Real.pi - a)) := by
    have hcos : Real.cos (Real.pi - a) ≤ 1 := Real.cos_le_one _
    positivity
  have htarget_sum : ENNReal.ofReal (2 * Real.pi * (1 - Real.cos a)) +
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (Real.pi - a))) = ENNReal.ofReal (4 * Real.pi) := by
    rw [← ENNReal.ofReal_add htarget_nonneg hother_nonneg, Real.cos_pi_sub]
    congr 1
    ring
  have hsum' := hsum.trans htarget_sum.symm
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsum'

/-- Closed and open caps have the same measure at every real radius. -/
theorem surfaceAreaMeasure_openCap_eq_closedCap (c : UnitSphere) (a : ℝ) :
    surfaceAreaMeasure (openCap c a) = surfaceAreaMeasure (closedCap c a) := by
  by_cases ha0 : a < 0
  · have hopen : openCap c a = ∅ := by
      ext x
      simp [openCap, not_lt_of_ge (le_trans ha0.le (geoDist_nonneg c x))]
    have hclosed : closedCap c a = ∅ := by
      ext x
      simp [closedCap, not_le_of_gt (lt_of_lt_of_le ha0 (geoDist_nonneg c x))]
    simp [hopen, hclosed]
  by_cases hapi : Real.pi < a
  · have hopen : openCap c a = Set.univ := by
      ext x
      simp [openCap, lt_of_le_of_lt (geoDist_le_pi c x) hapi]
    have hclosed : closedCap c a = Set.univ := by
      ext x
      simp [closedCap, le_of_lt (lt_of_le_of_lt (geoDist_le_pi c x) hapi)]
    simp [hopen, hclosed]
  have ha0' : 0 ≤ a := le_of_not_gt ha0
  have hapi' : a ≤ Real.pi := le_of_not_gt hapi
  rw [surfaceAreaMeasure_openCap_ennreal ha0' hapi',
    surfaceAreaMeasure_closedCap_ennreal ha0' hapi']

theorem surfaceAreaMeasure_geoDist_eq_zero (c : UnitSphere) (a : ℝ) :
    surfaceAreaMeasure {x : UnitSphere | geoDist c x = a} = 0 := by
  rw [← closedCap_sdiff_openCap_eq_geoDist_level]
  rw [measure_sdiff (openCap_subset_closedCap c a)
    (measurableSet_openCap c a).nullMeasurableSet
    (ne_of_lt (surfaceAreaMeasure_apply_lt_top (openCap c a))) ]
  rw [surfaceAreaMeasure_openCap_eq_closedCap]
  simp

/-- Real-valued closed-cap area on the full radius interval. -/
theorem surfaceAreaMeasure_closedCap {c : UnitSphere} {a : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi) :
    (surfaceAreaMeasure (closedCap c a)).toReal = 2 * Real.pi * (1 - Real.cos a) := by
  rw [surfaceAreaMeasure_closedCap_ennreal ha0 haπ, ENNReal.toReal_ofReal]
  have hcos : Real.cos a ≤ 1 := Real.cos_le_one a
  positivity

/-- Real-valued open-cap area on the full radius interval. -/
theorem surfaceAreaMeasure_openCap {c : UnitSphere} {a : ℝ}
    (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi) :
    (surfaceAreaMeasure (openCap c a)).toReal = 2 * Real.pi * (1 - Real.cos a) := by
  rw [surfaceAreaMeasure_openCap_ennreal ha0 haπ, ENNReal.toReal_ofReal]
  have hcos : Real.cos a ≤ 1 := Real.cos_le_one a
  positivity

/-- The great circle orthogonal to a nonzero vector has zero surface measure. -/
theorem surfaceAreaMeasure_greatCircle_zero {v : E3} (hv : v ≠ 0) :
    surfaceAreaMeasure {x : UnitSphere | inner ℝ v x.1 = 0} = 0 := by
  let u : UnitSphere := ⟨(‖v‖⁻¹ : ℝ) • v, norm_smul_inv_norm hv⟩
  have hscale : (‖v‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv)
  have hset : {x : UnitSphere | inner ℝ v x.1 = 0} =
      {x | geoDist u x = Real.pi / 2} := by
    rw [geoDist_eq_set_inner (by positivity) (by linarith [Real.pi_pos]) u]
    ext x
    simp only [mem_ofPred_eq, Real.cos_pi_div_two]
    change inner ℝ v x.1 = 0 ↔ inner ℝ ((‖v‖⁻¹ : ℝ) • v) x.1 = 0
    rw [inner_smul_left]
    constructor
    · intro hx
      simp [hx]
    · intro hx
      exact (mul_eq_zero.mp hx).resolve_left hscale

  rw [hset]
  exact surfaceAreaMeasure_geoDist_eq_zero u (Real.pi / 2)

/-- Regression: a `π/3` cap has area `π`. -/
theorem surfaceAreaMeasure_closedCap_pi_div_three (c : UnitSphere) :
    surfaceAreaMeasure (closedCap c (Real.pi / 3)) = ENNReal.ofReal Real.pi := by
  rw [surfaceAreaMeasure_closedCap_ennreal (by positivity) (by
    nlinarith [Real.pi_pos]), Real.cos_pi_div_three]
  congr 1
  ring

/-- Regression: a hemisphere has area `2π`. -/
theorem surfaceAreaMeasure_closedCap_pi_div_two (c : UnitSphere) :
    surfaceAreaMeasure (closedCap c (Real.pi / 2)) = ENNReal.ofReal (2 * Real.pi) :=
  surfaceAreaMeasure_closedCap_half_ennreal c

/-- Regression: a `2π/3` cap has area `3π`. -/
theorem surfaceAreaMeasure_closedCap_two_pi_div_three (c : UnitSphere) :
    surfaceAreaMeasure (closedCap c (2 * Real.pi / 3)) = ENNReal.ofReal (3 * Real.pi) := by
  rw [surfaceAreaMeasure_closedCap_ennreal (by positivity) (by
    nlinarith [Real.pi_pos]), show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  congr 1
  ring

/-- Regression: the full-radius closed cap is the whole sphere, of area `4π`. -/
theorem surfaceAreaMeasure_closedCap_pi (c : UnitSphere) :
    surfaceAreaMeasure (closedCap c Real.pi) = ENNReal.ofReal (4 * Real.pi) := by
  rw [surfaceAreaMeasure_closedCap_ennreal (by positivity) le_rfl, Real.cos_pi]
  congr 1
  ring

end Geodesy.Spherical
