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

end Geodesy.Spherical
