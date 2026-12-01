import LeanGeodesy.Spherical.Covering

/-!
# Support-function characterization of the covering radius

For a finite configuration, the minimum inner product in direction `u` is the
cosine of the distance from `u` to its nearest centre. Taking the minimum over
all directions therefore gives the cosine of the covering radius. This is the
exact support-function identity used by convex-hull covering certificates.
-/

namespace Geodesy.Spherical

open Real

/-- The support function of a finite spherical configuration in a unit
direction. -/
noncomputable def configSupport {n : ℕ} (hn : 1 ≤ n) (p : Fin n → UnitSphere)
    (u : UnitSphere) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (fun i => inner ℝ (p i).1 u.1)

/-- In a fixed direction, the support value is the cosine of the nearest
centre distance. -/
theorem configSupport_eq_cos_distToConfig {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → UnitSphere) (u : UnitSphere) :
    configSupport hn p u = cos (distToConfig hn p u) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (fun j : Fin n => geoDist (p j) u)
  have hdist_le (j : Fin n) : distToConfig hn p u ≤ geoDist (p j) u := by
    unfold distToConfig
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have hd0 : 0 ≤ distToConfig hn p u := by
    unfold distToConfig
    apply Finset.le_inf'
    intro j hj
    exact geoDist_nonneg _ _
  have hdi : distToConfig hn p u ≤ geoDist (p i) u := hdist_le i
  have hdπ : distToConfig hn p u ≤ π :=
    (hdi.trans (geoDist_le_pi _ _))
  apply le_antisymm
  · unfold configSupport
    apply Finset.sup'_le
    intro j hj
    rw [(cos_geoDist (p j) u).symm]
    exact antitoneOn_cos ⟨hd0, hdπ⟩
      ⟨geoDist_nonneg _ _, geoDist_le_pi _ _⟩
      (hdist_le j)
  · unfold configSupport
    have hchosen : cos (distToConfig hn p u) = inner ℝ (p i).1 u.1 := by
      unfold distToConfig
      rw [hi]
      exact cos_geoDist (p i) u
    rw [hchosen]
    exact Finset.le_sup' (f := fun j : Fin n => inner ℝ (p j).1 u.1)
      (Finset.mem_univ i)

/-- The minimum support value over all unit directions. -/
noncomputable def configMinimumSupport {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → UnitSphere) : ℝ :=
  sInf (Set.range (configSupport hn p))

set_option maxHeartbeats 1000000

/-- The cosine of the covering radius is exactly the minimum support value of
the convex hull of the configuration. This equality includes all covering
radii in `[0, π]`, including those above a hemisphere. -/
theorem cos_coveringRadius_eq_configMinimumSupport {n : ℕ} (hn : 1 ≤ n)
    (p : Fin n → UnitSphere) :
    cos (coveringRadius hn p) = configMinimumSupport hn p := by
  let d : UnitSphere → ℝ := distToConfig hn p
  obtain ⟨x, hmax⟩ := exists_farthestPoint hn p
  have hmax' : distToConfig hn p x = coveringRadius hn p := hmax
  have hR0 : 0 ≤ coveringRadius hn p := by
    rw [← hmax]
    unfold distToConfig
    apply Finset.le_inf'
    intro i hi
    exact geoDist_nonneg _ _
  have hRπ : coveringRadius hn p ≤ π := by
    unfold coveringRadius
    apply csSup_le (Set.range_nonempty d)
    rintro _ ⟨y, rfl⟩
    unfold d distToConfig
    exact (Finset.inf'_le _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))).trans
      (geoDist_le_pi _ _)
  have hnonempty : (Set.range (configSupport hn p)).Nonempty := Set.range_nonempty _
  have hbounded : BddBelow (Set.range (configSupport hn p)) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [configSupport_eq_cos_distToConfig]
    exact neg_one_le_cos _
  apply le_antisymm
  · rw [configMinimumSupport]
    apply le_csInf hnonempty
    intro y hy
    rcases hy with ⟨u, rfl⟩
    rw [configSupport_eq_cos_distToConfig]
    have hdu : distToConfig hn p u ≤ coveringRadius hn p :=
      distToConfig_le_coveringRadius hn p u
    have hu0 : 0 ≤ distToConfig hn p u := by
      unfold distToConfig
      apply Finset.le_inf'
      intro i hi
      exact geoDist_nonneg _ _
    have huπ : distToConfig hn p u ≤ π := by
      unfold distToConfig
      exact (Finset.inf'_le _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))).trans
        (geoDist_le_pi _ _)
    exact antitoneOn_cos ⟨hu0, huπ⟩ ⟨hR0, hRπ⟩ hdu
  · apply csInf_le hbounded
    exact ⟨x, by rw [configSupport_eq_cos_distToConfig, hmax']⟩

end Geodesy.Spherical
