import LeanGeodesy.Spherical.VertexAngleSum

/-!
# Generic Spherical Covering-to-Triangulation Bridge for Arbitrary `N` (P1)

This module generalizes the 9-point geometric bridge into reusable, `N`-parametric theorems
with no hardcoded constants (`Fin 9`, `13 / 80`, `67 / 93`, `439 / 10`):

- `exists_generalPosition_covering_lt`: any `N`-point covering of `S²` with radius `r < R₀ < π / 2`
  can be perturbed into a general-position covering of radius `r' < R₀` whose convex hull contains
  the origin in its interior.
- `triangulation_of_generalPosition_covering`: any general-position acute covering of `S²` with
  `N` points and radius `r ≤ R₀ < π / 2` yields a `SphericalInscribedTriangulation N qMax` where
  `qMax = (1 - cos R₀) / (1 + cos R₀)` and `F = 2 * N - 4`.
- `covering_lower_of_no_triangulation` and `covering_lower_arccos_of_no_triangulation`: transfer
  any analytic/combinatorial impossibility `SphericalInscribedTriangulation N qMax → False`
  directly to an unconditional covering radius lower bound `R₀ ≤ r` for all `N`-point
  configurations, with zero loss of margin.
- `covering_nine_lower_arccos_67_93` (P2.1) and `covering_nine_lower_43_9_via_bridge` (P1.8):
  immediate applications to `N = 9` at the exact threshold `arccos (67 / 93)`.
-/

namespace Geodesy.Spherical

open Real InnerProductGeometry

/-! ## Section 1: General-position perturbation for arbitrary `N` (P1.2) -/

/-- P1.2: Any `N`-point spherical covering of radius `r < R₀ < π / 2` can be perturbed to a
general-position covering of radius `r' < R₀` whose convex hull contains `0` in its interior. -/
theorem exists_generalPosition_covering_lt {N : ℕ} (p : Fin N → UnitSphere)
    {r R₀ : ℝ} (hr_lt : r < R₀) (hR₀ : R₀ < Real.pi / 2)
    (hcov : IsCovering p r) :
    ∃ (q : Fin N → UnitSphere) (r' : ℝ),
      InGeneralPosition q ∧
      0 ≤ r' ∧ r' < R₀ ∧
      IsCovering q r' ∧
      (0 : E3) ∈ interior (convexHull ℝ (Set.range (fun i => (q i).1))) := by
  have hr0 : 0 ≤ r := by
    let e0 : UnitSphere := ⟨vec3 1 0 0, by simp [vec3, EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
    obtain ⟨i, hi⟩ := hcov e0
    change geoDist (p i) e0 ≤ r at hi
    exact le_trans (geoDist_nonneg _ _) hi
  set δ := (R₀ - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨q, hdist, hgp⟩ := exists_generalPosition_perturb p hδ
  have hcov' : IsCovering q (r + δ) :=
    isCovering_perturb hcov hdist
  have hr'_nonneg : 0 ≤ r + δ := by linarith
  have hr'_lt : r + δ < R₀ := by dsimp [δ]; linarith
  have hr'_pi2 : r + δ < Real.pi / 2 := lt_trans hr'_lt hR₀
  have hzero := zero_mem_interior_convexHull_of_acute_covering q hr'_nonneg hr'_pi2 hcov'
  exact ⟨q, r + δ, hgp, hr'_nonneg, hr'_lt, hcov', hzero⟩

/-! ## Section 2: Generic `SphericalInscribedTriangulation N qMax` bridge (P1.3–P1.6) -/

/-- P1.6: Any general-position acute covering `q : Fin N → UnitSphere` of radius `r ≤ R₀ < π / 2`
induces a `SphericalInscribedTriangulation N ((1 - cos R₀) / (1 + cos R₀))` with `F = 2 * N - 4`,
actual spherical surface area summing to `4π`, and vertex interior angles summing to `2π`. -/
noncomputable def triangulation_of_generalPosition_covering {N : ℕ}
    {q : Fin N → UnitSphere} (hgp : InGeneralPosition q)
    {r R₀ : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ R₀) (hR₀ : R₀ < Real.pi / 2)
    (hcov : IsCovering q r) :
    SphericalInscribedTriangulation N ((1 - Real.cos R₀) / (1 + Real.cos R₀)) := by
  have hr_pi2 : r < Real.pi / 2 := lt_of_le_of_lt hr_le hR₀
  have hR₀_nonneg : 0 ≤ R₀ := le_trans hr0 hr_le
  have hcos_R₀_pos : 0 < Real.cos R₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hR₀⟩
  have hcos_le : Real.cos R₀ ≤ Real.cos r :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hr0, by linarith [Real.pi_pos]⟩
      ⟨hR₀_nonneg, by linarith [Real.pi_pos]⟩ hr_le
  let Fset := facets q
  let eF : Fin Fset.card ≃ {f // f ∈ Fset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Fset)).symm
  have hface_data : ∀ i : Fin Fset.card,
      let f := (eF i).1
      let hf : IsFacet q f := (mem_facets_iff q f).mp (eF i).2
      let h := facetHeight hf
      let qf := (1 - h) / (1 + h)
      0 < qf ∧ qf ≤ (1 - Real.cos R₀) / (1 + Real.cos R₀) ∧
      ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ t₁ + t₂ + t₃ = 2 * Real.pi ∧
        vertexInteriorAngleA (q f.1) (q f.2.1) (q f.2.2) =
          signedBaseAngle qf t₁ + signedBaseAngle qf t₃ ∧
        vertexInteriorAngleB (q f.1) (q f.2.1) (q f.2.2) =
          signedBaseAngle qf t₁ + signedBaseAngle qf t₂ ∧
        vertexInteriorAngleC (q f.1) (q f.2.1) (q f.2.2) =
          signedBaseAngle qf t₂ + signedBaseAngle qf t₃ ∧
        (surfaceAreaMeasure (vertexSphericalTriangle (q f.1) (q f.2.1) (q f.2.2)
          (facet_isPositive hgp hf))).toReal =
          isoscelesAreaFunction qf t₁ + isoscelesAreaFunction qf t₂ +
            isoscelesAreaFunction qf t₃ := by
    intro i
    let f := (eF i).1
    have hf : IsFacet q f := (mem_facets_iff q f).mp (eF i).2
    have hsupp := facet_support_and_height hgp hr0 hr_pi2 hcov hf
    have hh_ge : Real.cos R₀ ≤ facetHeight hf := le_trans hcos_le hsupp.2.2.2.2.2.1
    have hh0 : 0 < facetHeight hf := lt_of_lt_of_le hcos_R₀_pos hh_ge
    have hh1 : facetHeight hf < 1 := hsupp.2.2.2.2.2.2
    have hqf0 : 0 < (1 - facetHeight hf) / (1 + facetHeight hf) :=
      div_pos (by linarith) (by linarith)
    have hqf_le : (1 - facetHeight hf) / (1 + facetHeight hf) ≤
        (1 - Real.cos R₀) / (1 + Real.cos R₀) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    refine ⟨hqf0, hqf_le, ?_⟩
    exact exists_inscribed_central_angles (q f.1) (q f.2.1) (q f.2.2)
      (facetUnitNormal hf) (facetHeight hf) hh0 hh1
      hsupp.1 hsupp.2.1 hsupp.2.2.1 (facet_isPositive hgp hf)
  let t₁ : Fin Fset.card → ℝ := fun i => (hface_data i).2.2.choose
  let t₂ : Fin Fset.card → ℝ := fun i => (hface_data i).2.2.choose_spec.choose
  let t₃ : Fin Fset.card → ℝ := fun i => (hface_data i).2.2.choose_spec.choose_spec.choose
  have hspec : ∀ i : Fin Fset.card,
      let f := (eF i).1
      let hf : IsFacet q f := (mem_facets_iff q f).mp (eF i).2
      let qf := (1 - facetHeight hf) / (1 + facetHeight hf)
      0 < t₁ i ∧ 0 < t₂ i ∧ 0 < t₃ i ∧ t₁ i + t₂ i + t₃ i = 2 * Real.pi ∧
      vertexInteriorAngleA (q f.1) (q f.2.1) (q f.2.2) =
        signedBaseAngle qf (t₁ i) + signedBaseAngle qf (t₃ i) ∧
      vertexInteriorAngleB (q f.1) (q f.2.1) (q f.2.2) =
        signedBaseAngle qf (t₁ i) + signedBaseAngle qf (t₂ i) ∧
      vertexInteriorAngleC (q f.1) (q f.2.1) (q f.2.2) =
        signedBaseAngle qf (t₂ i) + signedBaseAngle qf (t₃ i) ∧
      (surfaceAreaMeasure (vertexSphericalTriangle (q f.1) (q f.2.1) (q f.2.2)
        (facet_isPositive hgp hf))).toReal =
        isoscelesAreaFunction qf (t₁ i) + isoscelesAreaFunction qf (t₂ i) +
          isoscelesAreaFunction qf (t₃ i) :=
    fun i => (hface_data i).2.2.choose_spec.choose_spec.choose_spec
  let qFace : Fin Fset.card → ℝ := fun i =>
    let hf : IsFacet q (eF i).1 := (mem_facets_iff q (eF i).1).mp (eF i).2
    (1 - facetHeight hf) / (1 + facetHeight hf)
  let verts : Fin Fset.card → Fin 3 → Fin N := fun i k =>
    match k with
    | ⟨0, _⟩ => (eF i).1.1
    | ⟨1, _⟩ => (eF i).1.2.1
    | ⟨2, _⟩ => (eF i).1.2.2
  let t : Fin Fset.card → Fin 3 → ℝ := fun i k =>
    match k with
    | ⟨0, _⟩ => t₂ i
    | ⟨1, _⟩ => t₃ i
    | ⟨2, _⟩ => t₁ i
  have harea_sum : ∑ i : Fin Fset.card,
      (isoscelesAreaFunction (qFace i) (t i 0) +
       isoscelesAreaFunction (qFace i) (t i 1) +
       isoscelesAreaFunction (qFace i) (t i 2)) = 4 * Real.pi := by
    have hcongr : ∀ i : Fin Fset.card,
        isoscelesAreaFunction (qFace i) (t i 0) +
        isoscelesAreaFunction (qFace i) (t i 1) +
        isoscelesAreaFunction (qFace i) (t i 2) =
        (surfaceAreaMeasure (vertexSphericalTriangle (q (eF i).1.1) (q (eF i).1.2.1) (q (eF i).1.2.2)
          (facet_isPositive hgp ((mem_facets_iff q (eF i).1).mp (eF i).2)))).toReal := fun i => by
      have h := (hspec i).2.2.2.2.2.2.2
      dsimp [t, qFace] at h ⊢
      linarith
    simp_rw [hcongr]
    rw [Equiv.sum_comp eF (fun f : {f // f ∈ Fset} =>
      (surfaceAreaMeasure (vertexSphericalTriangle (q f.1.1) (q f.1.2.1) (q f.1.2.2)
        (facet_isPositive hgp ((mem_facets_iff q f.1).mp f.2)))).toReal)]
    exact sum_surfaceAreaMeasure_facets_eq_four_pi hgp hr0 hr_pi2 hcov
  have hangle_sum : ∀ v : Fin N,
      ∑ i : Fin Fset.card, ∑ k : Fin 3,
        (if verts i k = v then
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        else 0) = 2 * Real.pi := by
    intro v
    have hface_term : ∀ i : Fin Fset.card,
        (∑ k : Fin 3, if verts i k = v then
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) +
          signedBaseAngle (qFace i) (t i ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩)
        else 0) = facetAngleAt q v (eF i).1 := by
      intro i
      have hf : IsFacet q (eF i).1 := (mem_facets_iff q (eF i).1).mp (eF i).2
      rw [Fin.sum_univ_three]
      dsimp [verts, t, facetAngleAt]
      by_cases h1 : (eF i).1.1 = v
      · have h2 : (eF i).1.2.1 ≠ v := by rw [← h1]; exact hf.1.ne'
        have h3 : (eF i).1.2.2 ≠ v := by rw [← h1]; exact hf.2.1.ne'
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
        have hA' := (hspec i).2.2.2.2.1; rw [h1] at hA'; dsimp only [qFace]; linarith
      · by_cases h2 : (eF i).1.2.1 = v
        · have h3 : (eF i).1.2.2 ≠ v := by rw [← h2]; exact hf.2.2.1.symm
          simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]
          have hB' := (hspec i).2.2.2.2.2.1; rw [h2] at hB'; dsimp only [qFace]; linarith
        · by_cases h3 : (eF i).1.2.2 = v
          · simp only [h1, h2, h3, ↓reduceIte, zero_add]
            have hC' := (hspec i).2.2.2.2.2.2.1; rw [h3] at hC'; dsimp only [qFace]; linarith
          · simp [h1, h2, h3]
    simp_rw [hface_term]
    rw [Equiv.sum_comp eF (fun f : {f // f ∈ Fset} => facetAngleAt q v f.1)]
    exact sum_vertexInteriorAngle_eq_two_pi hgp hr0 hr_pi2 hcov v
  exact SphericalInscribedTriangulation.mkOfAreaAndAngleSum Fset.card verts qFace t
    (fun i => (hface_data i).1)
    (fun i => (hface_data i).2.1)
    (fun i k => by
      fin_cases k <;> dsimp [t]
      · exact (hspec i).2.1.le
      · exact (hspec i).2.2.1.le
      · exact (hspec i).1.le)
    (fun i => by dsimp [t]; linarith [(hspec i).2.2.2.1])
    harea_sum hangle_sum

/-! ## Section 3: Reusable Lower-Bound Transfer Theorems (P1.7) -/

/-- P1.7: Master transfer theorem. If no `N`-vertex inscribed spherical triangulation exists
with circumradius parameter `≤ (1 - cos R₀) / (1 + cos R₀)` (where `R₀ < π / 2`), then
**every** `N`-point spherical covering has covering radius `r ≥ R₀` (with zero loss of margin). -/
theorem covering_lower_of_no_triangulation {N : ℕ} {R₀ : ℝ}
    (hR₀_lt : R₀ < Real.pi / 2)
    (hno : SphericalInscribedTriangulation N ((1 - Real.cos R₀) / (1 + Real.cos R₀)) → False)
    {p : Fin N → UnitSphere} {r : ℝ} (hcov : IsCovering p r) :
    R₀ ≤ r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, r', hgp, hr'0, hr'_lt, hcov', -⟩ :=
    exists_generalPosition_covering_lt p hlt hR₀_lt hcov
  exact hno (triangulation_of_generalPosition_covering hgp hr'0 hr'_lt.le hR₀_lt hcov')

/-- P1.7 (`qMax` form): If `0 < qMax < 1` and `SphericalInscribedTriangulation N qMax → False`,
then every `N`-point spherical covering has radius `r ≥ arccos ((1 - qMax) / (1 + qMax))`. -/
theorem covering_lower_arccos_of_no_triangulation {N : ℕ} {qMax : ℝ}
    (hq0 : 0 < qMax) (hq1 : qMax < 1)
    (hno : SphericalInscribedTriangulation N qMax → False)
    {p : Fin N → UnitSphere} {r : ℝ} (hcov : IsCovering p r) :
    Real.arccos ((1 - qMax) / (1 + qMax)) ≤ r := by
  have hcos_pos : 0 < (1 - qMax) / (1 + qMax) := div_pos (by linarith) (by linarith)
  have hcos_le1 : (1 - qMax) / (1 + qMax) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hR₀_lt : Real.arccos ((1 - qMax) / (1 + qMax)) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by linarith) hcos_pos hcos_le1
  have hq_eq : (1 - Real.cos (Real.arccos ((1 - qMax) / (1 + qMax)))) /
      (1 + Real.cos (Real.arccos ((1 - qMax) / (1 + qMax)))) = qMax := by
    rw [Real.cos_arccos (by linarith) hcos_le1]
    field_simp [show (1 + qMax) ≠ 0 by linarith]
    ring
  apply covering_lower_of_no_triangulation hR₀_lt _ hcov
  rw [hq_eq]
  exact hno

/-! ## Section 4: P1.8 Regression & P2.1 Exact Threshold for `N = 9` -/

/-- P2.1: Exact threshold lower bound `r(9) ≥ arccos (67 / 93)` (`≈ 43.90999766°`),
obtained directly from `no_triangulation_nine_of_q_le` via the generic P1 bridge with
zero loss of perturbation margin. -/
theorem covering_nine_lower_arccos_67_93 {p : Fin 9 → UnitSphere} {r : ℝ}
    (hcov : IsCovering p r) : Real.arccos (67 / 93) ≤ r := by
  have h := covering_lower_arccos_of_no_triangulation
    (N := 9) (qMax := 13 / 80) (by norm_num) (by norm_num) no_triangulation_nine_of_q_le hcov
  have hfrac : (1 - (13 / 80 : ℝ)) / (1 + 13 / 80) = 67 / 93 := by norm_num
  rwa [hfrac] at h

/-- P1.8: Regression re-derivation of `43.9° < r` for `N = 9` from the generic P1 bridge. -/
theorem covering_nine_lower_43_9_via_bridge {p : Fin 9 → UnitSphere} {r : ℝ}
    (hcov : IsCovering p r) : (439 / 10 : ℝ) * Real.pi / 180 < r := by
  have h1 := covering_nine_lower_arccos_67_93 hcov
  have hdeg := arccos_67_div_93_gt_43_9_deg
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt : (439 / 10 : ℝ) * Real.pi / 180 < Real.arccos (67 / 93) := by
    have hmul : (439 / 10 : ℝ) * Real.pi < 180 * Real.arccos (67 / 93) := by
      have h' : (439 / 10 : ℝ) < (180 * Real.arccos (67 / 93)) / Real.pi := by
        simpa [div_mul_eq_mul_div] using hdeg
      rwa [lt_div_iff₀ hpi] at h'
    linarith
  linarith

end Geodesy.Spherical
