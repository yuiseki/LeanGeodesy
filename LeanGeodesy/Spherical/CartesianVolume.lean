import LeanGeodesy.Spherical.RadialCone
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cartesian splitting and horizontal sections

The coordinate split of three-dimensional Euclidean space into a plane and a
height coordinate, together with the corresponding product-volume formula.
-/

namespace Geodesy.Spherical

open MeasureTheory Set

/-- The finite-coordinate split is a homeomorphism, since its inverse merely
inserts the two planar coordinates and the height into their original slots. -/
private noncomputable def splitPi3 : (Fin 3 → ℝ) ≃ₜ ℝ × (Fin 2 → ℝ) where
  toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).toEquiv
  continuous_toFun := by
    change Continuous fun f : Fin 3 → ℝ => (f 2, fun j => f ((2 : Fin 3).succAbove j))
    exact (continuous_apply 2).prodMk (continuous_pi fun j => continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] <;> fun_prop

/-- Continuous version of `splitE3`, used to record that the coordinate
change and its inverse are continuous as well as measurable. -/
private noncomputable def splitE3Homeomorph : E3 ≃ₜ E2 × ℝ :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).trans <| splitPi3.trans <|
    (Homeomorph.prodComm ℝ (Fin 2 → ℝ)).trans <|
      Homeomorph.prodCongr (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
        (Homeomorph.refl ℝ)

/-- Measurable coordinate splitting `E3 ≃ E2 × ℝ`, with the height in
coordinate `2`. -/
noncomputable def splitE3 : E3 ≃ᵐ E2 × ℝ :=
  splitE3Homeomorph.toMeasurableEquiv

theorem continuous_splitE3 : Continuous splitE3 :=
  splitE3Homeomorph.continuous_toFun

theorem continuous_splitE3_symm : Continuous splitE3.symm :=
  splitE3Homeomorph.continuous_invFun

@[simp] theorem splitE3_fst_zero (x : E3) : (splitE3 x).1 0 = x 0 := rfl
@[simp] theorem splitE3_fst_one (x : E3) : (splitE3 x).1 1 = x 1 := rfl
@[simp] theorem splitE3_snd (x : E3) : (splitE3 x).2 = x 2 := rfl

/-- The squared Euclidean norm separates into planar squared norm and height
squared. -/
theorem splitE3_norm_sq (x : E3) :
    ‖x‖ ^ 2 = ‖(splitE3 x).1‖ ^ 2 + ((splitE3 x).2) ^ 2 := by
  rw [Geodesy.norm_sq_eq]
  rw [← splitE3_fst_zero, ← splitE3_fst_one, ← splitE3_snd]
  have hE2 : ‖(splitE3 x).1‖ ^ 2 = ((splitE3 x).1 0) ^ 2 + ((splitE3 x).1 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
    · simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    · positivity
  rw [hE2]

/-- The coordinate splitting preserves three-dimensional volume and the
product of planar and one-dimensional volumes. -/
theorem measurePreserving_splitE3 :
    MeasurePreserving splitE3 (volume : Measure E3)
      ((volume : Measure E2).prod (volume : Measure ℝ)) := by
  let h1 : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
      (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  let h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (Fin 2 → ℝ))) := by
    simpa using MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let h3 : MeasurePreserving
      (MeasurableEquiv.prodComm : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure ((Fin 2 → ℝ) × ℝ)) := by
    exact Measure.measurePreserving_swap
  let h4 : MeasurePreserving
      (Prod.map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) (MeasurableEquiv.refl ℝ))
      (volume.prod volume : Measure ((Fin 2 → ℝ) × ℝ))
      ((volume : Measure E2).prod (volume : Measure ℝ)) := by
    change MeasurePreserving (Prod.map (WithLp.toLp 2) id) _ _
    exact MeasurePreserving.prod (PiLp.volume_preserving_toLp (Fin 2))
      (MeasurePreserving.id volume)
  change MeasurePreserving splitE3 _ _
  exact h4.comp (h3.comp (h2.comp h1))

private def coordinateCubePi (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  Set.univ.pi (fun _ => Icc (0 : ℝ) 1)

/-- The closed unit coordinate cube in `E3`, represented through the canonical
`WithLp` coordinate equivalence. -/
def unitCoordinateCubeE3 : Set E3 :=
  WithLp.toLp 2 '' coordinateCubePi (Fin 3)

theorem measurableSet_unitCoordinateCubeE3 : MeasurableSet unitCoordinateCubeE3 := by
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding.measurableSet_image'
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc))

/-- The coordinate unit cube has volume one; this checks that the finite-Pi
coordinate convention introduces no multiplicative normalization. -/
theorem volume_unitCoordinateCubeE3 : volume unitCoordinateCubeE3 = 1 := by
  calc
    volume unitCoordinateCubeE3 = volume
        ((WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' unitCoordinateCubeE3) := by
          rw [(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
            measurableSet_unitCoordinateCubeE3.nullMeasurableSet]
    _ = volume (coordinateCubePi (Fin 3)) := by
      change volume ((WithLp.toLp 2) ⁻¹' ((WithLp.toLp 2) '' coordinateCubePi (Fin 3))) = _
      rw [Set.preimage_image_eq _ (WithLp.toLp_injective 2)]
    _ = 1 := by
      rw [coordinateCubePi, MeasureTheory.volume_pi_pi]
      simp [Real.volume_Icc]

/-- The horizontal section of `K` at height `z`. -/
noncomputable def horizontalSection (K : Set E3) (z : ℝ) : Set E2 :=
  (fun w : E2 => splitE3.symm (w, z)) ⁻¹' K

/-- Every horizontal section of a measurable set is measurable. -/
theorem measurableSet_horizontalSection {K : Set E3} (hK : MeasurableSet K) (z : ℝ) :
    MeasurableSet (horizontalSection K z) := by
  apply hK.preimage
  exact splitE3.symm.measurable.comp (measurable_id.prodMk measurable_const)

private theorem splitE3_image_measurable {K : Set E3} (hK : MeasurableSet K) :
    MeasurableSet (splitE3 '' K) := by
  rw [show splitE3 '' K = splitE3.symm ⁻¹' K from by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hyx : splitE3.symm y = x := by rw [← hxy, splitE3.symm_apply_apply]
      simpa [hyx] using hx
    · intro hy
      exact ⟨splitE3.symm y, hy, splitE3.apply_symm_apply y⟩]
  exact hK.preimage splitE3.symm.measurable

private theorem splitE3_slice_eq_horizontalSection (K : Set E3) (z : ℝ) :
    {w : E2 | (w, z) ∈ splitE3 '' K} = horizontalSection K z := by
  ext w
  change ((∃ x ∈ K, splitE3 x = (w, z)) ↔ splitE3.symm (w, z) ∈ K)
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hx' : splitE3.symm (w, z) = x := by rw [← hxy, splitE3.symm_apply_apply]
    simpa [hx'] using hx
  · intro hx
    exact ⟨splitE3.symm (w, z), hx, splitE3.apply_symm_apply (w, z)⟩

/-- Volume in `E3` is the ENNReal integral of the planar volumes of its
horizontal sections. -/
theorem volume_eq_lintegral_horizontalSection {K : Set E3} (hK : MeasurableSet K) :
    volume K = ∫⁻ z : ℝ, volume (horizontalSection K z) ∂(volume : Measure ℝ) := by
  let S := splitE3 '' K
  have hS : MeasurableSet S := splitE3_image_measurable hK
  calc
    volume K = volume (splitE3 ⁻¹' S) := by
      simp [S, Set.preimage_image_eq _ splitE3.injective]
    _ = (volume.prod volume) S :=
      (measurePreserving_splitE3).measure_preimage hS.nullMeasurableSet
    _ = ∫⁻ z : ℝ, volume {w : E2 | (w, z) ∈ S} ∂(volume : Measure ℝ) := by
      rw [Measure.prod_apply_symm hS]
      rfl
    _ = ∫⁻ z : ℝ, volume (horizontalSection K z) ∂(volume : Measure ℝ) := by
      congr 1
      funext z
      rw [splitE3_slice_eq_horizontalSection]

/-- A horizontal section of the open unit ball is the planar disk cut out by
the corresponding residual squared radius. -/
theorem horizontalSection_unitBall_eq (z : ℝ) :
    horizontalSection (Metric.ball (0 : E3) 1) z =
      {w : E2 | ‖w‖ ^ 2 < 1 - z ^ 2} := by
  ext w
  change dist (splitE3.symm (w, z)) 0 < 1 ↔ ‖w‖ ^ 2 < 1 - z ^ 2
  rw [dist_eq_norm, sub_zero]
  have hsplit := splitE3_norm_sq (splitE3.symm (w, z))
  simp only [splitE3.apply_symm_apply] at hsplit
  have hn : 0 ≤ ‖splitE3.symm (w, z)‖ := norm_nonneg _
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith [sq_nonneg (‖splitE3.symm (w, z)‖ - 1)]

end Geodesy.Spherical
