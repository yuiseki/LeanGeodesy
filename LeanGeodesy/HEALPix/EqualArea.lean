import LeanGeodesy.HEALPix.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The HEALPix projection is equal-area

Areas on the sphere are measured in the coordinates `(λ, z)`, `z = sin φ`.
By Archimedes' hat-box theorem these coordinates are area-preserving: the
area element of the unit sphere, `cos φ dφ dλ`, becomes `dz dλ`
(`sphereArea_eq_volume_image`: for every measurable set of longitudes and
latitudes, the integral of `cos φ` over it is the Lebesgue measure of its
image in `(λ, z)`; `sphereArea_preimage`: every measurable set of the cylinder
`|z| < 1` comes from a set of the sphere with that area).

The HEALPix projection scales Lebesgue measure by exactly `3π/8` everywhere:

* in the equatorial zone it is linear, with Jacobian matrix `[[1, 0], [0, 3π/8]]`;
* on each polar quarter it is smooth, with Jacobian determinant
  `σ · (3π / (8σ)) = 3π/8` (`det_npDeriv`, `det_spDeriv`): Collignon's
  projection compresses longitudes by `σ` and stretches `z` by `1/σ`.

Cutting the cylinder into the equatorial zone and the polar quarters
(countably many, `piece`) and using the change of variables formula on each
gives the theorem:

* `volume_image_proj`: for every measurable set `s` of the cylinder,
  `area(proj '' s) = 3π/8 · area(s)`.
* `volume_cyl_preimage`: for every measurable set `T` of the plane, the part
  of the sphere drawn inside `T` has area `8/(3π) · area(T ∩ Stair)`.
* `volume_dom`, `volume_image_dom`: one turn of the cylinder has area `4π`
  (the sphere's), and its image has area `3π²/2`.
-/

namespace Geodesy.HEALPix

open Real MeasureTheory Set Function

noncomputable section

/-- The coordinate plane. -/
abbrev R2 := Fin 2 → ℝ

/-! ### Two-by-two linear maps -/

/-- The linear map with matrix `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℝ) : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![a, b; c, d])

theorem det_mat2 (a b c d : ℝ) : (mat2 a b c d).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, mat2, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_fin_two_of]

/-- The linear form `v ↦ a v₀ + b v₁`. -/
def row (a b : ℝ) : R2 →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

@[simp] theorem row_apply (a b : ℝ) (v : R2) : row a b v = a * v 0 + b * v 1 := by
  simp [row]

theorem hasFDerivAt_coord (i : Fin 2) (p : R2) :
    HasFDerivAt (fun q : R2 => q i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) p :=
  hasFDerivAt_apply i p

theorem measurable_coord (i : Fin 2) : Measurable fun p : R2 => p i := measurable_pi_apply i

theorem measurable_abs_z : Measurable fun p : R2 => |p 1| :=
  continuous_abs.measurable.comp (measurable_coord 1)

theorem hasFDerivAt_vec2 {F G : R2 → ℝ} {a b c d : ℝ} {p : R2}
    (hF : HasFDerivAt F (row a b) p) (hG : HasFDerivAt G (row c d) p) :
    HasFDerivAt (fun q => ![F q, G q]) (mat2 a b c d) p := by
  have h := (hasFDerivAt_pi (φ := ![F, G]) (φ' := ![row a b, row c d]) (x := p)).2 (by
    intro i
    fin_cases i
    · simpa using hF
    · simpa using hG)
  have e1 : (fun q => ![F q, G q]) = fun x i => (![F, G] : Fin 2 → R2 → ℝ) i x := by
    funext q i
    fin_cases i <;> rfl
  have e2 : mat2 a b c d = ContinuousLinearMap.pi ![row a b, row c d] := by
    ext v i
    fin_cases i <;>
      simp [mat2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e1, e2]
  exact h

/-- **Change of variables with a constant Jacobian.** -/
theorem volume_image_eq {s : Set R2} {f : R2 → R2} {f' : R2 → R2 →L[ℝ] R2} {c : ℝ}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s)
    (hc : ∀ x ∈ s, |(f' x).det| = c) : volume (f '' s) = ENNReal.ofReal c * volume s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs hf' hf,
    setLIntegral_congr_fun hs (g := fun _ => ENNReal.ofReal c) (fun x hx => by
      simp only [hc x hx]),
    setLIntegral_const]

/-! ### The pieces -/

/-- The equatorial zone, and the polar quarters `k` in the north (`true`) and
the south (`false`). -/
def piece : Option (Bool × ℤ) → Set R2
  | none => {p | |p 1| ≤ 2 / 3}
  | some (true, k) => {p | 2 / 3 < p 1 ∧ p 1 < 1 ∧ facet (p 0) = k}
  | some (false, k) => {p | -1 < p 1 ∧ p 1 < -(2 / 3) ∧ facet (p 0) = k}

theorem measurable_facet : Measurable fun p : R2 => facet (p 0) :=
  ((measurable_pi_apply 0).div_const _).floor

theorem measurableSet_piece (i : Option (Bool × ℤ)) : MeasurableSet (piece i) := by
  have hf : ∀ k : ℤ, MeasurableSet {p : R2 | facet (p 0) = k} := fun k =>
    measurable_facet (measurableSet_singleton k)
  have h1 : Measurable fun p : R2 => p 1 := measurable_coord 1
  rcases i with _ | ⟨_ | _, k⟩
  · exact measurableSet_le measurable_abs_z measurable_const
  · exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt h1 measurable_const).inter
      (hf k))
  · exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt h1 measurable_const).inter
      (hf k))

theorem exists_piece {p : R2} (hp : p ∈ Cyl) : ∃ i, p ∈ piece i := by
  have hz : |p 1| < 1 := hp
  rcases le_or_gt |p 1| (2 / 3) with h | h
  · exact ⟨none, h⟩
  · rcases abs_cases (p 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨some (true, facet (p 0)), ?_, ?_, rfl⟩ <;> linarith
    · refine ⟨some (false, facet (p 0)), ?_, ?_, rfl⟩ <;> linarith

theorem piece_subset_cyl (i : Option (Bool × ℤ)) : piece i ⊆ Cyl := by
  intro p hp
  show |p 1| < 1
  rcases i with _ | ⟨_ | _, k⟩
  · have : |p 1| ≤ 2 / 3 := hp; linarith
  · obtain ⟨h1, h2, -⟩ := hp; rw [abs_lt]; constructor <;> linarith
  · obtain ⟨h1, h2, -⟩ := hp; rw [abs_lt]; constructor <;> linarith

theorem pairwise_disjoint_piece : Pairwise (Disjoint on piece) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro p hi hj
  rcases i with _ | ⟨_ | _, k⟩ <;> rcases j with _ | ⟨_ | _, l⟩
  · exact hij rfl
  · have : |p 1| ≤ 2 / 3 := hi; rw [abs_le] at this; linarith [hj.2.1]
  · have : |p 1| ≤ 2 / 3 := hi; rw [abs_le] at this; linarith [hj.1]
  · have : |p 1| ≤ 2 / 3 := hj; rw [abs_le] at this; linarith [hi.2.1]
  · exact hij (by rw [← hi.2.2, ← hj.2.2])
  · linarith [hi.2.1, hj.1]
  · have : |p 1| ≤ 2 / 3 := hj; rw [abs_le] at this; linarith [hi.1]
  · linarith [hi.1, hj.2.1]
  · exact hij (by rw [← hi.2.2, ← hj.2.2])

/-! ### The smooth formulas and their Jacobians -/

/-- The equatorial formula. -/
def eqMap (p : R2) : R2 := ![p 0, 3 * π / 8 * p 1]

/-- The northern polar formula on the quarter `k`. -/
def npMap (k : ℤ) (p : R2) : R2 :=
  ![center k + (p 0 - center k) * √(3 * (1 - p 1)), π / 4 * (2 - √(3 * (1 - p 1)))]

/-- The southern polar formula on the quarter `k`. -/
def spMap (k : ℤ) (p : R2) : R2 :=
  ![center k + (p 0 - center k) * √(3 * (1 + p 1)), -(π / 4 * (2 - √(3 * (1 + p 1))))]

theorem eqOn_eqMap : EqOn proj eqMap (piece none) := by
  intro p hp
  have h : |p 1| ≤ 2 / 3 := hp
  funext i
  fin_cases i
  · show projX (p 0) (p 1) = p 0
    exact projX_eq h
  · show projY (p 1) = 3 * π / 8 * p 1
    exact projY_eq h

theorem eqOn_npMap (k : ℤ) : EqOn proj (npMap k) (piece (some (true, k))) := by
  intro p hp
  obtain ⟨h1, h2, hk⟩ := hp
  have habs : |p 1| = p 1 := abs_of_pos (by linarith)
  have hs : sigma (p 1) = √(3 * (1 - p 1)) := by rw [sigma, habs]
  have hn : ¬ |p 1| ≤ 2 / 3 := by rw [habs]; linarith
  funext i
  fin_cases i
  · show projX (p 0) (p 1) = center k + (p 0 - center k) * √(3 * (1 - p 1))
    rw [projX_polar hn, hk, hs]
  · show projY (p 1) = π / 4 * (2 - √(3 * (1 - p 1)))
    rw [projY, ite_eq_right hn, ite_eq_left (by linarith), hs]

theorem eqOn_spMap (k : ℤ) : EqOn proj (spMap k) (piece (some (false, k))) := by
  intro p hp
  obtain ⟨h1, h2, hk⟩ := hp
  have habs : |p 1| = -p 1 := abs_of_neg (by linarith)
  have hs : sigma (p 1) = √(3 * (1 + p 1)) := by rw [sigma, habs, sub_neg_eq_add]
  have hn : ¬ |p 1| ≤ 2 / 3 := by rw [habs]; linarith
  funext i
  fin_cases i
  · show projX (p 0) (p 1) = center k + (p 0 - center k) * √(3 * (1 + p 1))
    rw [projX_polar hn, hk, hs]
  · show projY (p 1) = -(π / 4 * (2 - √(3 * (1 + p 1))))
    rw [projY, ite_eq_right hn, ite_eq_right (by linarith), hs]

theorem hasFDerivAt_eqMap (p : R2) : HasFDerivAt eqMap (mat2 1 0 0 (3 * π / 8)) p := by
  apply hasFDerivAt_vec2
  · exact (hasFDerivAt_coord 0 p).congr_fderiv (by ext v; simp)
  · exact ((hasFDerivAt_coord 1 p).const_mul (3 * π / 8)).congr_fderiv (by ext v; simp)

/-- The Jacobian matrix of the northern formula. -/
def npDeriv (k : ℤ) (p : R2) : R2 →L[ℝ] R2 :=
  mat2 (√(3 * (1 - p 1))) ((p 0 - center k) * (-3 / (2 * √(3 * (1 - p 1))))) 0
    (-(π / 4) * (-3 / (2 * √(3 * (1 - p 1)))))

/-- The Jacobian matrix of the southern formula. -/
def spDeriv (k : ℤ) (p : R2) : R2 →L[ℝ] R2 :=
  mat2 (√(3 * (1 + p 1))) ((p 0 - center k) * (3 / (2 * √(3 * (1 + p 1))))) 0
    (π / 4 * (3 / (2 * √(3 * (1 + p 1)))))

theorem hasFDerivAt_npMap (k : ℤ) {p : R2} (hp : p 1 < 1) :
    HasFDerivAt (npMap k) (npDeriv k p) p := by
  have harg : 3 * (1 - p 1) ≠ 0 := by intro h; linarith
  have hsq : HasFDerivAt (fun q : R2 => √(3 * (1 - q 1)))
      ((1 / (2 * √(3 * (1 - p 1)))) • ((3 : ℝ) • ((0 : R2 →L[ℝ] ℝ) -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))) p := by
    have := (((hasFDerivAt_const (1 : ℝ) p).sub (hasFDerivAt_coord 1 p)).const_smul
      (3 : ℝ))
    exact (this.congr_fderiv rfl).sqrt harg |>.congr_fderiv (by simp)
  unfold npMap npDeriv
  apply hasFDerivAt_vec2
  · have := (((hasFDerivAt_coord 0 p).sub_const (center k)).mul hsq).const_add (center k)
    refine this.congr_fderiv ?_
    ext v
    simp
    ring
  · have := ((hasFDerivAt_const (2 : ℝ) p).sub hsq).const_mul (π / 4)
    refine this.congr_fderiv ?_
    ext v
    simp
    ring

theorem hasFDerivAt_spMap (k : ℤ) {p : R2} (hp : -1 < p 1) :
    HasFDerivAt (spMap k) (spDeriv k p) p := by
  have harg : 3 * (1 + p 1) ≠ 0 := by intro h; linarith
  have hsq : HasFDerivAt (fun q : R2 => √(3 * (1 + q 1)))
      ((1 / (2 * √(3 * (1 + p 1)))) • ((3 : ℝ) • ((0 : R2 →L[ℝ] ℝ) +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))) p := by
    have := (((hasFDerivAt_const (1 : ℝ) p).add (hasFDerivAt_coord 1 p)).const_smul
      (3 : ℝ))
    exact (this.congr_fderiv rfl).sqrt harg |>.congr_fderiv (by simp)
  unfold spMap spDeriv
  apply hasFDerivAt_vec2
  · have := (((hasFDerivAt_coord 0 p).sub_const (center k)).mul hsq).const_add (center k)
    refine this.congr_fderiv ?_
    ext v
    simp
    ring
  · have := (((hasFDerivAt_const (2 : ℝ) p).sub hsq).const_mul (π / 4)).neg
    refine this.congr_fderiv ?_
    ext v
    simp
    ring

/-- **Collignon's quarter keeps areas up to `3π/8`**: the Jacobian determinant
of the northern formula is `σ · (π/4) · 3/(2σ) = 3π/8`. -/
theorem det_npDeriv (k : ℤ) {p : R2} (hp : p 1 < 1) : (npDeriv k p).det = 3 * π / 8 := by
  have hs : 0 < √(3 * (1 - p 1)) := sqrt_pos.2 (by linarith)
  rw [npDeriv, det_mat2]
  field_simp
  ring

theorem det_spDeriv (k : ℤ) {p : R2} (hp : -1 < p 1) : (spDeriv k p).det = 3 * π / 8 := by
  have hs : 0 < √(3 * (1 + p 1)) := sqrt_pos.2 (by linarith)
  rw [spDeriv, det_mat2]
  field_simp
  ring

/-- On every piece the projection is given by a smooth formula with Jacobian
determinant `3π/8`. -/
theorem piece_smooth (i : Option (Bool × ℤ)) :
    ∃ g : R2 → R2, ∃ g' : R2 → R2 →L[ℝ] R2, EqOn proj g (piece i) ∧
      ∀ p ∈ piece i, HasFDerivAt g (g' p) p ∧ |(g' p).det| = 3 * π / 8 := by
  have h38 : |3 * π / 8| = 3 * π / 8 := abs_of_pos (by positivity)
  rcases i with _ | ⟨_ | _, k⟩
  · refine ⟨eqMap, fun _ => mat2 1 0 0 (3 * π / 8), eqOn_eqMap, fun p _ =>
      ⟨hasFDerivAt_eqMap p, ?_⟩⟩
    rw [det_mat2]; simpa using h38
  · refine ⟨spMap k, spDeriv k, eqOn_spMap k, fun p hp => ⟨hasFDerivAt_spMap k hp.1, ?_⟩⟩
    rw [det_spDeriv k hp.1, h38]
  · refine ⟨npMap k, npDeriv k, eqOn_npMap k, fun p hp => ⟨hasFDerivAt_npMap k hp.2.1, ?_⟩⟩
    rw [det_npDeriv k hp.2.1, h38]

theorem piece_image {s : Set R2} (hs : MeasurableSet s) (i : Option (Bool × ℤ)) :
    MeasurableSet (proj '' (s ∩ piece i)) ∧
      volume (proj '' (s ∩ piece i)) = ENNReal.ofReal (3 * π / 8) * volume (s ∩ piece i) := by
  obtain ⟨g, g', heq, hg⟩ := piece_smooth i
  have hm : MeasurableSet (s ∩ piece i) := hs.inter (measurableSet_piece i)
  have hd : ∀ p ∈ s ∩ piece i, HasFDerivWithinAt proj (g' p) (s ∩ piece i) p := fun p hp =>
    ((hg p hp.2).1.hasFDerivWithinAt).congr (heq.mono inter_subset_right) (heq hp.2)
  have hinj : InjOn proj (s ∩ piece i) :=
    injOn_proj.mono (inter_subset_right.trans (piece_subset_cyl i))
  exact ⟨measurable_image_of_fderivWithin hm hd hinj,
    volume_image_eq hm hd hinj fun p hp => (hg p hp.2).2⟩

/-! ### The theorem -/

/-- **The HEALPix projection is equal-area**: it multiplies the area of every
measurable set of the cylinder by `3π/8`. -/
theorem volume_image_proj {s : Set R2} (hs : MeasurableSet s) (hsC : s ⊆ Cyl) :
    volume (proj '' s) = ENNReal.ofReal (3 * π / 8) * volume s := by
  have hcover : s = ⋃ i, s ∩ piece i := by
    ext p
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hp => (exists_piece (hsC hp)).imp fun i hi => ⟨hp, hi⟩,
      fun ⟨_, hp, _⟩ => hp⟩
  have hdisj : Pairwise (Disjoint on fun i => s ∩ piece i) := fun i j hij =>
    (pairwise_disjoint_piece hij).mono inter_subset_right inter_subset_right
  have hdisjI : Pairwise (Disjoint on fun i => proj '' (s ∩ piece i)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty,
      ← injOn_proj.image_inter (inter_subset_left.trans hsC) (inter_subset_left.trans hsC),
      Set.disjoint_iff_inter_eq_empty.1 (hdisj hij), Set.image_empty]
  have hvs : volume s = ∑' i, volume (s ∩ piece i) := by
    conv_lhs => rw [hcover]
    exact measure_iUnion hdisj fun i => hs.inter (measurableSet_piece i)
  rw [hcover, Set.image_iUnion, measure_iUnion hdisjI fun i => (piece_image hs i).1, ← hcover,
    hvs, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (piece_image hs i).2

theorem measurable_proj : Measurable proj := by
  have h0 : Measurable fun p : R2 => p 0 := measurable_pi_apply 0
  have h1 : Measurable fun p : R2 => p 1 := measurable_pi_apply 1
  have hc : Measurable fun p : R2 => center (facet (p 0)) :=
    (measurable_of_countable center).comp measurable_facet
  have hsig : Measurable fun p : R2 => sigma (p 1) :=
    continuous_sqrt.measurable.comp ((measurable_const.sub measurable_abs_z).const_mul 3)
  have hz : MeasurableSet {p : R2 | |p 1| ≤ 2 / 3} := measurableSet_le measurable_abs_z measurable_const
  apply Measurable.of_eval
  intro i
  fin_cases i
  · show Measurable fun p : R2 => projX (p 0) (p 1)
    unfold projX
    exact Measurable.ite hz h0 (hc.add ((h0.sub hc).mul hsig))
  · show Measurable fun p : R2 => projY (p 1)
    unfold projY
    refine Measurable.ite hz (h1.const_mul _) (Measurable.ite
      (measurableSet_lt measurable_const h1) ?_ ?_)
    · exact (measurable_const.sub hsig).const_mul _
    · exact ((measurable_const.sub hsig).const_mul _).neg

/-- **The area of the part of the sphere drawn inside a plane region `T`** is
`8/(3π)` times the area of `T` within the image. -/
theorem volume_cyl_preimage {T : Set R2} (hT : MeasurableSet T) :
    volume (Cyl ∩ proj ⁻¹' T) = ENNReal.ofReal (8 / (3 * π)) * volume (T ∩ Stair) := by
  have hC : MeasurableSet Cyl := measurableSet_lt measurable_abs_z measurable_const
  have h := volume_image_proj (hC.inter (measurable_proj hT)) inter_subset_left
  rw [Set.image_inter_preimage, image_proj, Set.inter_comm] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 8 / (3 * π) * (3 * π / 8) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-! ### One turn of the cylinder -/

/-- One turn of the cylinder: the sphere without its poles, with longitudes in
`[0, 2π)`. -/
def Dom : Set R2 := {p | 0 ≤ p 0 ∧ p 0 < 2 * π ∧ |p 1| < 1}

theorem dom_eq_pi : Dom = Set.univ.pi ![Ico 0 (2 * π), Ioo (-1) 1] := by
  ext p
  simp only [Dom, Set.mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_Ico, mem_Ioo, abs_lt]
  tauto

theorem measurableSet_dom : MeasurableSet Dom := by
  rw [dom_eq_pi]
  exact MeasurableSet.univ_pi fun i => by fin_cases i <;> simp [measurableSet_Ico, measurableSet_Ioo]

theorem dom_subset_cyl : Dom ⊆ Cyl := fun _ hp => hp.2.2

/-- One turn of the cylinder has area `4π`, the area of the unit sphere. -/
theorem volume_dom : volume Dom = ENNReal.ofReal (4 * π) := by
  rw [dom_eq_pi, volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ico, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by linarith [pi_pos])]
  congr 1
  ring

/-- Its HEALPix image has area `3π/8 · 4π = 3π²/2`, twelve squares of area
`π²/8`. -/
theorem volume_image_dom : volume (proj '' Dom) = ENNReal.ofReal (3 * π ^ 2 / 2) := by
  rw [volume_image_proj measurableSet_dom dom_subset_cyl, volume_dom,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### Archimedes: `(λ, z)` keeps the sphere's areas -/

/-- From longitude and latitude to longitude and `z = sin φ`. -/
def arch (p : R2) : R2 := ![p 0, sin (p 1)]

/-- Longitudes and latitudes strictly between the poles. -/
def Strip : Set R2 := {p | |p 1| < π / 2}

/-- The area of a set of longitudes and latitudes on the unit sphere: the
integral of the area element `cos φ`. -/
def sphereArea (s : Set R2) : ENNReal := ∫⁻ p in s, ENNReal.ofReal (cos (p 1))

theorem hasFDerivAt_arch (p : R2) : HasFDerivAt arch (mat2 1 0 0 (cos (p 1))) p := by
  refine hasFDerivAt_vec2 (F := fun q => q 0) (G := fun q => sin (q 1)) (a := 1) (b := 0) (c := 0)
    (d := cos (p 1)) ?_ ?_
  · exact (hasFDerivAt_coord 0 p).congr_fderiv (by ext v; simp)
  · refine ((hasDerivAt_sin (p 1)).comp_hasFDerivAt p (hasFDerivAt_coord 1 p)).congr_fderiv ?_
    ext v
    simp [mul_comm]

theorem injOn_arch : InjOn arch Strip := by
  intro p hp q hq h
  have h0 : p 0 = q 0 := congrFun h 0
  have h1 : sin (p 1) = sin (q 1) := congrFun h 1
  have hp' : |p 1| < π / 2 := hp
  have hq' : |q 1| < π / 2 := hq
  rw [abs_lt] at hp' hq'
  have := injOn_sin ⟨hp'.1.le, hp'.2.le⟩ ⟨hq'.1.le, hq'.2.le⟩ h1
  funext i
  fin_cases i
  · exact h0
  · exact this

/-- **Archimedes' hat-box theorem**: the sphere's area of a measurable set of
longitudes and latitudes is the Lebesgue measure of its image in `(λ, z)`. -/
theorem sphereArea_eq_volume_image {s : Set R2} (hs : MeasurableSet s) (hS : s ⊆ Strip) :
    sphereArea s = volume (arch '' s) := by
  rw [sphereArea, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun p _ => (hasFDerivAt_arch p).hasFDerivWithinAt) (injOn_arch.mono hS)]
  refine setLIntegral_congr_fun hs fun p hp => ?_
  have hp' : |p 1| < π / 2 := hS hp
  rw [abs_lt] at hp'
  simp only [det_mat2]
  rw [one_mul, mul_zero, sub_zero, abs_of_pos (cos_pos_of_mem_Ioo hp')]

theorem image_arch : arch '' Strip = Cyl := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : |p 1| < π / 2 := hp
    rw [abs_lt] at hp'
    show |sin (p 1)| < 1
    rw [abs_lt]
    constructor
    · have := sin_lt_sin_of_lt_of_le_pi_div_two (le_refl (-(π / 2))) hp'.2.le hp'.1
      rwa [sin_neg, sin_pi_div_two] at this
    · have := sin_lt_sin_of_lt_of_le_pi_div_two hp'.1.le (le_refl (π / 2)) hp'.2
      rwa [sin_pi_div_two] at this
  · intro hq
    have hq' : |q 1| < 1 := hq
    rw [abs_lt] at hq'
    refine ⟨![q 0, arcsin (q 1)], ?_, ?_⟩
    · show |arcsin (q 1)| < π / 2
      rw [abs_lt]
      exact ⟨neg_pi_div_two_lt_arcsin.2 hq'.1, arcsin_lt_pi_div_two.2 hq'.2⟩
    · funext i
      fin_cases i
      · rfl
      · show sin (arcsin (q 1)) = q 1
        exact sin_arcsin hq'.1.le hq'.2.le

theorem measurable_arch : Measurable arch := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_pi_apply 0
  · exact continuous_sin.measurable.comp (measurable_pi_apply 1)

/-- Every measurable set `P` of the cylinder is the `(λ, z)` image of a set of
longitudes and latitudes whose area on the sphere is the Lebesgue measure of
`P`. -/
theorem sphereArea_preimage {P : Set R2} (hP : MeasurableSet P) (hPC : P ⊆ Cyl) :
    sphereArea (Strip ∩ arch ⁻¹' P) = volume P := by
  have hS : MeasurableSet Strip := measurableSet_lt measurable_abs_z measurable_const
  rw [sphereArea_eq_volume_image (hS.inter (measurable_arch hP)) inter_subset_left,
    Set.image_inter_preimage, image_arch, Set.inter_eq_right.2 hPC]

end

end Geodesy.HEALPix
