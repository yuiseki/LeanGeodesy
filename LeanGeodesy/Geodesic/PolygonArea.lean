import LeanGeodesy.AuthalicLatitude
import LeanGeodesy.Geodesic.AuxiliarySphere
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The area of a polygon on the ellipsoid

Programs compute the area of a polygon on the ellipsoid by one integral for each side: the area between the side
and the equator. This file proves that the sum is the area inside, for sides of any shape that are graphs over
the longitude; geodesics that are not meridians are of this kind, and sides along a meridian add nothing.

A side runs from the longitude `μ i` to `ν i` at the latitude `f i x`. `bandHeight φ = ∫₀^φ M N cos` is the area
between the equator and the latitude `φ` for each radian of longitude. `crossings` counts the sides that pass
north of a point, `+1` eastward and `-1` westward.

* `integral_crossings`: **the integral of the number of crossings over the ellipsoid is the sum of the integrals
  of the sides, and `bandHeight (π / 2)` times the total change of longitude.**
* `ringArea_eq`: **for a closed ring that runs around each point of `D` once, clockwise, and around no other,
  the sum is the area of `D`**; counterclockwise it is minus the area (`ringArea_eq_neg`).
* `ringArea_around_pole`: **a ring once around a pole changes the longitude by `2 π`, and half of the area of
  the ellipsoid has to be added.**
* `ringArea_between`: the simplest case, the region between two curves, without assumption on crossings.
* `exists_latitude`: **a geodesic that is not a meridian is a graph over the longitude.**
* `sideArea_geodesic`: for a geodesic the integral of a side, with the arc `σ` on the auxiliary sphere as
  variable.
* `ellipsoidArea_sdiff_holes`: the area with holes.

Longitudes are unwrapped. That a given simple ring has the crossing numbers assumed is not proved here.
-/

namespace Geodesy.PolygonArea

open Real MeasureTheory Set HEALPix

variable (E : ReferenceEllipsoid)

/-- The area element for each radian of longitude and latitude. -/
noncomputable def density (φ : ℝ) : ℝ := E.meridianRadius φ * E.primeVerticalRadius φ * cos φ

/-- The area between the equator and the latitude `φ` for each radian of longitude. -/
noncomputable def bandHeight (φ : ℝ) : ℝ := E.authalicRadius ^ 2 * E.authalicSin (sin φ)

theorem density_eq (φ : ℝ) :
    density E φ = E.a ^ 2 * (1 - E.e2) / (1 - E.e2 * sin φ ^ 2) ^ 2 * cos φ := by
  rw [density, E.meridianRadius_mul_primeVertical]

theorem continuous_density : Continuous (density E) := by
  have : density E = fun φ => E.a ^ 2 * (1 - E.e2) / (1 - E.e2 * sin φ ^ 2) ^ 2 * cos φ := funext (density_eq E)
  rw [this]
  exact (continuous_const.div (by fun_prop) fun φ => pow_ne_zero 2 (E.one_sub_e2_sin_sq_pos φ).ne').mul
    continuous_cos

theorem density_nonneg {φ : ℝ} (h : φ ∈ Icc (-(π / 2)) (π / 2)) : 0 ≤ density E φ := by
  rw [density_eq]
  have := E.one_sub_e2_pos
  have := cos_nonneg_of_mem_Icc h
  positivity

theorem hasDerivAt_bandHeight (φ : ℝ) : HasDerivAt (bandHeight E) (density E φ) φ :=
  E.hasDerivAt_authalic_height φ

theorem continuous_bandHeight : Continuous (bandHeight E) :=
  continuous_iff_continuousAt.mpr fun φ => (hasDerivAt_bandHeight E φ).continuousAt

theorem bandHeight_neg (φ : ℝ) : bandHeight E (-φ) = -bandHeight E φ := by
  rw [bandHeight, bandHeight, sin_neg, ReferenceEllipsoid.authalicSin, ReferenceEllipsoid.authalicSin,
    E.authalicQ_neg]; ring

theorem integral_density (α β : ℝ) : ∫ φ in α..β, density E φ = bandHeight E β - bandHeight E α :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_bandHeight E φ)
    ((continuous_density E).intervalIntegrable _ _)

/-! ## One side -/

/-- The points south of a side over the longitudes from `a` to `b`. -/
def below (a b : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc a b ∧ -(π / 2) < p.2 ∧ p.2 < f p.1}

section Side

variable {f : ℝ → ℝ} (hf : Continuous f) (hf' : ∀ x, f x ∈ Icc (-(π / 2)) (π / 2))
include hf

theorem measurableSet_below (a b : ℝ) : MeasurableSet (below a b f) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc a b} := measurable_fst measurableSet_Ioc
  have h2 : MeasurableSet {p : ℝ × ℝ | -(π / 2) < p.2} := measurableSet_lt measurable_const measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < f p.1} :=
    measurableSet_lt measurable_snd (hf.measurable.comp measurable_fst)
  exact h1.inter (h2.inter h3)

include hf'

theorem integrable_below (a b : ℝ) :
    Integrable ((below a b f).indicator fun p => density E p.2) (volume : Measure (ℝ × ℝ)) := by
  rw [integrable_indicator_iff (measurableSet_below hf a b)]
  have hsub : below a b f ⊆ Icc a b ×ˢ Icc (-(π / 2)) (π / 2) := fun p hp =>
    ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2.1.le, hp.2.2.le.trans (hf' _).2⟩
  exact (((continuous_density E).comp continuous_snd).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

theorem integral_below {a b : ℝ} (hab : a ≤ b) :
    ∫ p, (below a b f).indicator (fun p => density E p.2) p ∂(volume : Measure (ℝ × ℝ)) =
      ∫ x in a..b, (bandHeight E (f x) + bandHeight E (π / 2)) := by
  rw [Measure.volume_eq_prod, integral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact integrable_below E hf hf' a b), intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx]
    have e : (fun y => (below a b f).indicator (fun p => density E p.2) (x, y)) =
        (Ioo (-(π / 2)) (f x)).indicator (density E) := by
      funext y
      by_cases hy : y ∈ Ioo (-(π / 2)) (f x)
      · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ below a b f from ⟨hx, hy.1, hy.2⟩)]
      · rw [indicator_of_notMem hy, indicator_of_notMem fun h : (x, y) ∈ below a b f => hy ⟨h.2.1, h.2.2⟩]
    rw [e, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hf' x).1, integral_density, bandHeight_neg, sub_neg_eq_add]
  · rw [indicator_of_notMem hx]
    have e : (fun y => (below a b f).indicator (fun p => density E p.2) (x, y)) = fun _ => 0 :=
      funext fun y => indicator_of_notMem (fun h : (x, y) ∈ below a b f => hx h.1) _
    rw [e, integral_zero]

omit hf hf'

/-- `1` south of a side that runs east, `-1` south of one that runs west. -/
noncomputable def crossing (a b : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (below a b f).indicator (fun _ => 1) p - (below b a f).indicator (fun _ => 1) p

theorem below_eq_empty {a b : ℝ} (h : b ≤ a) (f : ℝ → ℝ) : below a b f = ∅ :=
  eq_empty_of_forall_notMem fun _ hp => absurd (hp.1.1.trans_le hp.1.2) (not_lt.mpr h)

theorem crossing_mul (a b : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : crossing a b f p * density E p.2 =
    (below a b f).indicator (fun p => density E p.2) p - (below b a f).indicator (fun p => density E p.2) p := by
  unfold crossing
  by_cases h1 : p ∈ below a b f <;> by_cases h2 : p ∈ below b a f <;> simp [h1, h2]

include hf hf'

theorem integrable_crossing (a b : ℝ) :
    Integrable (fun p => crossing a b f p * density E p.2) (volume : Measure (ℝ × ℝ)) := by
  simp only [crossing_mul]
  exact (integrable_below E hf hf' a b).sub (integrable_below E hf hf' b a)

theorem integral_crossing (a b : ℝ) :
    ∫ p, crossing a b f p * density E p.2 ∂(volume : Measure (ℝ × ℝ)) =
      (∫ x in a..b, bandHeight E (f x)) + (b - a) * bandHeight E (π / 2) := by
  have hi : ∀ a b, IntervalIntegrable (fun x => bandHeight E (f x)) volume a b := fun a b =>
    ((continuous_bandHeight E).comp hf).intervalIntegrable a b
  have h0 : ∀ a b : ℝ, ∫ x in a..b, (bandHeight E (f x) + bandHeight E (π / 2)) =
      (∫ x in a..b, bandHeight E (f x)) + (b - a) * bandHeight E (π / 2) := fun a b => by
    rw [intervalIntegral.integral_add (hi a b) intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
  simp only [crossing_mul]
  rw [integral_sub (integrable_below E hf hf' a b) (integrable_below E hf hf' b a)]
  rcases le_total a b with h | h
  · rw [integral_below E hf hf' h, below_eq_empty h, h0]; simp
  · rw [integral_below E hf hf' h, below_eq_empty h, h0, intervalIntegral.integral_symm]; simp; ring

end Side

/-! ## A ring -/

section Ring

variable {ι : Type*} [Fintype ι] {μ ν : ι → ℝ} {f : ι → ℝ → ℝ}

/-- How often the sides pass north of a point, eastward less westward. -/
noncomputable def crossings (μ ν : ι → ℝ) (f : ι → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∑ i, crossing (μ i) (ν i) (f i) p

/-- The sum of the areas between the sides and the equator. -/
noncomputable def ringArea (μ ν : ι → ℝ) (f : ι → ℝ → ℝ) : ℝ := ∑ i, ∫ x in μ i..ν i, bandHeight E (f i x)

variable (hf : ∀ i, Continuous (f i)) (hf' : ∀ i x, f i x ∈ Icc (-(π / 2)) (π / 2))
include hf hf'

theorem integrable_crossings :
    Integrable (fun p => crossings μ ν f p * density E p.2) (volume : Measure (ℝ × ℝ)) := by
  simp only [crossings, Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => integrable_crossing E (hf i) (hf' i) _ _

/-- **The integral of the number of crossings.** -/
theorem integral_crossings :
    ∫ p, crossings μ ν f p * density E p.2 ∂(volume : Measure (ℝ × ℝ)) =
      ringArea E μ ν f + (∑ i, (ν i - μ i)) * bandHeight E (π / 2) := by
  simp only [crossings, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_crossing E (hf i) (hf' i) _ _]
  simp only [integral_crossing E (hf _) (hf' _), Finset.sum_add_distrib, ringArea]

omit hf hf' in
/-- The area on the ellipsoid as an integral over longitude and latitude. -/
theorem ellipsoidArea_eq_integral {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD' : ∀ p ∈ D, p.2 ∈ Icc (-(π / 2)) (π / 2)) :
    (E.ellipsoidArea {q | (q 0, q 1) ∈ D}).toReal =
      ∫ p, D.indicator (fun p => density E p.2) p ∂(volume : Measure (ℝ × ℝ)) := by
  have hmp := volume_preserving_finTwoArrow ℝ
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (density E p.2) :=
    ((continuous_density E).measurable.comp measurable_snd).ennreal_ofReal
  have h1 : E.ellipsoidArea {q | (q 0, q 1) ∈ D} = ∫⁻ p in D, ENNReal.ofReal (density E p.2) := by
    rw [← hmp.setLIntegral_comp_preimage hD hm]; rfl
  rw [h1, integral_indicator hD, integral_eq_lintegral_of_nonneg_ae]
  · exact (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall fun p hp => density_nonneg E (hD' p hp))
  · exact ((continuous_density E).comp continuous_snd).aestronglyMeasurable

/-- The general form: crossings `k` inside `D` and `0` outside. -/
theorem mul_ellipsoidArea_eq {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD' : ∀ p ∈ D, p.2 ∈ Icc (-(π / 2)) (π / 2)) {k : ℝ}
    (hW : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), crossings μ ν f p = D.indicator (fun _ => k) p) :
    k * (E.ellipsoidArea {q | (q 0, q 1) ∈ D}).toReal =
      ringArea E μ ν f + (∑ i, (ν i - μ i)) * bandHeight E (π / 2) := by
  rw [← integral_crossings E hf hf', ellipsoidArea_eq_integral E hD hD', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hW] with p hp
  rw [hp]
  by_cases h : p ∈ D <;> simp [h]

/-- **A closed ring**: one that passes north of each point of `D` once more eastward than westward, and
equally often for the other points, has the area of `D` as its sum. -/
theorem ringArea_eq {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hD' : ∀ p ∈ D, p.2 ∈ Icc (-(π / 2)) (π / 2))
    (hclosed : ∑ i, (ν i - μ i) = 0)
    (hW : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), crossings μ ν f p = D.indicator (fun _ => 1) p) :
    ringArea E μ ν f = (E.ellipsoidArea {q | (q 0, q 1) ∈ D}).toReal := by
  have := mul_ellipsoidArea_eq E hf hf' hD hD' hW
  rw [hclosed] at this; linarith

/-- The other direction. -/
theorem ringArea_eq_neg {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD' : ∀ p ∈ D, p.2 ∈ Icc (-(π / 2)) (π / 2)) (hclosed : ∑ i, (ν i - μ i) = 0)
    (hW : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), crossings μ ν f p = D.indicator (fun _ => -1) p) :
    ringArea E μ ν f = -(E.ellipsoidArea {q | (q 0, q 1) ∈ D}).toReal := by
  have := mul_ellipsoidArea_eq E hf hf' hD hD' hW
  rw [hclosed] at this; linarith

/-- **A ring once around the poles, eastward**: the area south of it is the sum and half of the area of the
ellipsoid, `2 π · bandHeight (π / 2)`. -/
theorem ringArea_around_pole {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hD' : ∀ p ∈ D, p.2 ∈ Icc (-(π / 2)) (π / 2)) (hround : ∑ i, (ν i - μ i) = 2 * π)
    (hW : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), crossings μ ν f p = D.indicator (fun _ => 1) p) :
    (E.ellipsoidArea {q | (q 0, q 1) ∈ D}).toReal = ringArea E μ ν f + 2 * π * bandHeight E (π / 2) := by
  have := mul_ellipsoidArea_eq E hf hf' hD hD' hW
  rw [hround] at this; linarith

end Ring

/-- **The region between two curves**, the simplest ring: east along the upper curve, west along the lower. -/
theorem ringArea_between {a b : ℝ} {g h : ℝ → ℝ} (hab : a ≤ b) (hg : Continuous g) (hh : Continuous h)
    (hg' : ∀ x, g x ∈ Icc (-(π / 2)) (π / 2)) (hh' : ∀ x, h x ∈ Icc (-(π / 2)) (π / 2)) (hgh : ∀ x, g x ≤ h x)
    (hlow : ∀ x, -(π / 2) < g x) :
    ringArea E ![a, b] ![b, a] ![h, g] =
      (E.ellipsoidArea {q | (q 0, q 1) ∈ {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ g p.1 ≤ p.2 ∧ p.2 < h p.1}}).toReal := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ g p.1 ≤ p.2 ∧ p.2 < h p.1} :=
    (measurable_fst measurableSet_Ioc).inter ((measurableSet_le (hg.measurable.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd (hh.measurable.comp measurable_fst)))
  refine ringArea_eq E (by simp [Fin.forall_fin_two, hg, hh])
    (by rw [Fin.forall_fin_two]; exact ⟨hh', hg'⟩) hD
    (fun p hp => ⟨(hlow _).le.trans hp.2.1, hp.2.2.le.trans (hh' _).2⟩) (by simp [Fin.sum_univ_two]; ring)
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [crossings, Fin.sum_univ_two, crossing, Matrix.cons_val_zero, Matrix.cons_val_one,
    below_eq_empty hab, indicator_empty, sub_zero, zero_sub]
  by_cases h1 : p.1 ∈ Ioc a b
  · have e1 : p ∈ below a b h ↔ -(π / 2) < p.2 ∧ p.2 < h p.1 := ⟨fun q => q.2, fun q => ⟨h1, q⟩⟩
    have e2 : p ∈ below a b g ↔ -(π / 2) < p.2 ∧ p.2 < g p.1 := ⟨fun q => q.2, fun q => ⟨h1, q⟩⟩
    have e3 : p ∈ {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ g p.1 ≤ p.2 ∧ p.2 < h p.1} ↔ g p.1 ≤ p.2 ∧ p.2 < h p.1 :=
      ⟨fun q => q.2, fun q => ⟨h1, q⟩⟩
    have := hlow p.1
    have := hgh p.1
    by_cases c1 : p.2 < g p.1
    · have c3 : ¬ g p.1 ≤ p.2 := not_le.mpr c1
      rw [indicator_of_notMem fun q => c3 (e3.mp q).1]
      by_cases c4 : -(π / 2) < p.2
      · rw [indicator_of_mem (e1.mpr ⟨c4, by linarith⟩), indicator_of_mem (e2.mpr ⟨c4, c1⟩)]; ring
      · rw [indicator_of_notMem fun q => c4 (e1.mp q).1, indicator_of_notMem fun q => c4 (e2.mp q).1]; ring
    · have c3 : g p.1 ≤ p.2 := not_lt.mp c1
      rw [indicator_of_notMem fun q => c1 (e2.mp q).2]
      by_cases c2 : p.2 < h p.1
      · rw [indicator_of_mem (e1.mpr ⟨by linarith, c2⟩), indicator_of_mem (e3.mpr ⟨c3, c2⟩)]; ring
      · rw [indicator_of_notMem fun q => c2 (e1.mp q).2, indicator_of_notMem fun q => c2 (e3.mp q).2]; ring
  · rw [indicator_of_notMem fun q : p ∈ below a b h => h1 q.1, indicator_of_notMem fun q : p ∈ below a b g => h1 q.1,
      indicator_of_notMem fun q : p ∈ {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ g p.1 ≤ p.2 ∧ p.2 < h p.1} => h1 q.1]
    simp

/-- **The whole ellipsoid is twice that half.** -/
theorem ellipsoidArea_whole : (E.ellipsoidArea {q | (q 0, q 1) ∈ Ioc 0 (2 * π) ×ˢ Ioo (-(π / 2)) (π / 2)}).toReal =
    2 * (2 * π * bandHeight E (π / 2)) := by
  have hpi := pi_pos
  have hf : Continuous fun _ : ℝ => π / 2 := continuous_const
  have hf' : ∀ x : ℝ, (fun _ : ℝ => π / 2) x ∈ Icc (-(π / 2)) (π / 2) := fun _ => ⟨by linarith, le_rfl⟩
  have e : Ioc 0 (2 * π) ×ˢ Ioo (-(π / 2)) (π / 2) = below 0 (2 * π) fun _ => π / 2 := by
    ext p; simp [below, and_assoc]
  rw [e, ellipsoidArea_eq_integral E (measurableSet_below hf _ _) fun p hp => ⟨hp.2.1.le, hp.2.2.le⟩,
    integral_below E hf hf' (by positivity), intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## Holes -/

theorem ellipsoidArea_eq_withDensity {s : Set R2} (hs : MeasurableSet s) :
    E.ellipsoidArea s = (volume.withDensity fun p : R2 => ENNReal.ofReal (density E (p 1))) s :=
  (withDensity_apply _ hs).symm

/-- **A region without its holes**: the area less the areas of the holes, if these lie inside and are
disjoint. -/
theorem ellipsoidArea_sdiff_holes {κ : Type*} (t : Finset κ) {D : Set R2} {H : κ → Set R2} (hD : MeasurableSet D)
    (hH : ∀ k ∈ t, MeasurableSet (H k)) (hin : ∀ k ∈ t, H k ⊆ D)
    (hdis : (t : Set κ).PairwiseDisjoint H) (hfin : E.ellipsoidArea D ≠ ⊤) :
    (E.ellipsoidArea (D \ ⋃ k ∈ t, H k)).toReal =
      (E.ellipsoidArea D).toReal - ∑ k ∈ t, (E.ellipsoidArea (H k)).toReal := by
  have hU : MeasurableSet (⋃ k ∈ t, H k) := t.measurableSet_biUnion hH
  have hUD : ⋃ k ∈ t, H k ⊆ D := iUnion₂_subset hin
  rw [ellipsoidArea_eq_withDensity E hD] at hfin ⊢
  rw [ellipsoidArea_eq_withDensity E (hD.diff hU)]
  set m := volume.withDensity fun p : R2 => ENNReal.ofReal (density E (p 1))
  have hUf : m (⋃ k ∈ t, H k) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hUD)
  rw [measure_sdiff hUD hU.nullMeasurableSet hUf, ENNReal.toReal_sub_of_le (measure_mono hUD) hfin,
    measure_biUnion_finset hdis hH, ENNReal.toReal_sum fun k hk =>
      ne_top_of_le_ne_top hfin (measure_mono (hin k hk))]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [ellipsoidArea_eq_withDensity E (hH k hk)]

/-! ## Geodesic sides -/

section Geodesic

open AuxiliarySphere

variable {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)

/-- The sine of the geodetic latitude on the geodesic. -/
noncomputable def auxGeodeticSin (c σ : ℝ) : ℝ := E.a * auxSin c σ / auxSpeed E c σ

/-- The geodetic latitude on the geodesic. -/
noncomputable def auxLat (c σ : ℝ) : ℝ := arcsin (auxGeodeticSin E c σ)

include hcs hs

theorem auxGeodeticSin_mem (σ : ℝ) : auxGeodeticSin E c σ ∈ Ioo (-1 : ℝ) 1 := by
  have hb := E.b_pos
  have hC := (auxCos_sq hcs hs σ).2
  obtain ⟨hw2, hw⟩ := auxSpeed_sq E hcs hs σ
  rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one, auxGeodeticSin, div_pow, div_lt_one (by positivity), hw2, mul_pow]
  linarith [show 0 < E.b ^ 2 * auxCos c σ ^ 2 by positivity]

/-- It is the point of the curve: `auxPoint` has this geodetic latitude and the longitude `auxLon`. -/
theorem auxPoint_eq_ellipsoidPoint (σ : ℝ) :
    auxPoint E c s σ = E.ellipsoidPoint (auxLat E c σ) (auxLon E c s σ) := by
  have ha := E.a_pos
  have hb := E.b_pos
  obtain ⟨hC2, hC⟩ := auxCos_sq hcs hs σ
  obtain ⟨hw2, hw⟩ := auxSpeed_sq E hcs hs σ
  obtain ⟨h1, h2⟩ := auxGeodeticSin_mem E hcs hs σ
  have hsin : sin (auxLat E c σ) = E.a * auxSin c σ / auxSpeed E c σ := sin_arcsin h1.le h2.le
  have hcos : cos (auxLat E c σ) = E.b * auxCos c σ / auxSpeed E c σ := by
    rw [auxLat, cos_arcsin, sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity), auxGeodeticSin]
    field_simp
    linear_combination hw2
  have hN : E.primeVerticalRadius (auxLat E c σ) = E.a * auxSpeed E c σ / E.b := by
    rw [ReferenceEllipsoid.primeVerticalRadius, hsin]
    have : 1 - E.e2 * (E.a * auxSin c σ / auxSpeed E c σ) ^ 2 = (E.b / auxSpeed E c σ) ^ 2 := by
      have hb2 := E.b_sq
      have hS : auxSin c σ ^ 2 = 1 - auxCos c σ ^ 2 := by linarith
      rw [div_pow, div_pow, mul_pow, eq_div_iff (by positivity)]
      field_simp
      rw [hw2, hS]
      linear_combination (-(1 - auxCos c σ ^ 2)) * hb2
    rw [this, sqrt_sq (by positivity)]
    field_simp
  rw [auxPoint, ReferenceEllipsoid.ellipsoidPoint, hN, hcos, hsin]
  have hb2 := E.b_sq
  refine vec3_congr ?_ ?_ ?_
  · field_simp
  · field_simp
  · field_simp
    linear_combination auxSin c σ * hb2

/-- The longitude grows at least at the rate `|s| b / a`. -/
theorem le_deriv_auxLon (σ : ℝ) :
    |s| * E.b / E.a ≤ |s| * auxSpeed E c σ / (E.a * auxCos c σ ^ 2) := by
  have ha := E.a_pos
  have hb := E.b_pos
  have hba := E.b_le_a
  obtain ⟨hC2, hC⟩ := auxCos_sq hcs hs σ
  obtain ⟨hw2, hw⟩ := auxSpeed_sq E hcs hs σ
  have h1 : auxCos c σ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (auxSin c σ)]
  have h2 : E.b ≤ auxSpeed E c σ := by
    refine le_of_sq_le_sq ?_ hw.le
    rw [hw2]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hba 2) (sq_nonneg (auxSin c σ))]
  gcongr
  nlinarith

theorem exists_latitude_of_pos (hs0 : 0 < s) : ∃ f : ℝ → ℝ, Continuous f ∧
    ∀ σ, f (auxLon E c s σ) = auxLat E c σ := by
  have hk : 0 < s * E.b / E.a := div_pos (mul_pos hs0 E.b_pos) E.a_pos
  have hd := fun σ => hasDerivAt_auxLon E hcs hs σ
  have hle : ∀ σ, s * E.b / E.a ≤ s * auxSpeed E c σ / (E.a * auxCos c σ ^ 2) := fun σ => by
    have := le_deriv_auxLon E hcs hs σ
    rwa [abs_of_pos hs0] at this
  have hmono : StrictMono (auxLon E c s) := strictMono_of_deriv_pos fun σ => by
    rw [(hd σ).deriv]; exact hk.trans_le (hle σ)
  have hcont : Continuous (auxLon E c s) := continuous_iff_continuousAt.mpr fun σ => (hd σ).continuousAt
  have hg : Monotone fun σ => auxLon E c s σ - s * E.b / E.a * σ := by
    have hd' := fun σ => (hd σ).sub ((hasDerivAt_id σ).const_mul (s * E.b / E.a))
    refine monotone_of_deriv_nonneg (fun σ => (hd' σ).differentiableAt) fun σ => ?_
    have := (hd' σ).deriv
    simp only [Pi.sub_def, id] at this
    rw [this]; linarith [hle σ]
  have h0 : auxLon E c s 0 = 0 := intervalIntegral.integral_same
  have hsurj : Function.Surjective (auxLon E c s) := hcont.surjective
    (Filter.tendsto_atTop_mono' _ (Filter.eventually_ge_atTop 0 |>.mono fun σ h => by
      have := hg h; simp only [h0, mul_zero, sub_zero] at this; simp only [id]; linarith) (Filter.tendsto_id.const_mul_atTop hk))
    (Filter.tendsto_atBot_mono' _ (Filter.eventually_le_atBot 0 |>.mono fun σ h => by
      have := hg h; simp only [h0, mul_zero, sub_zero] at this; simp only [id]; linarith) (Filter.tendsto_id.const_mul_atBot hk))
  let e := hmono.orderIsoOfSurjective _ hsurj
  have hlat : Continuous (auxLat E c) := by
    refine continuous_arcsin.comp ((continuous_const.mul (continuous_const.mul continuous_sin)).div
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_auxSpeed E hcs hs t).continuousAt)
      fun t => (auxSpeed_sq E hcs hs t).2.ne')
  exact ⟨fun x => auxLat E c (e.symm x), hlat.comp e.symm.continuous, fun σ =>
    congrArg (auxLat E c) (e.symm_apply_apply σ)⟩

/-- **A geodesic that is not a meridian is a graph over the longitude**, so it can be a side. -/
theorem exists_latitude : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ σ, f (auxLon E c s σ) = auxLat E c σ := by
  rcases lt_or_gt_of_ne hs with h | h
  · obtain ⟨f, h1, h2⟩ := exists_latitude_of_pos E (c := c) (s := -s) (by rw [neg_sq]; exact hcs) (neg_ne_zero.mpr hs)
      (neg_pos.mpr h)
    refine ⟨fun x => f (-x), h1.comp continuous_neg, fun σ => ?_⟩
    rw [← h2 σ]
    simp only [auxLon, neg_mul, neg_div, intervalIntegral.integral_neg]
  · exact exists_latitude_of_pos E hcs hs h

/-- **The integral of a geodesic side**, with the arc on the auxiliary sphere as variable. -/
theorem sideArea_geodesic {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ σ, f (auxLon E c s σ) = auxLat E c σ)
    (σ₁ σ₂ : ℝ) :
    ∫ x in auxLon E c s σ₁..auxLon E c s σ₂, bandHeight E (f x) =
      ∫ σ in σ₁..σ₂, E.a ^ 2 / 2 * E.authalicQ (auxGeodeticSin E c σ) *
        (s * auxSpeed E c σ / (E.a * auxCos c σ ^ 2)) := by
  have hC : Continuous (auxCos c) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_auxCos hcs hs t).continuousAt
  have hw : Continuous (auxSpeed E c) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_auxSpeed E hcs hs t).continuousAt
  have hd : Continuous fun σ => s * auxSpeed E c σ / (E.a * auxCos c σ ^ 2) :=
    (continuous_const.mul hw).div (continuous_const.mul (hC.pow 2)) fun t =>
      mul_ne_zero E.a_pos.ne' (pow_ne_zero 2 (auxCos_sq hcs hs t).2.ne')
  rw [← intervalIntegral.integral_comp_mul_deriv (g := fun x => bandHeight E (f x))
    (fun σ _ => hasDerivAt_auxLon E hcs hs σ) hd.continuousOn ((continuous_bandHeight E).comp hf)]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  obtain ⟨h1, h2⟩ := auxGeodeticSin_mem E hcs hs σ
  have hq := E.authalicQ_one_pos
  simp only [Function.comp, h, bandHeight]
  rw [auxLat, sin_arcsin h1.le h2.le, E.authalicRadius_sq, ReferenceEllipsoid.authalicSin]
  field_simp

end Geodesic

end Geodesy.PolygonArea
