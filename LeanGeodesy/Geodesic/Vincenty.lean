import LeanGeodesy.Geodesic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# When Vincenty's iteration converges

Vincenty's inverse method looks for the difference of longitude `λ` on the auxiliary sphere by repeating
`λ ↦ L + correction (λ)`. The places have the parametric latitudes `β₁`, `β₂` and the difference of longitude `L`.

* `correction_eq_vincenty`: the correction as published, with `cos 2σₘ`; the form used here has no division by
  `cos² α`.
* `abs_deriv_correction_le`: **the correction changes at most at the rate `3.1 f σ / sin σ`.**
* `vincenty_tendsto`: **where this rate is less than `1` the iteration converges, at least geometrically, to a
  solution of the equation.**
* `vincenty_tendsto_earth`: **with a flattening of at most `1 / 298` it does for central angles up to
  `π - 0.044`, about 177.5°.**
* `vincenty_equator`: **for two places on the equator with `(1 - f) π < L < π` two successive values always differ by
  a fixed positive amount**, so that no test of their difference ends the iteration (`vincenty_equator_not_tendsto`).

Real numbers, not floating point. That the solution gives the distance to Vincenty's accuracy is not proved here.
-/

namespace Geodesy.Vincenty

open Real Set Filter Topology Geodesic

/-- The arc on the auxiliary sphere; `p = sin β₁ sin β₂`, `k = cos β₁ cos β₂`. -/
noncomputable def arc (p k lam : ℝ) : ℝ := arccos (p + k * cos lam)

/-- The sine of the azimuth at the equator. -/
noncomputable def sinAz (p k lam : ℝ) : ℝ := k * sin lam / sin (arc p k lam)

/-- Vincenty's `C` without its factor `cos² α`. -/
noncomputable def coefD (f x : ℝ) : ℝ := f / 16 * (4 + f * (4 - 3 * x))

/-- The correction of the longitude. -/
noncomputable def correction (f p k lam : ℝ) : ℝ :=
  let σ := arc p k lam
  let s := sinAz p k lam
  let x := 1 - s ^ 2
  let C := coefD f x * x
  let E := coefD f x * (x * cos σ - 2 * p)
  f * s * ((1 - C) * (σ + sin σ * (E + cos σ * (-C ^ 2 + 2 * E ^ 2))))

/-- One step. -/
noncomputable def step (f p k L lam : ℝ) : ℝ := L + correction f p k lam

/-- **It is the published formula.** -/
theorem correction_eq_vincenty (f p k lam : ℝ) (hx : 1 - sinAz p k lam ^ 2 ≠ 0) :
    let σ := arc p k lam
    let s := sinAz p k lam
    let C := f / 16 * (1 - s ^ 2) * (4 + f * (4 - 3 * (1 - s ^ 2)))
    let c2 := cos σ - 2 * p / (1 - s ^ 2)
    correction f p k lam = (1 - C) * f * s * (σ + C * sin σ * (c2 + C * cos σ * (-1 + 2 * c2 ^ 2))) := by
  simp only [correction, coefD]
  field_simp

/-! ## The rate of change -/

section Rate

variable {f p k lam : ℝ}

/-- The cosine theorem gives a sine of the azimuth of at most one. -/
theorem abs_sinAz_le (β₁ β₂ lam : ℝ) : |sinAz (sin β₁ * sin β₂) (cos β₁ * cos β₂) lam| ≤ 1 := by
  set u := sin β₁ * sin β₂ + cos β₁ * cos β₂ * cos lam with hu
  have h1 := sin_sq_add_cos_sq β₁
  have h2 := sin_sq_add_cos_sq β₂
  have h3 := sin_sq_add_cos_sq lam
  have key : (cos β₁ * cos β₂ * sin lam) ^ 2 ≤ 1 - u ^ 2 := by
    have e : 1 - u ^ 2 - (cos β₁ * cos β₂ * sin lam) ^ 2 =
        (sin β₁ * cos β₂ - cos β₁ * sin β₂ * cos lam) ^ 2 + (cos β₁ * sin β₂ * sin lam) ^ 2 := by
      have a1 : cos β₁ ^ 2 = 1 - sin β₁ ^ 2 := by linarith
      have a2 : cos β₂ ^ 2 = 1 - sin β₂ ^ 2 := by linarith
      have a3 : sin lam ^ 2 = 1 - cos lam ^ 2 := by linarith
      rw [hu]; ring_nf; simp only [a1, a2, a3]; ring
    nlinarith [sq_nonneg (sin β₁ * cos β₂ - cos β₁ * sin β₂ * cos lam), sq_nonneg (cos β₁ * sin β₂ * sin lam)]
  have hs : sin (arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) lam) = √(1 - u ^ 2) := sin_arccos _
  rw [sinAz, hs, abs_div, abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_one_of_le₀ (abs_le_sqrt key) (sqrt_nonneg _)

theorem hasDerivAt_arc (h : 0 < sin (arc p k lam)) : HasDerivAt (arc p k) (sinAz p k lam) lam := by
  have hs : sin (arc p k lam) = √(1 - (p + k * cos lam) ^ 2) := sin_arccos _
  have h1 : 0 < 1 - (p + k * cos lam) ^ 2 := by rw [hs] at h; exact sqrt_pos.mp h
  have hd := (hasDerivAt_arccos (x := p + k * cos lam) (by intro h; rw [h] at h1; norm_num at h1)
    (by intro h; rw [h] at h1; norm_num at h1)).comp lam (((hasDerivAt_cos lam).const_mul k).const_add p)
  refine hd.congr_deriv ?_
  rw [sinAz, hs]; ring

theorem cos_arc (h : 0 < sin (arc p k lam)) : cos (arc p k lam) = p + k * cos lam := by
  have hs : sin (arc p k lam) = √(1 - (p + k * cos lam) ^ 2) := sin_arccos _
  have h1 : 0 < 1 - (p + k * cos lam) ^ 2 := by rw [hs] at h; exact sqrt_pos.mp h
  exact cos_arccos (by nlinarith) (by nlinarith)

theorem hasDerivAt_sinAz (h : 0 < sin (arc p k lam)) : HasDerivAt (sinAz p k)
    ((k * cos lam - sinAz p k lam ^ 2 * cos (arc p k lam)) / sin (arc p k lam)) lam := by
  refine (((hasDerivAt_sin lam).const_mul k).div (hasDerivAt_arc h).sin h.ne').congr_deriv ?_
  rw [sinAz]; field_simp

/-- `g` is at most `A` in absolute value at `l`, and changes there at most at the rate `B`. -/
def Bd (g : ℝ → ℝ) (l A B : ℝ) : Prop := |g l| ≤ A ∧ ∃ d, HasDerivAt g d l ∧ |d| ≤ B

theorem Bd.mono {g : ℝ → ℝ} {l A B A' B' : ℝ} (h : Bd g l A B) (h1 : |g l| ≤ A') (h2 : B ≤ B') : Bd g l A' B' :=
  ⟨h1, h.2.imp fun _ hd => ⟨hd.1, hd.2.trans h2⟩⟩

theorem Bd.add {g h : ℝ → ℝ} {l A B A' B' : ℝ} (hg : Bd g l A B) (hh : Bd h l A' B') :
    Bd (fun x => g x + h x) l (A + A') (B + B') := by
  obtain ⟨a, d, hd, b⟩ := hg
  obtain ⟨a', d', hd', b'⟩ := hh
  exact ⟨(abs_add_le _ _).trans (add_le_add a a'), _, hd.add hd', (abs_add_le _ _).trans (add_le_add b b')⟩

theorem Bd.mul {g h : ℝ → ℝ} {l A B A' B' : ℝ} (hg : Bd g l A B) (hh : Bd h l A' B') :
    Bd (fun x => g x * h x) l (A * A') (B * A' + A * B') := by
  obtain ⟨a, d, hd, b⟩ := hg
  obtain ⟨a', d', hd', b'⟩ := hh
  refine ⟨?_, _, hd.mul hd', (abs_add_le _ _).trans ?_⟩
  · rw [abs_mul]; exact mul_le_mul a a' (abs_nonneg _) ((abs_nonneg _).trans a)
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul b a' (abs_nonneg _) ((abs_nonneg _).trans b))
      (mul_le_mul a b' (abs_nonneg _) ((abs_nonneg _).trans a))

theorem bd_const (c l : ℝ) : Bd (fun _ => c) l |c| 0 := ⟨le_rfl, 0, hasDerivAt_const _ _, by simp⟩

theorem mul_le_one_of {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

theorem coefD_mem {f x : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 100) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    coefD f x ∈ Icc 0 (27 / 100 * f) := by
  have h1 : 0 ≤ f * (4 - 3 * x) := mul_nonneg hf0 (by linarith)
  have h2 : f * (4 - 3 * x) ≤ 4 / 100 := by nlinarith
  unfold coefD
  constructor
  · positivity
  · nlinarith

/-- The bounds for the parts of the correction, one after the other. -/
theorem bd_parts {σ s X D C E R Z V W : ℝ → ℝ} {l m : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 100) (hp : |p| ≤ 1)
    (hsin : 0 < sin (σ l)) (hm : sin (σ l) * m = 1) (hσ0 : 0 ≤ σ l) (hσ : HasDerivAt σ (s l) l) (hs1 : |s l| ≤ 1)
    (hs : Bd s l 1 (2 * m)) (bX : Bd X l 1 (4 * m)) (hX0 : 0 ≤ X l)
    (bD : Bd D l (27 / 100 * f) (75 / 10000 * (f * m))) (hD0 : 0 ≤ D l)
    (hC : C = fun l => D l * X l) (hE : E = fun l => D l * (X l * cos (σ l) + -(2 * p)))
    (hR : R = fun l => -1 * (C l * C l) + 2 * (E l * E l)) (hZ : Z = fun l => E l + cos (σ l) * R l)
    (hV : V = fun l => σ l + sin (σ l) * Z l) (hW : W = fun l => (1 + -1 * C l) * V l) :
    Bd (fun l => f * s l * W l) l (f * (10083 / 10000 * σ l)) (31 / 10 * f * (σ l * m)) := by
  have hle : sin (σ l) ≤ σ l := sin_le hσ0
  have hsσ : sin (σ l) ≤ 1 := sin_le_one _
  have hm0 : 0 < m := by by_contra h; nlinarith
  have hm1 : 1 ≤ m := by nlinarith
  have hN1 : 1 ≤ σ l * m := by rw [← hm]; exact mul_le_mul_of_nonneg_right hle hm0.le
  have hfm : 0 ≤ f * m := by positivity
  have hffm : f * (f * m) ≤ 1 / 100 * (f * m) := mul_le_mul_of_nonneg_right hf hfm
  have hff' : f * f ≤ 1 / 100 * f := mul_le_mul_of_nonneg_right hf hf0
  have hff : f ≤ f * m := le_mul_of_one_le_right hf0 hm1
  have hq := abs_cos_le_one (σ l)
  have bσ : Bd σ l (σ l) 1 := ⟨(abs_of_nonneg hσ0).le, _, hσ, hs1⟩
  have bq : Bd (fun l => cos (σ l)) l 1 1 := ⟨hq, _, hσ.cos, by
    rw [neg_mul, abs_neg]; exact mul_le_one_of (abs_sin_le_one _) hs1⟩
  have bn : Bd (fun l => sin (σ l)) l (sin (σ l)) 1 :=
    ⟨(abs_of_pos hsin).le, _, hσ.sin, mul_le_one_of hq hs1⟩
  have bC : Bd C l (27 / 100 * f) (109 / 100 * (f * m)) := by
    have h := bD.mul bX
    rw [← hC] at h
    exact h.mono (by linarith [h.1]) (by nlinarith)
  have hC0 : 0 ≤ C l := by rw [hC]; exact mul_nonneg hD0 hX0
  have bE : Bd E l (81 / 100 * f) (138 / 100 * (f * m)) := by
    have h := bD.mul ((bX.mul bq).add (bd_const (-(2 * p)) l))
    rw [← hE] at h
    have h2 : |-(2 * p)| ≤ 2 := by rw [abs_neg, abs_mul, abs_two]; linarith
    refine h.mono (h.1.trans ?_) ?_
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h2 hfm]
  have bR : Bd R l (14 / 1000 * f) (51 / 1000 * (f * m)) := by
    have h := ((bd_const (-1) l).mul (bC.mul bC)).add ((bd_const 2 l).mul (bE.mul bE))
    rw [← hR] at h
    norm_num at h
    exact h.mono (h.1.trans (by nlinarith)) (by nlinarith)
  have bZ : Bd Z l (83 / 100 * f) (145 / 100 * (f * m)) := by
    have h := bE.add (bq.mul bR)
    rw [← hZ] at h
    exact h.mono (h.1.trans (by nlinarith)) (by nlinarith)
  have bV : Bd V l (10083 / 10000 * σ l) (103 / 100) := by
    have h := bσ.add (bn.mul bZ)
    rw [← hV] at h
    refine h.mono (h.1.trans ?_) ?_
    · nlinarith [mul_le_mul_of_nonneg_right hle hf0, mul_le_mul_of_nonneg_left hf hσ0]
    · have : sin (σ l) * (145 / 100 * (f * m)) = 145 / 100 * f * (sin (σ l) * m) := by ring
      rw [this, hm]; linarith
  have b1 : Bd (fun l => 1 + -1 * C l) l 1 (109 / 100 * (f * m)) := by
    have h := (bd_const 1 l).add ((bd_const (-1) l).mul bC)
    norm_num at h
    have hc := (abs_le.mp bC.1).2
    refine Bd.mono (by simpa using h) ?_ le_rfl
    rw [abs_le]; constructor <;> linarith
  have bW : Bd W l (10083 / 10000 * σ l) (105 / 100 * (σ l * m)) := by
    have h := b1.mul bV
    rw [← hW] at h
    have h3 : f * (σ l * m) ≤ 1 / 100 * (σ l * m) := mul_le_mul_of_nonneg_right hf (by linarith)
    exact h.mono (by linarith [h.1]) (by nlinarith)
  have h := ((bd_const f l).mul hs).mul bW
  rw [abs_of_nonneg hf0] at h
  have h3 : 0 ≤ f * (σ l * m) := by positivity
  exact h.mono (by linarith [h.1]) (by nlinarith)

/-- **The correction changes slowly**, except near antipodal points. -/
theorem abs_deriv_correction_le (hf0 : 0 ≤ f) (hf : f ≤ 1 / 100) (hk : |k| ≤ 1) (hp : |p| ≤ 1)
    (hs1 : |sinAz p k lam| ≤ 1) (h : 0 < sin (arc p k lam)) :
    ∃ d, HasDerivAt (correction f p k) d lam ∧ |d| ≤ 31 / 10 * f * (arc p k lam / sin (arc p k lam)) := by
  have hm0 : 0 < (sin (arc p k lam))⁻¹ := inv_pos.mpr h
  have bs : Bd (sinAz p k) lam 1 (2 * (sin (arc p k lam))⁻¹) := by
    refine ⟨hs1, _, hasDerivAt_sinAz h, ?_⟩
    rw [abs_div, abs_of_pos h, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ hm0.le
    have a2 : |sinAz p k lam ^ 2 * cos (arc p k lam)| ≤ 1 := by
      rw [pow_two]; exact mul_le_one_of (mul_le_one_of hs1 hs1) (abs_cos_le_one _)
    exact (abs_sub _ _).trans (by linarith [mul_le_one_of hk (abs_cos_le_one lam)])
  set m := (sin (arc p k lam))⁻¹
  have hss : sinAz p k lam ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hs1
  have hX0 : 0 ≤ 1 - sinAz p k lam ^ 2 := by linarith
  have hX1 : 1 - sinAz p k lam ^ 2 ≤ 1 := by linarith [sq_nonneg (sinAz p k lam)]
  have bX : Bd (fun l => 1 - sinAz p k l ^ 2) lam 1 (4 * m) := by
    have hb := (bd_const 1 lam).add ((bd_const (-1) lam).mul (bs.mul bs))
    have e : (fun l => 1 - sinAz p k l ^ 2) = fun l => 1 + -1 * (sinAz p k l * sinAz p k l) :=
      funext fun _ => by ring
    rw [← e] at hb
    refine hb.mono ?_ (by norm_num; linarith)
    rw [abs_le]; constructor <;> linarith
  have hD := coefD_mem hf0 hf hX0 hX1
  have bD : Bd (fun l => coefD f (1 - sinAz p k l ^ 2)) lam (27 / 100 * f) (75 / 10000 * (f * m)) := by
    have hb := (bd_const (f / 16) lam).mul ((bd_const 4 lam).add ((bd_const f lam).mul
      ((bd_const 4 lam).add ((bd_const (-3) lam).mul bX))))
    have e : (fun l => coefD f (1 - sinAz p k l ^ 2)) =
        fun l => f / 16 * (4 + f * (4 + -3 * (1 - sinAz p k l ^ 2))) := funext fun _ => by unfold coefD; ring
    rw [← e] at hb
    refine hb.mono (by rw [abs_of_nonneg hD.1]; exact hD.2) ?_
    have hfm : f * (f * m) ≤ 1 / 100 * (f * m) := mul_le_mul_of_nonneg_right hf (by positivity)
    norm_num [abs_of_nonneg hf0, abs_div]
    nlinarith
  have hb := (bd_parts hf0 hf hp h (mul_inv_cancel₀ h.ne') (arccos_nonneg _) (hasDerivAt_arc h) hs1 bs bX hX0 bD
    hD.1 rfl rfl rfl rfl rfl rfl).2
  rw [div_eq_mul_inv]
  obtain ⟨d, hd, hd'⟩ := hb
  refine ⟨d, hd.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_), hd'⟩
  simp only [correction]
  ring

/-- The correction is between `0` and `3.2 f`. -/
theorem correction_mem (hf0 : 0 ≤ f) (hf : f ≤ 1 / 100) (hp : |p| ≤ 1) (hk0 : 0 ≤ k)
    (hs1 : |sinAz p k lam| ≤ 1) (hl : 0 ≤ sin lam) : correction f p k lam ∈ Icc 0 (32 / 10 * f) := by
  have hσ0 : 0 ≤ arc p k lam := arccos_nonneg _
  have hσπ : arc p k lam ≤ π := arccos_le_pi _
  have h0 : 0 ≤ sin (arc p k lam) := sin_nonneg_of_nonneg_of_le_pi hσ0 hσπ
  have hs0 : 0 ≤ sinAz p k lam := div_nonneg (mul_nonneg hk0 hl) h0
  have hle : sin (arc p k lam) ≤ arc p k lam := sin_le hσ0
  have hq : |cos (arc p k lam)| ≤ 1 := abs_cos_le_one _
  simp only [correction]
  generalize arc p k lam = σ at *
  generalize sinAz p k lam = s at *
  have hs1' : s ≤ 1 := (le_abs_self s).trans hs1
  have hx0 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hx1 : 1 - s ^ 2 ≤ 1 := by nlinarith
  generalize 1 - s ^ 2 = x at *
  have hD0 : 0 ≤ coefD f x := by unfold coefD; have : 0 ≤ 4 - 3 * x := by linarith
                                 positivity
  have hD1 : coefD f x ≤ 27 / 100 * f := by unfold coefD; nlinarith [mul_nonneg hf0 hf0, mul_nonneg (mul_nonneg hf0 hf0) hx0]
  generalize coefD f x = D at *
  have hC0 : 0 ≤ D * x := mul_nonneg hD0 hx0
  have hC1 : D * x ≤ 27 / 100 * f := (mul_le_of_le_one_right hD0 hx1).trans hD1
  have bQ : |x * cos σ - 2 * p| ≤ 3 := by
    have a1 : |x * cos σ| ≤ 1 := by exact mul_le_one_of (by rwa [abs_of_nonneg hx0]) hq
    have a2 : |2 * p| ≤ 2 := by rw [abs_mul, abs_two]; linarith
    exact (abs_sub _ _).trans (by linarith)
  have bE : |D * (x * cos σ - 2 * p)| ≤ 81 / 100 * f := by
    rw [abs_mul, abs_of_nonneg hD0]
    calc D * |x * cos σ - 2 * p| ≤ 27 / 100 * f * 3 := mul_le_mul hD1 bQ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  generalize D * x = C at *
  generalize D * (x * cos σ - 2 * p) = E at *
  have hff : f ^ 2 ≤ 1 / 100 * f := by nlinarith
  have bC3 : C ^ 2 ≤ (27 / 100 * f) ^ 2 := by gcongr
  have bE3 : E ^ 2 ≤ (81 / 100 * f) ^ 2 := by rw [← sq_abs E]; gcongr
  have bR : |-C ^ 2 + 2 * E ^ 2| ≤ 14 / 1000 * f := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg C, sq_nonneg E]
  have bZ : |E + cos σ * (-C ^ 2 + 2 * E ^ 2)| ≤ 83 / 100 * f := by
    have a1 : |cos σ * (-C ^ 2 + 2 * E ^ 2)| ≤ 14 / 1000 * f := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans bR
    exact (abs_add_le _ _).trans (by linarith)
  generalize E + cos σ * (-C ^ 2 + 2 * E ^ 2) = Z at *
  have a1 : |sin σ * Z| ≤ σ * (83 / 100 * f) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul hle bZ (abs_nonneg _) hσ0
  obtain ⟨b1, b2⟩ := abs_le.mp a1
  have c1 : 0 ≤ σ + sin σ * Z := by nlinarith
  have c2 : σ + sin σ * Z ≤ 10083 / 10000 * σ := by nlinarith
  have c3 : 0 ≤ 1 - C := by linarith
  have c4 : (1 - C) * (σ + sin σ * Z) ≤ σ + sin σ * Z := mul_le_of_le_one_left c1 (by linarith)
  constructor
  · positivity
  · have c5 : (1 - C) * (σ + sin σ * Z) ≤ 32 / 10 := by nlinarith [pi_lt_d2]
    calc f * s * ((1 - C) * (σ + sin σ * Z)) ≤ f * 1 * (32 / 10) := by gcongr
      _ = _ := by ring

end Rate

/-! ## Convergence -/

theorem arc_eq_centralAngle (β₁ β₂ lam : ℝ) :
    arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) lam = centralAngle β₁ 0 β₂ lam := by
  rw [arc, show cos lam = cos (0 - lam) by rw [zero_sub, cos_neg], ← cos_centralAngle, arccos_cos (centralAngle_nonneg ..) (centralAngle_le_pi ..)]

/-- The central angle grows at most as fast as the longitude. -/
theorem arc_le_add (β₁ β₂ : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) y ≤ arc (sin β₁ * sin β₂) (cos β₁ * cos β₂) x + (y - x) := by
  rw [arc_eq_centralAngle, arc_eq_centralAngle]
  refine (centralAngle_triangle β₁ 0 β₂ x β₂ y).trans (add_le_add le_rfl ?_)
  have h1 := cos_centralAngle β₂ x β₂ y
  rw [show x - y = -(y - x) by ring, cos_neg] at h1
  have h2 : cos (y - x) ≤ cos (centralAngle β₂ x β₂ y) := by
    rw [h1]
    nlinarith [sin_sq_add_cos_sq β₂, sq_nonneg (sin β₂), cos_le_one (y - x)]
  by_contra hc
  push Not at hc
  exact absurd h2 (not_le.mpr (cos_lt_cos_of_nonneg_of_le_pi (by linarith) (centralAngle_le_pi ..) hc))

/-- On an interval the iteration contracts to its only fixed point. -/
theorem tendsto_of_rate {g : ℝ → ℝ} {a b q : ℝ} (hab : a ≤ b) (hq0 : 0 ≤ q) (hq : q < 1)
    (hg : ∀ x ∈ Icc a b, g x ∈ Icc a b) (hr : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ q * |x - y|) :
    ∃ z ∈ Icc a b, g z = z ∧ (∀ y ∈ Icc a b, g y = y → y = z) ∧
      ∀ x ∈ Icc a b, ∀ n : ℕ, |g^[n] x - z| ≤ q ^ n * |x - z| := by
  have hc : ContinuousOn g (Icc a b) := by
    have : LipschitzOnWith ⟨q, hq0⟩ g (Icc a b) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => hr x hx y hy
    exact this.continuousOn
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc a b, g z - z = 0 := by
    have h := intermediate_value_Icc' hab (hc.sub continuousOn_id)
    obtain ⟨z, hz, e⟩ := h (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by simpa using (hg b (right_mem_Icc.mpr hab)).2, by simpa using (hg a (left_mem_Icc.mpr hab)).1⟩)
    exact ⟨z, hz, e⟩
  have hzf : g z = z := by linarith
  refine ⟨z, hz, hzf, fun y hy hyf => ?_, fun x hx n => ?_⟩
  · have h := hr y hy z hz
    rw [hyf, hzf] at h
    have h0 : |y - z| = 0 := le_antisymm (by nlinarith [abs_nonneg (y - z)]) (abs_nonneg _)
    linarith [abs_eq_zero.mp h0]
  · have h : g^[n] x ∈ Icc a b ∧ |g^[n] x - z| ≤ q ^ n * |x - z| := by
      induction n with
      | zero => exact ⟨hx, by simp⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hg _ ih.1, ?_⟩
        have h1 := hr _ ih.1 z hz
        rw [hzf] at h1
        calc _ ≤ q * |g^[n] x - z| := h1
          _ ≤ q * (q ^ n * |x - z|) := mul_le_mul_of_nonneg_left ih.2 hq0
          _ = _ := by ring
    exact h.2

/-- **Where the rate is less than one, Vincenty's iteration converges.** `S` is a bound for the central angle with
the longitudes that occur, which are between `L` and `L + 3.2 f`. -/
theorem vincenty_tendsto {f β₁ β₂ L S : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 100) (hβ₁ : 0 ≤ cos β₁) (hβ₂ : 0 ≤ cos β₂)
    (hL : L ∈ Icc 0 π) (hne : 0 < centralAngle β₁ 0 β₂ L) (hS : centralAngle β₁ 0 β₂ L + 32 / 10 * f ≤ S) (hSπ : S < π)
    (hq : 31 / 10 * f * (S / sin S) < 1) :
    let g := step f (sin β₁ * sin β₂) (cos β₁ * cos β₂) L
    ∃ z ∈ Icc L (min (L + 32 / 10 * f) π), g z = z ∧
      (∀ y ∈ Icc L (min (L + 32 / 10 * f) π), g y = y → y = z) ∧
      ∀ n : ℕ, |g^[n] L - z| ≤ (31 / 10 * f * (S / sin S)) ^ n * |L - z| := by
  intro g
  set p := sin β₁ * sin β₂
  set k := cos β₁ * cos β₂
  have hk0 : 0 ≤ k := mul_nonneg hβ₁ hβ₂
  have hk : |k| ≤ 1 := mul_le_one_of (abs_cos_le_one _) (abs_cos_le_one _)
  have hp : |p| ≤ 1 := mul_le_one_of (abs_sin_le_one _) (abs_sin_le_one _)
  have hab : L ≤ min (L + 32 / 10 * f) π := le_min (by linarith) hL.2
  have hS0 : 0 < S := by linarith
  have hsS : 0 < sin S := sin_pos_of_mem_Ioo ⟨hS0, hSπ⟩
  have harc : ∀ x ∈ Icc L (min (L + 32 / 10 * f) π), 0 < arc p k x ∧ arc p k x ≤ S := fun x hx => by
    have hx1 := hx.2.trans (min_le_left _ _)
    have hx2 := hx.2.trans (min_le_right _ _)
    constructor
    · rw [← arc_eq_centralAngle] at hne
      refine hne.trans_le (antitone_arccos ?_)
      have := cos_le_cos_of_nonneg_of_le_pi hL.1 hx2 hx.1
      nlinarith
    · have := arc_le_add β₁ β₂ hx.1
      rw [arc_eq_centralAngle β₁ β₂ L] at this
      linarith
  have hsarc : ∀ x ∈ Icc L (min (L + 32 / 10 * f) π), 0 < sin (arc p k x) := fun x hx =>
    sin_pos_of_mem_Ioo ⟨(harc x hx).1, (harc x hx).2.trans_lt hSπ⟩
  have hrate : ∀ x ∈ Icc L (min (L + 32 / 10 * f) π), arc p k x / sin (arc p k x) ≤ S / sin S := fun x hx => by
    obtain ⟨h1, h2⟩ := harc x hx
    have hc := strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.mpr pi_pos.le) (show S ∈ Icc 0 π from ⟨hS0.le, hSπ.le⟩)
      (show 0 ≤ 1 - arc p k x / S by rw [sub_nonneg, div_le_one hS0]; exact h2) (div_nonneg h1.le hS0.le) (by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at hc
    rw [div_mul_cancel₀ _ hS0.ne'] at hc
    rw [div_le_div_iff₀ (hsarc x hx) hsS]
    calc arc p k x * sin S = S * (arc p k x / S * sin S) := by field_simp
      _ ≤ S * sin (arc p k x) := mul_le_mul_of_nonneg_left hc hS0.le
  have hlip : ∀ x ∈ Icc L (min (L + 32 / 10 * f) π), ∀ y ∈ Icc L (min (L + 32 / 10 * f) π),
      |g x - g y| ≤ 31 / 10 * f * (S / sin S) * |x - y| := fun x hx y hy => by
    have hd : ∀ l ∈ Icc L (min (L + 32 / 10 * f) π), ∃ d, HasDerivAt (correction f p k) d l ∧
        |d| ≤ 31 / 10 * f * (S / sin S) := fun l hl => by
      obtain ⟨d, h1, h2⟩ := abs_deriv_correction_le hf0 hf hk hp (abs_sinAz_le β₁ β₂ l) (hsarc l hl)
      exact ⟨d, h1, h2.trans (mul_le_mul_of_nonneg_left (hrate l hl) (by positivity))⟩
    choose! d hd1 hd2 using hd
    have h := (convex_Icc L (min (L + 32 / 10 * f) π)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun l hl => (hd1 l hl).hasDerivWithinAt) hd2 hy hx
    simpa only [g, step, add_sub_add_left_eq_sub, norm_eq_abs] using h
  have hq0 : 0 ≤ 31 / 10 * f * (S / sin S) := by positivity
  have hmaps : ∀ x ∈ Icc L (min (L + 32 / 10 * f) π), g x ∈ Icc L (min (L + 32 / 10 * f) π) := fun x hx => by
    have hx2 := hx.2.trans (min_le_right _ _)
    have hc := correction_mem hf0 hf hp hk0 (abs_sinAz_le β₁ β₂ x)
      (sin_nonneg_of_nonneg_of_le_pi (hL.1.trans hx.1) hx2)
    refine ⟨by simp only [g, step]; linarith [hc.1], le_min (by simp only [g, step]; linarith [hc.2]) ?_⟩
    rcases le_total (L + 32 / 10 * f) π with h | h
    · simp only [g, step]; linarith [hc.2]
    · have hm : min (L + 32 / 10 * f) π = π := min_eq_right h
      have hπ : g π = L := by simp [g, step, correction, sinAz]
      have h1 := hlip x hx π (by rw [hm]; exact ⟨hL.2, le_rfl⟩)
      rw [hπ, abs_of_nonpos (sub_nonpos.mpr hx2)] at h1
      have h2 := (le_abs_self _).trans h1
      nlinarith [hx.1]
  obtain ⟨z, hz, h1, h2, h3⟩ := tendsto_of_rate hab hq0 hq hmaps hlip
  exact ⟨z, hz, h1, h2, h3 L (left_mem_Icc.mpr hab)⟩

/-- **On the ellipsoids in use the iteration converges for central angles up to `π - 0.044`**, about 177.5°: each step
leaves at most 0.99 of the error. -/
theorem vincenty_tendsto_earth {f β₁ β₂ L : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 298) (hβ₁ : 0 ≤ cos β₁) (hβ₂ : 0 ≤ cos β₂)
    (hL : L ∈ Icc 0 π) (hne : 0 < centralAngle β₁ 0 β₂ L) (h : centralAngle β₁ 0 β₂ L ≤ π - 44 / 1000) :
    let g := step f (sin β₁ * sin β₂) (cos β₁ * cos β₂) L
    ∃ z, g z = z ∧ Tendsto (fun n => g^[n] L) atTop (𝓝 z) ∧ ∀ n : ℕ, |g^[n] L - z| ≤ (99 / 100) ^ n * |L - z| := by
  intro g
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hs : 32994 / 1000000 ≤ sin (π - 33 / 1000) := by
    rw [sin_pi_sub]
    have := sin_gt_sub_cube (x := 33 / 1000) (by norm_num)
    norm_num at this ⊢
    linarith
  have hq : 31 / 10 * f * ((π - 33 / 1000) / sin (π - 33 / 1000)) ≤ 99 / 100 := by
    have h3 : (π - 33 / 1000) / sin (π - 33 / 1000) ≤ 3117 / 1000 / (32994 / 1000000) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hs
    have h4 : 0 ≤ (π - 33 / 1000) / sin (π - 33 / 1000) := div_nonneg (by linarith) (by linarith)
    calc 31 / 10 * f * ((π - 33 / 1000) / sin (π - 33 / 1000)) ≤ 31 / 10 * (1 / 298) * (3117 / 1000 / (32994 / 1000000)) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨z, -, hz, -, hn⟩ := vincenty_tendsto (S := π - 33 / 1000) hf0 (by linarith) hβ₁ hβ₂ hL hne (by linarith)
    (by linarith) (hq.trans_lt (by norm_num))
  have hb : ∀ n : ℕ, |g^[n] L - z| ≤ (99 / 100) ^ n * |L - z| := fun n => (hn n).trans (by
    have hs0 : 0 < sin (π - 33 / 1000) := lt_of_lt_of_le (by norm_num) hs
    have : 0 ≤ 31 / 10 * f * ((π - 33 / 1000) / sin (π - 33 / 1000)) := by
      have : 0 ≤ π - 33 / 1000 := by linarith
      positivity
    gcongr)
  refine ⟨z, hz, ?_, hb⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (99 / 100 : ℝ)) (by norm_num) (by norm_num)).mul_const |L - z|

/-! ## Near antipodal points -/

/-- On the equator, before the antipodal point. -/
theorem step_equator_lt {f L lam : ℝ} (h : lam ∈ Ioo 0 π) : step f 0 1 L lam = L + f * lam := by
  have ha : arc 0 1 lam = lam := by rw [arc, zero_add, one_mul, arccos_cos h.1.le h.2.le]
  simp [step, correction, sinAz, ha, div_self (sin_pos_of_mem_Ioo h).ne']

/-- On the equator, past the antipodal point. -/
theorem step_equator_gt {f L lam : ℝ} (h : lam ∈ Ioo π (2 * π)) : step f 0 1 L lam = L - f * (2 * π - lam) := by
  have ha : arc 0 1 lam = 2 * π - lam := by
    rw [arc, zero_add, one_mul, ← cos_two_pi_sub, arccos_cos (by linarith [h.2]) (by linarith [h.1])]
  have hs : sin (2 * π - lam) ≠ 0 := (sin_pos_of_mem_Ioo ⟨by linarith [h.2], by linarith [h.1]⟩).ne'
  have hs' : sin lam / sin (2 * π - lam) = -1 := by
    rw [div_eq_iff hs, sin_two_pi_sub]; ring
  have hz : sinAz 0 1 lam = -1 := by rw [sinAz, ha, one_mul, hs']
  simp only [step, correction, hz, ha]
  ring

/-- **For two places on the equator that are nearly antipodal, successive values always differ by at least a fixed
amount.** -/
theorem vincenty_equator {f L : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 100) (hL : L ∈ Ioo ((1 - f) * π) π) (n : ℕ) :
    min (L - (1 - f) * π) (π - L) ≤ |(step f 0 1 L)^[n + 1] L - (step f 0 1 L)^[n] L| := by
  have hπ := pi_pos
  obtain ⟨h1, h2⟩ := hL
  have hfπ : f * π ≤ 1 / 100 * π := by gcongr
  have hmem : ∀ x ∈ Ioo 0 (2 * π), step f 0 1 L x ∈ Ioo 0 (2 * π) ∧
      min (L - (1 - f) * π) (π - L) ≤ |step f 0 1 L x - x| := fun x hx => by
    rcases lt_trichotomy x π with h | h | h
    · rw [step_equator_lt ⟨hx.1, h⟩]
      have h3 : f * x ≤ f * π := by gcongr
      have h4 : 0 ≤ f * x := mul_nonneg hf0 hx.1.le
      refine ⟨⟨by nlinarith, by nlinarith⟩, (min_le_left _ _).trans ((?_ : _ ≤ _).trans (le_abs_self _))⟩
      nlinarith
    · have : step f 0 1 L x = L := by simp [step, correction, sinAz, h]
      rw [this, h, abs_sub_comm]
      exact ⟨⟨by nlinarith, by linarith⟩, (min_le_right _ _).trans (le_abs_self _)⟩
    · rw [step_equator_gt ⟨h, hx.2⟩]
      have h3 : f * (2 * π - x) ≤ f * π := by gcongr; linarith
      have h4 : 0 ≤ f * (2 * π - x) := mul_nonneg hf0 (by linarith [hx.2])
      refine ⟨⟨by nlinarith, by linarith⟩, (min_le_right _ _).trans ?_⟩
      rw [abs_sub_comm]
      exact (by linarith : π - L ≤ x - (L - f * (2 * π - x))).trans (le_abs_self _)
  have hit : ∀ n : ℕ, (step f 0 1 L)^[n] L ∈ Ioo 0 (2 * π) := fun n => by
    induction n with
    | zero => exact ⟨by simp only [Function.iterate_zero, id]; nlinarith, by simp only [Function.iterate_zero, id]; linarith⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hmem _ ih).1
  rw [Function.iterate_succ_apply']
  exact (hmem _ (hit n)).2

/-- **There the iteration has no limit.** -/
theorem vincenty_equator_not_tendsto {f L : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 100) (hL : L ∈ Ioo ((1 - f) * π) π) (z : ℝ) :
    ¬ Tendsto (fun n => (step f 0 1 L)^[n] L) atTop (𝓝 z) := fun h => by
  have h1 := ((h.comp (tendsto_add_atTop_nat 1)).sub h).abs
  rw [sub_self, abs_zero] at h1
  have h2 := ge_of_tendsto h1 (Eventually.of_forall fun n => vincenty_equator hf0 hf hL n)
  exact absurd h2 (not_le.mpr (lt_min (by linarith [hL.1]) (by linarith [hL.2])))

end Geodesy.Vincenty
