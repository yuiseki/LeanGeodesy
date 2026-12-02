import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import LeanGeodesy.Spherical.EnvelopeCertificate
import LeanGeodesy.Spherical.IntegerDegreeBound

/-!
# Soundness of the Generic Envelope Certificate Checker (P1)

This module proves the soundness of `EnvelopeCert.checkEnvelope`:

- `checkEnvelope_sound`: If `checkEnvelope cert = true`, then for all
  `0 < q ≤ qMax` and `0 ≤ t ≤ 2π`, `envelopeG q b t ≤ a`.
- `inscribedTriangle_affine_bound_of_cert`: Transfers `checkEnvelope cert = true`
  directly to the inscribed spherical triangle affine upper bound required by
  `no_triangulation_of_two_affine_bounds` and `covering_lower_arccos_of_two_affine_bounds`.

All proofs use only Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
with zero `sorry` and zero `native_decide`.
-/

namespace Geodesy.Spherical.EnvelopeCert

open Real

/-! ## Section 1: Scaled integer interval semantics (`memI`) -/

/-- `I = (lo, hi)` encloses `x : ℝ` at scale `S = 10^9` iff `lo ≤ x * S ≤ hi`. -/
def memI (I : ℤ × ℤ) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (I.2 : ℝ)

lemma S_pos : (0 : ℤ) < S := by decide

lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by
  exact_mod_cast S_pos

lemma divFloor_mul_le {a b : ℤ} (hb : 0 < b) :
    ((divFloor a b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  unfold divFloor
  have h : a / b * b ≤ a := by
    have h1 := Int.mul_ediv_add_emod a b
    have h2 : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
    linarith [mul_comm b (a / b)]
  exact_mod_cast h

lemma le_divCeil_mul {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) ≤ ((divCeil a b : ℤ) : ℝ) * (b : ℝ) := by
  unfold divCeil
  have h : (-a) / b * b ≤ -a := by
    have h1 := Int.mul_ediv_add_emod (-a) b
    have h2 : 0 ≤ (-a) % b := Int.emod_nonneg (-a) hb.ne'
    linarith [mul_comm b ((-a) / b)]
  have h' : a ≤ -((-a) / b) * b := by linarith
  exact_mod_cast h'

lemma divFloor_le_div {a b : ℤ} (hb : 0 < b) :
    ((divFloor a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact divFloor_mul_le hb

lemma div_le_divCeil {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact le_divCeil_mul hb

lemma memI_ofRatI {p : ℤ} {q : ℕ} (hq : 0 < q) :
    memI (ofRatI p q) ((p : ℝ) / (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold memI ofRatI
  constructor
  · have h := divFloor_le_div (a := p * S) (b := (q : ℤ)) hqZ
    push_cast at h
    calc
      ((divFloor (p * S) ↑q : ℤ) : ℝ) ≤ (p : ℝ) * (S : ℝ) / (q : ℝ) := h
      _ = (p : ℝ) / (q : ℝ) * (S : ℝ) := by ring
  · have h := div_le_divCeil (a := p * S) (b := (q : ℤ)) hqZ
    push_cast at h
    calc
      (p : ℝ) / (q : ℝ) * (S : ℝ) = (p : ℝ) * (S : ℝ) / (q : ℝ) := by ring
      _ ≤ ((divCeil (p * S) ↑q : ℤ) : ℝ) := h

lemma memI_pi : memI (piLo, piHi) Real.pi := by
  unfold memI piLo piHi S
  norm_num
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

lemma memI_pt (m : ℤ) : memI (m, m) ((m : ℝ) / (S : ℝ)) := by
  unfold memI
  have hS : (S : ℝ) ≠ 0 := S_pos_real.ne'
  constructor <;> (rw [div_mul_cancel₀ _ hS])

lemma memI_const_int (k : ℤ) : memI (k * S, k * S) (k : ℝ) := by
  unfold memI
  push_cast
  exact ⟨le_rfl, le_rfl⟩

lemma memI_addI {x y : ℤ × ℤ} {u v : ℝ} (hx : memI x u) (hy : memI y v) :
    memI (addI x y) (u + v) := by
  unfold memI addI at *
  push_cast
  constructor <;> linarith

lemma memI_subI {x y : ℤ × ℤ} {u v : ℝ} (hx : memI x u) (hy : memI y v) :
    memI (subI x y) (u - v) := by
  unfold memI subI at *
  push_cast
  constructor <;> linarith

lemma memI_negI {x : ℤ × ℤ} {u : ℝ} (hx : memI x u) :
    memI (negI x) (-u) := by
  unfold memI negI at *
  push_cast
  constructor <;> linarith

private lemma min_four_le_mul {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  by_cases hy0 : 0 ≤ y
  · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
    by_cases ha0 : 0 ≤ a
    · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hy1 ha0
      exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans h2 h1)
    · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)
      exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans h2 h1)
  · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
    by_cases hb0 : 0 ≤ b
    · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy1 hb0
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans h2 h1)
    · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hb0)
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans h2 h1)

private lemma mul_le_max_four {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  by_cases hy0 : 0 ≤ y
  · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy0
    by_cases hb0 : 0 ≤ b
    · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy2 hb0
      exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
    · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hb0)
      exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_right _ _))
  · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
    by_cases ha0 : 0 ≤ a
    · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hy2 ha0
      exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_left _ _))
    · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)
      exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma memI_mulI {x y : ℤ × ℤ} {u v : ℝ} (hx : memI x u) (hy : memI y v) :
    memI (mulI x y) (u * v) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  unfold memI mulI at *
  constructor
  · have hf := divFloor_le_div (a := min (min (x.1 * y.1) (x.1 * y.2)) (min (x.2 * y.1) (x.2 * y.2)))
      (b := S) S_pos
    have hm := min_four_le_mul hx.1 hx.2 hy.1 hy.2
    have hcast : ((min (min (x.1 * y.1) (x.1 * y.2)) (min (x.2 * y.1) (x.2 * y.2)) : ℤ) : ℝ) =
        min (min ((x.1 : ℝ) * (y.1 : ℝ)) ((x.1 : ℝ) * (y.2 : ℝ)))
            (min ((x.2 : ℝ) * (y.1 : ℝ)) ((x.2 : ℝ) * (y.2 : ℝ))) := by
      push_cast; rfl
    rw [hcast] at hf
    have hdiv : min (min ((x.1 : ℝ) * (y.1 : ℝ)) ((x.1 : ℝ) * (y.2 : ℝ)))
            (min ((x.2 : ℝ) * (y.1 : ℝ)) ((x.2 : ℝ) * (y.2 : ℝ))) / (S : ℝ) ≤
        (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) :=
      div_le_div_of_nonneg_right hm hS.le
    have heq : (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) = u * v * (S : ℝ) := by
      field_simp [hS.ne']
    linarith
  · have hc := div_le_divCeil (a := max (max (x.1 * y.1) (x.1 * y.2)) (max (x.2 * y.1) (x.2 * y.2)))
      (b := S) S_pos
    have hm := mul_le_max_four hx.1 hx.2 hy.1 hy.2
    have hcast : ((max (max (x.1 * y.1) (x.1 * y.2)) (max (x.2 * y.1) (x.2 * y.2)) : ℤ) : ℝ) =
        max (max ((x.1 : ℝ) * (y.1 : ℝ)) ((x.1 : ℝ) * (y.2 : ℝ)))
            (max ((x.2 : ℝ) * (y.1 : ℝ)) ((x.2 : ℝ) * (y.2 : ℝ))) := by
      push_cast; rfl
    rw [hcast] at hc
    have hdiv : (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) ≤
        max (max ((x.1 : ℝ) * (y.1 : ℝ)) ((x.1 : ℝ) * (y.2 : ℝ)))
            (max ((x.2 : ℝ) * (y.1 : ℝ)) ((x.2 : ℝ) * (y.2 : ℝ))) / (S : ℝ) :=
      div_le_div_of_nonneg_right hm hS.le
    have heq : (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) = u * v * (S : ℝ) := by
      field_simp [hS.ne']
    linarith

lemma memI_divPosI {x y : ℤ × ℤ} {u v : ℝ}
    (hx : memI x u) (hy : memI y v) (hy1 : 0 < y.1) :
    memI (divPosI x y) (u / v) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hy1R : (0 : ℝ) < (y.1 : ℝ) := by exact_mod_cast hy1
  have hvS : (0 : ℝ) < v * (S : ℝ) := lt_of_lt_of_le hy1R hy.1
  have hv : 0 < v := by nlinarith
  have hy2R : (0 : ℝ) < (y.2 : ℝ) := lt_of_lt_of_le hvS hy.2
  have hy2 : 0 < y.2 := by exact_mod_cast hy2R
  unfold memI divPosI
  have heq : u / v * (S : ℝ) = (u * (S : ℝ)) * (S : ℝ) / (v * (S : ℝ)) := by
    field_simp [hS.ne', hv.ne']
  rw [heq]
  constructor
  · push_cast
    have hf1 := divFloor_le_div (a := x.1 * S) (b := y.1) hy1
    have hf2 := divFloor_le_div (a := x.1 * S) (b := y.2) hy2
    push_cast at hf1 hf2
    by_cases hx1 : (0 : ℝ) ≤ (x.1 : ℝ)
    · have h1 : (x.1 : ℝ) * (S : ℝ) / (y.2 : ℝ) ≤ (x.1 : ℝ) * (S : ℝ) / (v * (S : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg hx1 hS.le) hvS hy.2
      have h2 : (x.1 : ℝ) * (S : ℝ) / (v * (S : ℝ)) ≤ (u * (S : ℝ)) * (S : ℝ) / (v * (S : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.1 hS.le) hvS.le
      exact le_trans (min_le_right _ _) (le_trans hf2 (le_trans h1 h2))
    · have hx1' : (x.1 : ℝ) ≤ 0 := le_of_not_ge hx1
      have h1 : (x.1 : ℝ) * (S : ℝ) / (y.1 : ℝ) ≤ (x.1 : ℝ) * (S : ℝ) / (v * (S : ℝ)) := by
        rw [div_le_div_iff₀ hy1R hvS]
        have hxs : (x.1 : ℝ) * (S : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx1' hS.le
        nlinarith [hy.1]
      have h2 : (x.1 : ℝ) * (S : ℝ) / (v * (S : ℝ)) ≤ (u * (S : ℝ)) * (S : ℝ) / (v * (S : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.1 hS.le) hvS.le
      exact le_trans (min_le_left _ _) (le_trans hf1 (le_trans h1 h2))
  · push_cast
    have hc1 := div_le_divCeil (a := x.2 * S) (b := y.1) hy1
    have hc2 := div_le_divCeil (a := x.2 * S) (b := y.2) hy2
    push_cast at hc1 hc2
    by_cases hx2 : (0 : ℝ) ≤ (x.2 : ℝ)
    · have h1 : (u * (S : ℝ)) * (S : ℝ) / (v * (S : ℝ)) ≤ (x.2 : ℝ) * (S : ℝ) / (v * (S : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 hS.le) hvS.le
      have h2 : (x.2 : ℝ) * (S : ℝ) / (v * (S : ℝ)) ≤ (x.2 : ℝ) * (S : ℝ) / (y.1 : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg hx2 hS.le) hy1R hy.1
      exact le_trans (le_trans h1 (le_trans h2 hc1)) (le_max_left _ _)
    · have hx2' : (x.2 : ℝ) ≤ 0 := le_of_not_ge hx2
      have h1 : (u * (S : ℝ)) * (S : ℝ) / (v * (S : ℝ)) ≤ (x.2 : ℝ) * (S : ℝ) / (v * (S : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 hS.le) hvS.le
      have h2 : (x.2 : ℝ) * (S : ℝ) / (v * (S : ℝ)) ≤ (x.2 : ℝ) * (S : ℝ) / (y.2 : ℝ) := by
        rw [div_le_div_iff₀ hvS hy2R]
        have hxs : (x.2 : ℝ) * (S : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx2' hS.le
        nlinarith [hy.2]
      exact le_trans (le_trans h1 (le_trans h2 hc2)) (le_max_right _ _)

/-- Helper for non-negative scaled multiplication: `divFloor (a * b) S ≤ u * v * S`. -/
private lemma divFloor_mul_nonneg {a b : ℤ} {u v : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hau : (a : ℝ) ≤ u * (S : ℝ)) (hbv : (b : ℝ) ≤ v * (S : ℝ)) :
    ((divFloor (a * b) S : ℤ) : ℝ) ≤ u * v * (S : ℝ) := by
  have hS := S_pos_real
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
  have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
  have hf := divFloor_le_div (a := a * b) (b := S) S_pos
  push_cast at hf
  have hmul : (a : ℝ) * (b : ℝ) ≤ (u * (S : ℝ)) * (v * (S : ℝ)) :=
    mul_le_mul hau hbv hbR (le_trans haR hau)
  have hdiv : (a : ℝ) * (b : ℝ) / (S : ℝ) ≤ (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) :=
    div_le_div_of_nonneg_right hmul hS.le
  have heq : (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) = u * v * (S : ℝ) := by
    field_simp [hS.ne']
  linarith

/-- Helper for non-negative scaled multiplication: `u * v * S ≤ divCeil (a * b) S`. -/
private lemma mul_le_divCeil_nonneg {a b : ℤ} {u v : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hau : u * (S : ℝ) ≤ (a : ℝ)) (hbv : v * (S : ℝ) ≤ (b : ℝ)) :
    u * v * (S : ℝ) ≤ ((divCeil (a * b) S : ℤ) : ℝ) := by
  have hS := S_pos_real
  have hc := div_le_divCeil (a := a * b) (b := S) S_pos
  push_cast at hc
  have hmul : (u * (S : ℝ)) * (v * (S : ℝ)) ≤ (a : ℝ) * (b : ℝ) :=
    mul_le_mul hau hbv (mul_nonneg hv0 hS.le) (le_trans (mul_nonneg hu0 hS.le) hau)
  have hdiv : (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) ≤ (a : ℝ) * (b : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right hmul hS.le
  have heq : (u * (S : ℝ)) * (v * (S : ℝ)) / (S : ℝ) = u * v * (S : ℝ) := by
    field_simp [hS.ne']
  linarith

private lemma divFloor_nonneg_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ divFloor a b := by
  unfold divFloor
  exact Int.ediv_nonneg ha hb.le

/-! ## Section 2: Alternating Taylor bounds for `sin` and `cos` on `[0, ∞)` -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (h0 : 0 ≤ f 0) (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _; exact (hd t).continuousAt.continuousWithinAt
    · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact hpos t (Set.mem_Ici.mp (interior_subset ht))
  exact le_trans h0 (hm (Set.mem_Ici.mpr le_rfl) hx hx)

lemma cos_le_one_t (x : ℝ) : Real.cos x ≤ 1 := Real.cos_le_one x

lemma sin_le_poly1 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by simp) (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) hx
  linarith

lemma poly2_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (by simp)
    (fun t => by
      convert (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
      norm_num; ring)
    (fun t ht => by linarith [sin_le_poly1 ht]) hx
  linarith

lemma poly3_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
      convert hd using 1
      · funext u; simp [Pi.sub_apply]
      · norm_num; ring)
    (fun t ht => by linarith [poly2_le_cos ht]) hx
  linarith

lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by simp)
    (fun t => by
      have hd := (((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert hd using 1
      norm_num; ring)
    (fun t ht => by linarith [poly3_le_sin ht]) hx
  linarith

lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by simp)
    (fun t => by
      have hd := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert hd using 1
      · funext u; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring)
    (fun t ht => by linarith [cos_le_poly4 ht]) hx
  linarith

lemma poly6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      convert hd using 1
      norm_num; ring)
    (fun t ht => by linarith [sin_le_poly5 ht]) hx
  linarith

lemma poly7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
      convert hd using 1
      · funext u; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring)
    (fun t ht => by linarith [poly6_le_cos ht]) hx
  linarith

lemma cos_le_poly8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by simp)
    (fun t => by
      have hd := (((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
      convert hd using 1
      norm_num; ring)
    (fun t ht => by linarith [poly7_le_sin ht]) hx
  linarith

lemma sin_le_poly9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (by simp)
    (fun t => by
      have hd := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
        ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)
      convert hd using 1
      · funext u; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring)
    (fun t ht => by linarith [cos_le_poly8 ht]) hx
  linarith

lemma poly10_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800))
      convert hd using 1
      norm_num; ring)
    (fun t ht => by linarith [sin_le_poly9 ht]) hx
  linarith

lemma poly11_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤
      Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
      t ^ 11 / 39916800))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800))
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub ((hasDerivAt_pow 11 t).div_const 39916800))
      convert hd using 1
      · funext u; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring)
    (fun t ht => by linarith [poly10_le_cos ht]) hx
  linarith

lemma cos_le_poly12 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
      t ^ 11 / 39916800))
    (by simp)
    (fun t => by
      have hd := (((((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub ((hasDerivAt_pow 10 t).div_const 3628800)).add
        ((hasDerivAt_pow 12 t).div_const 479001600)).sub (Real.hasDerivAt_cos t)
      convert hd using 1
      norm_num; ring)
    (fun t ht => by linarith [poly11_le_sin ht]) hx
  linarith

/-! ## Section 3: Soundness of `sinSmallI`, `cosSmallI`, `sinCosPt`, `arctanNonnegI`, `fqPtI` -/

lemma memI_sinSmallI {I : ℤ × ℤ} {x : ℝ} (hI : memI I x) (hI0 : 0 ≤ I.1)
    (hx_pi : x ≤ Real.pi) : memI (sinSmallI I) (Real.sin x) := by
  have hS := S_pos_real
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ (I.1 : ℝ) := by exact_mod_cast hI0
    nlinarith [hI.1]
  have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx_pi
  have hsin1 : Real.sin x ≤ 1 := Real.sin_le_one x
  have hx2l_nn : 0 ≤ divFloor (I.1 * I.1) S := divFloor_nonneg_of_nonneg (mul_nonneg hI0 hI0) S_pos
  have hx2l : ((divFloor (I.1 * I.1) S : ℤ) : ℝ) ≤ x ^ 2 * (S : ℝ) := by
    simpa [sq] using divFloor_mul_nonneg hI0 hI0 hI.1 hI.1
  have hx2u : x ^ 2 * (S : ℝ) ≤ ((divCeil (I.2 * I.2) S : ℤ) : ℝ) := by
    simpa [sq] using mul_le_divCeil_nonneg hx0 hx0 hI.2 hI.2
  have hx3l_nn : 0 ≤ divFloor (divFloor (I.1 * I.1) S * I.1) S :=
    divFloor_nonneg_of_nonneg (mul_nonneg hx2l_nn hI0) S_pos
  have hx3l : ((divFloor (divFloor (I.1 * I.1) S * I.1) S : ℤ) : ℝ) ≤ x ^ 3 * (S : ℝ) := by
    simpa [pow_succ] using divFloor_mul_nonneg hx2l_nn hI0 hx2l hI.1
  have hx3u : x ^ 3 * (S : ℝ) ≤ ((divCeil (divCeil (I.2 * I.2) S * I.2) S : ℤ) : ℝ) := by
    simpa [pow_succ] using mul_le_divCeil_nonneg (sq_nonneg x) hx0 hx2u hI.2
  have hx5l_nn : 0 ≤ divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S :=
    divFloor_nonneg_of_nonneg (mul_nonneg hx3l_nn hx2l_nn) S_pos
  have hx5l : ((divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S : ℤ) : ℝ) ≤
      x ^ 5 * (S : ℝ) := by
    have h := divFloor_mul_nonneg hx3l_nn hx2l_nn hx3l hx2l
    rwa [show x ^ 3 * x ^ 2 = x ^ 5 by ring] at h
  have hx5u : x ^ 5 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 3) (sq_nonneg x) hx3u hx2u
    rwa [show x ^ 3 * x ^ 2 = x ^ 5 by ring] at h
  have hx7l_nn : 0 ≤ divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S :=
    divFloor_nonneg_of_nonneg (mul_nonneg hx5l_nn hx2l_nn) S_pos
  have hx7l : ((divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S : ℤ) : ℝ) ≤ x ^ 7 * (S : ℝ) := by
    have h := divFloor_mul_nonneg hx5l_nn hx2l_nn hx5l hx2l
    rwa [show x ^ 5 * x ^ 2 = x ^ 7 by ring] at h
  have hx7u : x ^ 7 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 5) (sq_nonneg x) hx5u hx2u
    rwa [show x ^ 5 * x ^ 2 = x ^ 7 by ring] at h
  have hx9l : ((divFloor (divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S : ℤ) : ℝ) ≤ x ^ 9 * (S : ℝ) := by
    have h := divFloor_mul_nonneg hx7l_nn hx2l_nn hx7l hx2l
    rwa [show x ^ 7 * x ^ 2 = x ^ 9 by ring] at h
  have hx9u : x ^ 9 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 7) (sq_nonneg x) hx7u hx2u
    rwa [show x ^ 7 * x ^ 2 = x ^ 9 by ring] at h
  have hx11u : x ^ 11 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 9) (sq_nonneg x) hx9u hx2u
    rwa [show x ^ 9 * x ^ 2 = x ^ 11 by ring] at h
  unfold memI sinSmallI
  dsimp only
  constructor
  · push_cast
    apply max_le (mul_nonneg hsin0 hS.le)
    have hlow := poly11_le_sin hx0
    have hc3 := div_le_divCeil (a := divCeil (divCeil (I.2 * I.2) S * I.2) S) (b := 6) (by decide)
    have hf5 := divFloor_le_div (a := divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S) (b := 120) (by decide)
    have hc7 := div_le_divCeil (a := divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S) (b := 5040) (by decide)
    have hf9 := divFloor_le_div (a := divFloor (divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S) (b := 362880) (by decide)
    have hc11 := div_le_divCeil (a := divCeil (divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S) (b := 39916800) (by decide)
    push_cast at hc3 hf5 hc7 hf9 hc11
    have hmulS : (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
        x ^ 11 / 39916800) * (S : ℝ) ≤ Real.sin x * (S : ℝ) :=
      mul_le_mul_of_nonneg_right hlow hS.le
    linarith [hI.1]
  · push_cast
    apply le_min (by nlinarith)
    have hhi := sin_le_poly9 hx0
    have hf3 := divFloor_le_div (a := divFloor (divFloor (I.1 * I.1) S * I.1) S) (b := 6) (by decide)
    have hc5 := div_le_divCeil (a := divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S) (b := 120) (by decide)
    have hf7 := divFloor_le_div (a := divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * I.1) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S) (b := 5040) (by decide)
    have hc9 := div_le_divCeil (a := divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * I.2) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S) (b := 362880) (by decide)
    push_cast at hf3 hc5 hf7 hc9
    have hmulS : Real.sin x * (S : ℝ) ≤
        (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) * (S : ℝ) :=
      mul_le_mul_of_nonneg_right hhi hS.le
    linarith [hI.2]

lemma memI_cosSmallI {I : ℤ × ℤ} {x : ℝ} (hI : memI I x) (hI0 : 0 ≤ I.1) :
    memI (cosSmallI I) (Real.cos x) := by
  have hS := S_pos_real
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ (I.1 : ℝ) := by exact_mod_cast hI0
    nlinarith [hI.1]
  have hcos_lo : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have hcos_hi : Real.cos x ≤ 1 := Real.cos_le_one x
  have hx2l_nn : 0 ≤ divFloor (I.1 * I.1) S := divFloor_nonneg_of_nonneg (mul_nonneg hI0 hI0) S_pos
  have hx2l : ((divFloor (I.1 * I.1) S : ℤ) : ℝ) ≤ x ^ 2 * (S : ℝ) := by
    simpa [sq] using divFloor_mul_nonneg hI0 hI0 hI.1 hI.1
  have hx2u : x ^ 2 * (S : ℝ) ≤ ((divCeil (I.2 * I.2) S : ℤ) : ℝ) := by
    simpa [sq] using mul_le_divCeil_nonneg hx0 hx0 hI.2 hI.2
  have hx4l_nn : 0 ≤ divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S :=
    divFloor_nonneg_of_nonneg (mul_nonneg hx2l_nn hx2l_nn) S_pos
  have hx4l : ((divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S : ℤ) : ℝ) ≤
      x ^ 4 * (S : ℝ) := by
    have h := divFloor_mul_nonneg hx2l_nn hx2l_nn hx2l hx2l
    rwa [show x ^ 2 * x ^ 2 = x ^ 4 by ring] at h
  have hx4u : x ^ 4 * (S : ℝ) ≤
      ((divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (sq_nonneg x) (sq_nonneg x) hx2u hx2u
    rwa [show x ^ 2 * x ^ 2 = x ^ 4 by ring] at h
  have hx6l_nn : 0 ≤ divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S :=
    divFloor_nonneg_of_nonneg (mul_nonneg hx4l_nn hx2l_nn) S_pos
  have hx6l : ((divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S : ℤ) : ℝ) ≤ x ^ 6 * (S : ℝ) := by
    have h := divFloor_mul_nonneg hx4l_nn hx2l_nn hx4l hx2l
    rwa [show x ^ 4 * x ^ 2 = x ^ 6 by ring] at h
  have hx6u : x ^ 6 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 4) (sq_nonneg x) hx4u hx2u
    rwa [show x ^ 4 * x ^ 2 = x ^ 6 by ring] at h
  have hx8l_nn : 0 ≤ divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S :=
    divFloor_nonneg_of_nonneg (mul_nonneg hx6l_nn hx2l_nn) S_pos
  have hx8l : ((divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S : ℤ) : ℝ) ≤ x ^ 8 * (S : ℝ) := by
    have h := divFloor_mul_nonneg hx6l_nn hx2l_nn hx6l hx2l
    rwa [show x ^ 6 * x ^ 2 = x ^ 8 by ring] at h
  have hx8u : x ^ 8 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 6) (sq_nonneg x) hx6u hx2u
    rwa [show x ^ 6 * x ^ 2 = x ^ 8 by ring] at h
  have hx10l : ((divFloor (divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S *
      divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S : ℤ) : ℝ) ≤
      x ^ 10 * (S : ℝ) := by
    have h := divFloor_mul_nonneg hx8l_nn hx2l_nn hx8l hx2l
    rwa [show x ^ 8 * x ^ 2 = x ^ 10 by ring] at h
  have hx10u : x ^ 10 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 8) (sq_nonneg x) hx8u hx2u
    rwa [show x ^ 8 * x ^ 2 = x ^ 10 by ring] at h
  have hx12u : x ^ 12 * (S : ℝ) ≤
      ((divCeil (divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S *
        divCeil (I.2 * I.2) S) S : ℤ) : ℝ) := by
    have h := mul_le_divCeil_nonneg (pow_nonneg hx0 10) (sq_nonneg x) hx10u hx2u
    rwa [show x ^ 10 * x ^ 2 = x ^ 12 by ring] at h
  unfold memI cosSmallI
  dsimp only
  constructor
  · push_cast
    apply max_le (by nlinarith)
    have hlow := poly10_le_cos hx0
    have hc2 := div_le_divCeil (a := divCeil (I.2 * I.2) S) (b := 2) (by decide)
    have hf4 := divFloor_le_div (a := divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S) (b := 24) (by decide)
    have hc6 := div_le_divCeil (a := divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S) (b := 720) (by decide)
    have hf8 := divFloor_le_div (a := divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S) (b := 40320) (by decide)
    have hc10 := div_le_divCeil (a := divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S) (b := 3628800) (by decide)
    push_cast at hc2 hf4 hc6 hf8 hc10
    have hmulS : (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
        x ^ 10 / 3628800) * (S : ℝ) ≤ Real.cos x * (S : ℝ) :=
      mul_le_mul_of_nonneg_right hlow hS.le
    linarith
  · push_cast
    apply le_min (by nlinarith)
    have hhi := cos_le_poly12 hx0
    have hf2 := divFloor_le_div (a := divFloor (I.1 * I.1) S) (b := 2) (by decide)
    have hc4 := div_le_divCeil (a := divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S) (b := 24) (by decide)
    have hf6 := divFloor_le_div (a := divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S) (b := 720) (by decide)
    have hc8 := div_le_divCeil (a := divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S) (b := 40320) (by decide)
    have hf10 := divFloor_le_div (a := divFloor (divFloor (divFloor (divFloor (divFloor (I.1 * I.1) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S * divFloor (I.1 * I.1) S) S) (b := 3628800) (by decide)
    have hc12 := div_le_divCeil (a := divCeil (divCeil (divCeil (divCeil (divCeil (divCeil (I.2 * I.2) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S * divCeil (I.2 * I.2) S) S) (b := 479001600) (by decide)
    push_cast at hf2 hc4 hf6 hc8 hf10 hc12
    have hmulS : Real.cos x * (S : ℝ) ≤
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
          x ^ 10 / 3628800 + x ^ 12 / 479001600) * (S : ℝ) :=
      mul_le_mul_of_nonneg_right hhi hS.le
    linarith

lemma memI_sinCosPt {tInt : ℤ} (ht0 : 0 ≤ tInt) (ht_le : tInt ≤ piLo) :
    memI (sinCosPt tInt).1 (Real.sin ((tInt : ℝ) / (S : ℝ))) ∧
    memI (sinCosPt tInt).2 (Real.cos ((tInt : ℝ) / (S : ℝ))) := by
  have hS := S_pos_real
  have hpi := memI_pi
  have ht_le_pi : (tInt : ℝ) / (S : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hS]
    have h1 : (tInt : ℝ) ≤ (piLo : ℝ) := by exact_mod_cast ht_le
    linarith [hpi.1]
  unfold sinCosPt
  split_ifs with h
  · exact ⟨memI_sinSmallI (memI_pt tInt) ht0 ht_le_pi, memI_cosSmallI (memI_pt tInt) ht0⟩
  · have hr_mem : memI (piLo - tInt, piHi - tInt) (Real.pi - (tInt : ℝ) / (S : ℝ)) := by
      simpa [subI] using memI_subI hpi (memI_pt tInt)
    have hr0 : 0 ≤ piLo - tInt := by omega
    have hr_le_pi : Real.pi - (tInt : ℝ) / (S : ℝ) ≤ Real.pi := by
      have : (0 : ℝ) ≤ (tInt : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast ht0) hS.le
      linarith
    have hs := memI_sinSmallI hr_mem hr0 hr_le_pi
    have hc := memI_negI (memI_cosSmallI hr_mem hr0)
    rw [Real.sin_pi_sub] at hs
    rw [Real.cos_pi_sub, neg_neg] at hc
    exact ⟨hs, hc⟩

lemma memI_arctanNonnegI {y : ℤ × ℤ} {v : ℝ} (hy : memI y v) (hy0 : 0 ≤ y.1) :
    memI (arctanNonnegI y) (Real.arctan v) := by
  have hS := S_pos_real
  have hy1R : (0 : ℝ) ≤ (y.1 : ℝ) := by exact_mod_cast hy0
  have hv0 : 0 ≤ v := by nlinarith [hy.1]
  have hy2R : (0 : ℝ) ≤ (y.2 : ℝ) := le_trans (mul_nonneg hv0 hS.le) hy.2
  have hy2_0 : 0 ≤ y.2 := by exact_mod_cast hy2R
  set xl : ℝ := (y.1 : ℝ) / (S : ℝ)
  set xh : ℝ := (y.2 : ℝ) / (S : ℝ)
  have hxl0 : 0 ≤ xl := div_nonneg hy1R hS.le
  have hxh0 : 0 ≤ xh := div_nonneg hy2R hS.le
  have hxl_le : xl ≤ v := by rw [div_le_iff₀ hS]; exact hy.1
  have hv_le : v ≤ xh := by rw [le_div_iff₀ hS]; exact hy.2
  have hxl_S : xl * (S : ℝ) = (y.1 : ℝ) := div_mul_cancel₀ _ hS.ne'
  have hxh_S : xh * (S : ℝ) = (y.2 : ℝ) := div_mul_cancel₀ _ hS.ne'
  unfold memI arctanNonnegI
  dsimp only
  constructor
  · push_cast
    apply max_le (mul_nonneg (Real.arctan_nonneg.mpr hv0) hS.le)
    have hmono : Real.arctan xl ≤ Real.arctan v := Real.arctan_mono hxl_le
    have hpoly := poly7_le_arctan hxl0
    have hl2_nn : 0 ≤ divFloor (y.1 * y.1) S := divFloor_nonneg_of_nonneg (mul_nonneg hy0 hy0) S_pos
    have hl2l : ((divFloor (y.1 * y.1) S : ℤ) : ℝ) ≤ xl ^ 2 * (S : ℝ) := by
      simpa [sq] using divFloor_mul_nonneg hy0 hy0 (le_of_eq hxl_S.symm) (le_of_eq hxl_S.symm)
    have hl2u : xl ^ 2 * (S : ℝ) ≤ ((divCeil (y.1 * y.1) S : ℤ) : ℝ) := by
      simpa [sq] using mul_le_divCeil_nonneg hxl0 hxl0 (le_of_eq hxl_S) (le_of_eq hxl_S)
    have hl3u : xl ^ 3 * (S : ℝ) ≤ ((divCeil (divCeil (y.1 * y.1) S * y.1) S : ℤ) : ℝ) := by
      simpa [pow_succ] using mul_le_divCeil_nonneg (sq_nonneg xl) hxl0 hl2u (le_of_eq hxl_S)
    have hl4l_nn : 0 ≤ divFloor (divFloor (y.1 * y.1) S * divFloor (y.1 * y.1) S) S :=
      divFloor_nonneg_of_nonneg (mul_nonneg hl2_nn hl2_nn) S_pos
    have hl4l : ((divFloor (divFloor (y.1 * y.1) S * divFloor (y.1 * y.1) S) S : ℤ) : ℝ) ≤
        xl ^ 4 * (S : ℝ) := by
      have h := divFloor_mul_nonneg hl2_nn hl2_nn hl2l hl2l
      rwa [show xl ^ 2 * xl ^ 2 = xl ^ 4 by ring] at h
    have hl5l : ((divFloor (divFloor (divFloor (y.1 * y.1) S * divFloor (y.1 * y.1) S) S * y.1) S : ℤ) : ℝ) ≤
        xl ^ 5 * (S : ℝ) := by
      have h := divFloor_mul_nonneg hl4l_nn hy0 hl4l (le_of_eq hxl_S.symm)
      rwa [show xl ^ 4 * xl = xl ^ 5 by ring] at h
    have hl4u : xl ^ 4 * (S : ℝ) ≤
        ((divCeil (divCeil (y.1 * y.1) S * divCeil (y.1 * y.1) S) S : ℤ) : ℝ) := by
      have h := mul_le_divCeil_nonneg (sq_nonneg xl) (sq_nonneg xl) hl2u hl2u
      rwa [show xl ^ 2 * xl ^ 2 = xl ^ 4 by ring] at h
    have hl7u : xl ^ 7 * (S : ℝ) ≤
        ((divCeil (divCeil (divCeil (y.1 * y.1) S * divCeil (y.1 * y.1) S) S *
          divCeil (divCeil (y.1 * y.1) S * y.1) S) S : ℤ) : ℝ) := by
      have h := mul_le_divCeil_nonneg (pow_nonneg hxl0 4) (pow_nonneg hxl0 3) hl4u hl3u
      rwa [show xl ^ 4 * xl ^ 3 = xl ^ 7 by ring] at h
    have hc3 := div_le_divCeil (a := divCeil (divCeil (y.1 * y.1) S * y.1) S) (b := 3) (by decide)
    have hf5 := divFloor_le_div (a := divFloor (divFloor (divFloor (y.1 * y.1) S * divFloor (y.1 * y.1) S) S * y.1) S) (b := 5) (by decide)
    have hc7 := div_le_divCeil (a := divCeil (divCeil (divCeil (y.1 * y.1) S * divCeil (y.1 * y.1) S) S * divCeil (divCeil (y.1 * y.1) S * y.1) S) S) (b := 7) (by decide)
    push_cast at hc3 hf5 hc7
    have hmulS : (xl - xl ^ 3 / 3 + xl ^ 5 / 5 - xl ^ 7 / 7) * (S : ℝ) ≤ Real.arctan v * (S : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hpoly hmono) hS.le
    linarith
  · push_cast
    have hmono : Real.arctan v ≤ Real.arctan xh := Real.arctan_mono hv_le
    have hpoly := arctan_le_poly9 hxh0
    have hh2_nn : 0 ≤ divFloor (y.2 * y.2) S := divFloor_nonneg_of_nonneg (mul_nonneg hy2_0 hy2_0) S_pos
    have hh2l : ((divFloor (y.2 * y.2) S : ℤ) : ℝ) ≤ xh ^ 2 * (S : ℝ) := by
      simpa [sq] using divFloor_mul_nonneg hy2_0 hy2_0 (le_of_eq hxh_S.symm) (le_of_eq hxh_S.symm)
    have hh2u : xh ^ 2 * (S : ℝ) ≤ ((divCeil (y.2 * y.2) S : ℤ) : ℝ) := by
      simpa [sq] using mul_le_divCeil_nonneg hxh0 hxh0 (le_of_eq hxh_S) (le_of_eq hxh_S)
    have hh3_nn : 0 ≤ divFloor (divFloor (y.2 * y.2) S * y.2) S :=
      divFloor_nonneg_of_nonneg (mul_nonneg hh2_nn hy2_0) S_pos
    have hh3l : ((divFloor (divFloor (y.2 * y.2) S * y.2) S : ℤ) : ℝ) ≤ xh ^ 3 * (S : ℝ) := by
      simpa [pow_succ] using divFloor_mul_nonneg hh2_nn hy2_0 hh2l (le_of_eq hxh_S.symm)
    have hh4u : xh ^ 4 * (S : ℝ) ≤
        ((divCeil (divCeil (y.2 * y.2) S * divCeil (y.2 * y.2) S) S : ℤ) : ℝ) := by
      have h := mul_le_divCeil_nonneg (sq_nonneg xh) (sq_nonneg xh) hh2u hh2u
      rwa [show xh ^ 2 * xh ^ 2 = xh ^ 4 by ring] at h
    have hh5u : xh ^ 5 * (S : ℝ) ≤
        ((divCeil (divCeil (divCeil (y.2 * y.2) S * divCeil (y.2 * y.2) S) S * y.2) S : ℤ) : ℝ) := by
      have h := mul_le_divCeil_nonneg (pow_nonneg hxh0 4) hxh0 hh4u (le_of_eq hxh_S)
      rwa [show xh ^ 4 * xh = xh ^ 5 by ring] at h
    have hh4l_nn : 0 ≤ divFloor (divFloor (y.2 * y.2) S * divFloor (y.2 * y.2) S) S :=
      divFloor_nonneg_of_nonneg (mul_nonneg hh2_nn hh2_nn) S_pos
    have hh4l : ((divFloor (divFloor (y.2 * y.2) S * divFloor (y.2 * y.2) S) S : ℤ) : ℝ) ≤
        xh ^ 4 * (S : ℝ) := by
      have h := divFloor_mul_nonneg hh2_nn hh2_nn hh2l hh2l
      rwa [show xh ^ 2 * xh ^ 2 = xh ^ 4 by ring] at h
    have hh7l : ((divFloor (divFloor (divFloor (y.2 * y.2) S * divFloor (y.2 * y.2) S) S *
        divFloor (divFloor (y.2 * y.2) S * y.2) S) S : ℤ) : ℝ) ≤ xh ^ 7 * (S : ℝ) := by
      have h := divFloor_mul_nonneg hh4l_nn hh3_nn hh4l hh3l
      rwa [show xh ^ 4 * xh ^ 3 = xh ^ 7 by ring] at h
    have hh7u : xh ^ 7 * (S : ℝ) ≤
        ((divCeil (divCeil (divCeil (divCeil (y.2 * y.2) S * divCeil (y.2 * y.2) S) S * y.2) S *
          divCeil (y.2 * y.2) S) S : ℤ) : ℝ) := by
      have h := mul_le_divCeil_nonneg (pow_nonneg hxh0 5) (sq_nonneg xh) hh5u hh2u
      rwa [show xh ^ 5 * xh ^ 2 = xh ^ 7 by ring] at h
    have hh9u : xh ^ 9 * (S : ℝ) ≤
        ((divCeil (divCeil (divCeil (divCeil (divCeil (y.2 * y.2) S * divCeil (y.2 * y.2) S) S * y.2) S *
          divCeil (y.2 * y.2) S) S * divCeil (y.2 * y.2) S) S : ℤ) : ℝ) := by
      have h := mul_le_divCeil_nonneg (pow_nonneg hxh0 7) (sq_nonneg xh) hh7u hh2u
      rwa [show xh ^ 7 * xh ^ 2 = xh ^ 9 by ring] at h
    have hf3 := divFloor_le_div (a := divFloor (divFloor (y.2 * y.2) S * y.2) S) (b := 3) (by decide)
    have hc5 := div_le_divCeil (a := divCeil (divCeil (divCeil (y.2 * y.2) S * divCeil (y.2 * y.2) S) S * y.2) S) (b := 5) (by decide)
    have hf7 := divFloor_le_div (a := divFloor (divFloor (divFloor (y.2 * y.2) S * divFloor (y.2 * y.2) S) S * divFloor (divFloor (y.2 * y.2) S * y.2) S) S) (b := 7) (by decide)
    have hc9 := div_le_divCeil (a := divCeil (divCeil (divCeil (divCeil (divCeil (y.2 * y.2) S * divCeil (y.2 * y.2) S) S * y.2) S * divCeil (y.2 * y.2) S) S * divCeil (y.2 * y.2) S) S) (b := 9) (by decide)
    push_cast at hf3 hc5 hf7 hc9
    have hmulS : Real.arctan v * (S : ℝ) ≤
        (xh - xh ^ 3 / 3 + xh ^ 5 / 5 - xh ^ 7 / 7 + xh ^ 9 / 9) * (S : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hmono hpoly) hS.le
    linarith

private lemma cosSmallI_ge_neg_S (I : ℤ × ℤ) : -S ≤ (cosSmallI I).1 := by
  unfold cosSmallI; exact le_max_left _ _

private lemma cosSmallI_le_S (I : ℤ × ℤ) : (cosSmallI I).2 ≤ S := by
  unfold cosSmallI; exact min_le_left _ _

private lemma sinCosPt_cos_bounds (tInt : ℤ) :
    -S ≤ (sinCosPt tInt).2.1 ∧ (sinCosPt tInt).2.2 ≤ S := by
  unfold sinCosPt
  split_ifs
  · exact ⟨cosSmallI_ge_neg_S _, cosSmallI_le_S _⟩
  · unfold negI
    exact ⟨by linarith [cosSmallI_le_S (piLo - tInt, piHi - tInt)],
           by linarith [cosSmallI_ge_neg_S (piLo - tInt, piHi - tInt)]⟩

private lemma one_add_mulI_pos' {qI cI : ℤ × ℤ}
    (hq0 : 0 ≤ qI.1) (hq12 : qI.1 ≤ qI.2) (hq_lt : qI.2 < S / 2)
    (hc1 : -S ≤ cI.1) (hc12 : cI.1 ≤ cI.2) :
    0 < (addI (S, S) (mulI qI cI)).1 := by
  have hS0 : 0 < S := S_pos
  unfold addI mulI divFloor
  dsimp only
  have hm : -(qI.2 * S) ≤ min (min (qI.1 * cI.1) (qI.1 * cI.2)) (min (qI.2 * cI.1) (qI.2 * cI.2)) := by
    apply le_min <;> apply le_min <;> nlinarith
  have hd : -qI.2 ≤ min (min (qI.1 * cI.1) (qI.1 * cI.2)) (min (qI.2 * cI.1) (qI.2 * cI.2)) / S := by
    have hq : -qI.2 = (-(qI.2 * S)) / S := by
      rw [show -(qI.2 * S) = (-qI.2) * S by ring, Int.mul_ediv_cancel _ S_pos.ne']
    rw [hq]
    exact Int.ediv_le_ediv S_pos hm
  have hS2 : S / 2 < S := by decide
  omega

private lemma one_sub_mulI_pos' {qI cI : ℤ × ℤ}
    (hq0 : 0 ≤ qI.1) (hq12 : qI.1 ≤ qI.2) (hq_lt : qI.2 < S / 2)
    (hc12 : cI.1 ≤ cI.2) (hc2 : cI.2 ≤ S) :
    0 < (subI (S, S) (mulI qI cI)).1 := by
  have hS0 : 0 < S := S_pos
  unfold subI mulI divCeil
  dsimp only
  have hm : max (max (qI.1 * cI.1) (qI.1 * cI.2)) (max (qI.2 * cI.1) (qI.2 * cI.2)) ≤ qI.2 * S := by
    apply max_le <;> apply max_le <;> nlinarith
  have hneg : -(qI.2 * S) ≤ -max (max (qI.1 * cI.1) (qI.1 * cI.2)) (max (qI.2 * cI.1) (qI.2 * cI.2)) := by
    linarith
  have hd : -qI.2 ≤ (-max (max (qI.1 * cI.1) (qI.1 * cI.2)) (max (qI.2 * cI.1) (qI.2 * cI.2))) / S := by
    have hq : -qI.2 = (-(qI.2 * S)) / S := by
      rw [show -(qI.2 * S) = (-qI.2) * S by ring, Int.mul_ediv_cancel _ S_pos.ne']
    rw [hq]
    exact Int.ediv_le_ediv S_pos hneg
  have hS2 : S / 2 < S := by decide
  omega

private lemma memI_clamp_nonneg {I : ℤ × ℤ} {x : ℝ} (hI : memI I x) (hx : 0 ≤ x) :
    memI (max 0 I.1, max 0 I.2) x := by
  have hS := S_pos_real
  unfold memI at *
  push_cast
  exact ⟨max_le (mul_nonneg hx hS.le) hI.1, le_trans hI.2 (le_max_right _ _)⟩

lemma memI_fqPtI {qI : ℤ × ℤ} {q : ℝ} {tInt : ℤ}
    (hqI : memI qI q) (hq0 : 0 ≤ qI.1) (hq_lt : qI.2 < S / 2)
    (ht0 : 0 ≤ tInt) (ht_le : tInt ≤ piLo) :
    memI (fqPtI qI tInt) (isoscelesAreaFunction q ((tInt : ℝ) / (S : ℝ))) := by
  have hS := S_pos_real
  have hq12 : qI.1 ≤ qI.2 := by
    have : (qI.1 : ℝ) ≤ (qI.2 : ℝ) := le_trans hqI.1 hqI.2
    exact_mod_cast this
  have hq_nn : 0 ≤ q := by
    have : (0 : ℝ) ≤ (qI.1 : ℝ) := by exact_mod_cast hq0
    nlinarith [hqI.1]
  unfold fqPtI
  split_ifs with hq_zero
  · have hq_eq : q = 0 := by
      have : (qI.2 : ℝ) ≤ 0 := by exact_mod_cast hq_zero
      nlinarith [hqI.2]
    subst hq_eq
    unfold memI isoscelesAreaFunction
    simp
  · obtain ⟨hs, hc⟩ := memI_sinCosPt ht0 ht_le
    have hc12 : (sinCosPt tInt).2.1 ≤ (sinCosPt tInt).2.2 := by
      have : ((sinCosPt tInt).2.1 : ℝ) ≤ ((sinCosPt tInt).2.2 : ℝ) := le_trans hc.1 hc.2
      exact_mod_cast this
    have hc_b := sinCosPt_cos_bounds tInt
    have hden_pos : 0 < (addI (S, S) (mulI qI (sinCosPt tInt).2)).1 :=
      one_add_mulI_pos' hq0 hq12 hq_lt hc_b.1 hc12
    have hsin_nn : 0 ≤ Real.sin ((tInt : ℝ) / (S : ℝ)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by exact_mod_cast ht0) hS.le)
      rw [div_le_iff₀ hS]
      have h1 : (tInt : ℝ) ≤ (piLo : ℝ) := by exact_mod_cast ht_le
      linarith [memI_pi.1]
    have hnum := memI_clamp_nonneg (memI_mulI hqI hs) (mul_nonneg hq_nn hsin_nn)
    have hden := memI_addI (by simpa using memI_const_int 1) (memI_mulI hqI hc)
    have hden_R : 0 < 1 + q * Real.cos ((tInt : ℝ) / (S : ℝ)) := by
      have : (0 : ℝ) < ((addI (S, S) (mulI qI (sinCosPt tInt).2)).1 : ℝ) := by exact_mod_cast hden_pos
      nlinarith [hden.1]
    have hy := memI_clamp_nonneg (memI_divPosI hnum hden hden_pos)
      (div_nonneg (mul_nonneg hq_nn hsin_nn) hden_R.le)
    have ha := memI_arctanNonnegI hy (le_max_left _ _)
    unfold memI isoscelesAreaFunction at *
    push_cast
    constructor <;> linarith

lemma evalAcuteHi_sound {qMaxI bI : ℤ × ℤ} {qMax b : ℝ} {tInt : ℤ}
    (hqI : memI qMaxI qMax) (hbI : memI bI b)
    (hq0 : 0 ≤ qMaxI.1) (hq_lt : qMaxI.2 < S / 2)
    (ht0 : 0 ≤ tInt) (ht_le : tInt ≤ piLo) (ht_even : tInt % 2 = 0) :
    envelopeG qMax b ((tInt : ℝ) / (S : ℝ)) * (S : ℝ) ≤ (evalAcuteHi qMaxI bI tInt : ℝ) := by
  have hS := S_pos_real
  have hq12 : qMaxI.1 ≤ qMaxI.2 := by
    have : (qMaxI.1 : ℝ) ≤ (qMaxI.2 : ℝ) := le_trans hqI.1 hqI.2
    exact_mod_cast this
  have hq_nn : 0 ≤ qMax := by
    have : (0 : ℝ) ≤ (qMaxI.1 : ℝ) := by exact_mod_cast hq0
    nlinarith [hqI.1]
  have hhalf_eq : ((tInt / 2 : ℤ) : ℝ) / (S : ℝ) = ((tInt : ℝ) / (S : ℝ)) / 2 := by
    have h2 : (tInt / 2) * 2 = tInt := by omega
    have h2R : ((tInt / 2 : ℤ) : ℝ) * 2 = (tInt : ℝ) := by exact_mod_cast h2
    field_simp [hS.ne']
    linarith
  have hhalf0 : 0 ≤ tInt / 2 := by omega
  have hhalf_le : tInt / 2 ≤ piLo := by omega
  obtain ⟨hsH, hcH⟩ := memI_sinCosPt hhalf0 hhalf_le
  have hcH12 : (sinCosPt (tInt / 2)).2.1 ≤ (sinCosPt (tInt / 2)).2.2 := by
    have : ((sinCosPt (tInt / 2)).2.1 : ℝ) ≤ ((sinCosPt (tInt / 2)).2.2 : ℝ) := le_trans hcH.1 hcH.2
    exact_mod_cast this
  have hcH_b := sinCosPt_cos_bounds (tInt / 2)
  have hden1_pos : 0 < (subI (S, S) (mulI qMaxI (sinCosPt (tInt / 2)).2)).1 :=
    one_sub_mulI_pos' hq0 hq12 hq_lt hcH12 hcH_b.2
  have hsinH_nn : 0 ≤ Real.sin (((tInt / 2 : ℤ) : ℝ) / (S : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by exact_mod_cast hhalf0) hS.le)
    rw [div_le_iff₀ hS]
    have h1 : ((tInt / 2 : ℤ) : ℝ) ≤ (piLo : ℝ) := by exact_mod_cast hhalf_le
    linarith [memI_pi.1]
  have hnum1 := memI_clamp_nonneg (memI_mulI hqI hsH) (mul_nonneg hq_nn hsinH_nn)
  have hden1 := memI_subI (by simpa using memI_const_int 1) (memI_mulI hqI hcH)
  have hden1_R : 0 < 1 - qMax * Real.cos (((tInt / 2 : ℤ) : ℝ) / (S : ℝ)) := by
    have : (0 : ℝ) < ((subI (S, S) (mulI qMaxI (sinCosPt (tInt / 2)).2)).1 : ℝ) := by
      exact_mod_cast hden1_pos
    nlinarith [hden1.1]
  have hy1 := memI_clamp_nonneg (memI_divPosI hnum1 hden1 hden1_pos)
    (div_nonneg (mul_nonneg hq_nn hsinH_nn) hden1_R.le)
  let y1I := (max 0 (divPosI (max 0 (mulI qMaxI (sinCosPt (tInt / 2)).1).1,
      max 0 (mulI qMaxI (sinCosPt (tInt / 2)).1).2)
      (subI (S, S) (mulI qMaxI (sinCosPt (tInt / 2)).2))).1,
    max 0 (divPosI (max 0 (mulI qMaxI (sinCosPt (tInt / 2)).1).1,
      max 0 (mulI qMaxI (sinCosPt (tInt / 2)).1).2)
      (subI (S, S) (mulI qMaxI (sinCosPt (tInt / 2)).2))).2)
  have ha1 := memI_arctanNonnegI (y := y1I) hy1 (le_max_left _ _)
  have hf1_eq : isoscelesAreaFunction qMax (Real.pi - ((tInt : ℝ) / (S : ℝ)) / 2) =
      2 * Real.arctan (qMax * Real.sin (((tInt / 2 : ℤ) : ℝ) / (S : ℝ)) /
        (1 - qMax * Real.cos (((tInt / 2 : ℤ) : ℝ) / (S : ℝ)))) := by
    rw [← hhalf_eq]
    unfold isoscelesAreaFunction
    rw [Real.sin_pi_sub, Real.cos_pi_sub]
    ring_nf
  have hf1 : memI (2 * (arctanNonnegI y1I).1, 2 * (arctanNonnegI y1I).2)
      (isoscelesAreaFunction qMax (Real.pi - ((tInt : ℝ) / (S : ℝ)) / 2)) := by
    rw [hf1_eq]
    unfold memI at ha1 ⊢
    push_cast
    constructor <;> linarith
  have hf2 := memI_fqPtI hqI hq0 hq_lt ht0 ht_le
  have h2b := memI_subI (by simpa using memI_const_int 2) hbI
  have hterm1 := memI_mulI h2b hf1
  have hterm3 : memI (mulI bI (tInt / 2, tInt / 2)) ((b / 2) * ((tInt : ℝ) / (S : ℝ))) := by
    have h := memI_mulI hbI (memI_pt (tInt / 2))
    rw [hhalf_eq] at h
    convert h using 1
    ring
  have htot := memI_subI (memI_addI hterm1 hf2) hterm3
  exact htot.2

lemma evalObtuseHi_sound {qLoI qHiI bI : ℤ × ℤ} {qLo qHi b : ℝ} {uInt : ℤ}
    (hqLoI : memI qLoI qLo) (hqHiI : memI qHiI qHi) (hbI : memI bI b)
    (hqLo0 : 0 ≤ qLoI.1) (hqLo_lt : qLoI.2 < S / 2)
    (hqHi0 : 0 ≤ qHiI.1) (hqHi_lt : qHiI.2 < S / 2)
    (hu0 : 0 ≤ uInt) (hu_le : uInt ≤ piLo) (hu_even : uInt % 2 = 0) :
    ((2 - b) * isoscelesAreaFunction qHi (((uInt : ℝ) / (S : ℝ)) / 2) -
      isoscelesAreaFunction qLo ((uInt : ℝ) / (S : ℝ)) -
      (b / 2) * (2 * Real.pi - (uInt : ℝ) / (S : ℝ))) * (S : ℝ) ≤
      (evalObtuseHi qLoI qHiI bI uInt : ℝ) := by
  have hhalf_eq : ((uInt / 2 : ℤ) : ℝ) / (S : ℝ) = ((uInt : ℝ) / (S : ℝ)) / 2 := by
    have h2 : (uInt / 2) * 2 = uInt := by omega
    have h2R : ((uInt / 2 : ℤ) : ℝ) * 2 = (uInt : ℝ) := by exact_mod_cast h2
    have hS := S_pos_real
    field_simp [hS.ne']
    linarith
  have hhalf0 : 0 ≤ uInt / 2 := by omega
  have hhalf_le : uInt / 2 ≤ piLo := by omega
  have hf1 := memI_fqPtI hqHiI hqHi0 hqHi_lt hhalf0 hhalf_le
  rw [hhalf_eq] at hf1
  have hf2 := memI_fqPtI hqLoI hqLo0 hqLo_lt hu0 hu_le
  have h2b := memI_subI (by simpa using memI_const_int 2) hbI
  have hterm1 := memI_mulI h2b hf1
  have hpi_half : memI (piLo - uInt / 2, piHi - uInt / 2)
      (Real.pi - ((uInt : ℝ) / (S : ℝ)) / 2) := by
    have h := memI_subI memI_pi (memI_pt (uInt / 2))
    rw [hhalf_eq] at h
    exact h
  have hterm3 : memI (mulI bI (piLo - uInt / 2, piHi - uInt / 2))
      ((b / 2) * (2 * Real.pi - (uInt : ℝ) / (S : ℝ))) := by
    have h := memI_mulI hbI hpi_half
    convert h using 1
    ring
  have htot := memI_subI (memI_subI hterm1 hf2) hterm3
  exact htot.2

/-! ## Section 4: Sharp Lipschitz bounds -/

/-- For all `0 ≤ q < 1` and all `t : ℝ`,
`|2 q (cos t + q) / (1 + 2 q cos t + q^2)| ≤ 2 q / (1 - q)`. -/
lemma abs_deriv_isoscelesAreaFunction_le {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |2 * q * (Real.cos t + q) / (1 + 2 * q * Real.cos t + q ^ 2)| ≤ 2 * q / (1 - q) := by
  set c := Real.cos t
  have hc1 : -1 ≤ c := Real.neg_one_le_cos t
  have hc2 : c ≤ 1 := Real.cos_le_one t
  have hD : 0 < 1 + 2 * q * c + q ^ 2 := by nlinarith [sq_nonneg (1 - q)]
  have h1q : 0 < 1 - q := by linarith
  rw [abs_div, abs_of_pos hD, div_le_div_iff₀ hD h1q]
  have h_pos : (c + q) * (1 - q) ≤ 1 + 2 * q * c + q ^ 2 := by
    have hid : (1 + 2 * q * c + q ^ 2) - (c + q) * (1 - q) =
        (1 + c) * (q + q ^ 2) + (1 - c) * (1 - q) ^ 2 := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + c) (by nlinarith : 0 ≤ q + q ^ 2),
               mul_nonneg (by linarith : 0 ≤ 1 - c) (sq_nonneg (1 - q))]
  have h_neg : -(c + q) * (1 - q) ≤ 1 + 2 * q * c + q ^ 2 := by
    have hid : (1 + 2 * q * c + q ^ 2) + (c + q) * (1 - q) = (1 + q) * (1 + c) := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + q) (by linarith : 0 ≤ 1 + c)]
  have habs : |c + q| * (1 - q) ≤ 1 + 2 * q * c + q ^ 2 := by
    by_cases hcq : 0 ≤ c + q
    · rw [abs_of_nonneg hcq]; exact h_pos
    · rw [abs_of_neg (lt_of_not_ge hcq)]; linarith
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * q)]
  nlinarith

lemma hasDerivAt_isoscelesAreaFunction_nonneg {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasDerivAt (isoscelesAreaFunction q)
      (2 * q * (Real.cos t + q) / (1 + 2 * q * Real.cos t + q ^ 2)) t := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hfn : isoscelesAreaFunction 0 = fun _ => (0 : ℝ) := by
      funext u; unfold isoscelesAreaFunction; simp
    rw [hfn]
    simpa using hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_isoscelesAreaFunction hq_pos hq1

lemma lipHi_sound {qHiI bI : ℤ × ℤ} {qHi b : ℝ}
    (hqI : memI qHiI qHi) (hbI : memI bI b)
    (_hq0 : 0 ≤ qHiI.1) (hq_lt : qHiI.2 < S / 2) :
    (((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2) * (S : ℝ) ≤
      (lipHi qHiI bI : ℝ) := by
  have hS := S_pos_real
  have h2b : memI (divFloor (2 * S - bI.2) 2, divCeil (2 * S - bI.1) 2) ((2 - b) / 2) := by
    unfold memI
    constructor
    · have hf := divFloor_le_div (a := 2 * S - bI.2) (b := 2) (by decide)
      push_cast at hf; linarith [hbI.2]
    · have hc := div_le_divCeil (a := 2 * S - bI.1) (b := 2) (by decide)
      push_cast at hc; linarith [hbI.1]
  have hfac := memI_addI h2b (by simpa using memI_const_int 1)
  have h2q : memI (2 * qHiI.1, 2 * qHiI.2) (2 * qHi) := by
    unfold memI at hqI ⊢; push_cast; constructor <;> linarith
  have h1q : memI (subI (S, S) qHiI) (1 - qHi) :=
    memI_subI (by simpa using memI_const_int 1) hqI
  have h1q_pos : 0 < (subI (S, S) qHiI).1 := by
    unfold subI; dsimp only
    have hS2 : S / 2 < S := by decide
    omega
  have hdq := memI_divPosI h2q h1q h1q_pos
  have hprod := memI_mulI hfac hdq
  have habs_b : memI (0, divCeil (max (Int.natAbs bI.1 : ℤ) (Int.natAbs bI.2 : ℤ)) 2) (|b| / 2) := by
    unfold memI
    constructor
    · push_cast; positivity
    · have hc := div_le_divCeil (a := max (Int.natAbs bI.1 : ℤ) (Int.natAbs bI.2 : ℤ)) (b := 2) (by decide)
      push_cast at hc
      have h1 : |b| * (S : ℝ) ≤ max (|(bI.1 : ℝ)|) (|(bI.2 : ℝ)|) := by
        rw [← abs_of_pos hS, ← abs_mul, abs_le]
        constructor
        · have : -(bI.1 : ℝ) ≤ |(bI.1 : ℝ)| := neg_le_abs _
          linarith [hbI.1, le_max_left (|(bI.1 : ℝ)|) (|(bI.2 : ℝ)|)]
        · have : (bI.2 : ℝ) ≤ |(bI.2 : ℝ)| := le_abs_self _
          linarith [hbI.2, le_max_right (|(bI.1 : ℝ)|) (|(bI.2 : ℝ)|)]
      dsimp only
      simp only [Int.natCast_natAbs]
      linarith
  exact (memI_addI hprod habs_b).2

private lemma lipschitz_bound_of_deriv {f f' : ℝ → ℝ} {L : ℝ}
    (_hL : 0 ≤ L) (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ L)
    (x y : ℝ) : f x - f y ≤ L * |x - y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => hd t)
      have h1 : f y - f x = f' c * (y - x) := by
        rw [hc]; field_simp [sub_ne_zero.mpr hlt.ne']
      have h2 : |f x - f y| = |f' c| * |x - y| := by
        rw [show f x - f y = -(f y - f x) by ring, abs_neg, h1, abs_mul,
          show y - x = -(x - y) by ring, abs_neg]
      have h3 : f x - f y ≤ |f x - f y| := le_abs_self _
      nlinarith [hb c, abs_nonneg (x - y)]
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hgt
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => hd t)
      have h1 : f x - f y = f' c * (x - y) := by
        rw [hc]; field_simp [sub_ne_zero.mpr hgt.ne']
      have h2 : |f x - f y| = |f' c| * |x - y| := by
        rw [h1, abs_mul]
      have h3 : f x - f y ≤ |f x - f y| := le_abs_self _
      nlinarith [hb c, abs_nonneg (x - y)]

lemma envelopeG_lipschitz {q b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : b ≤ 2) (t m : ℝ) :
    envelopeG q b t - envelopeG q b m ≤
      (((2 - b) / 2 + 1) * (2 * q / (1 - q)) + |b| / 2) * |t - m| := by
  let L := ((2 - b) / 2 + 1) * (2 * q / (1 - q)) + |b| / 2
  have hL : 0 ≤ L := by
    have : 0 ≤ 2 * q / (1 - q) := div_nonneg (by linarith) (by linarith)
    have : 0 ≤ (2 - b) / 2 + 1 := by linarith
    positivity
  refine lipschitz_bound_of_deriv hL (f' := fun x =>
      (2 - b) * (2 * q * (Real.cos (Real.pi - x / 2) + q) /
        (1 + 2 * q * Real.cos (Real.pi - x / 2) + q ^ 2) * (-1 / 2)) +
      2 * q * (Real.cos x + q) / (1 + 2 * q * Real.cos x + q ^ 2) - b / 2) ?_ ?_ t m
  · intro x
    have harg : HasDerivAt (fun u : ℝ => Real.pi - u / 2) (-1 / 2) x := by
      have h := ((hasDerivAt_id x).div_const 2).const_sub Real.pi
      convert h using 1
      · funext u; rfl
      · ring
    have hd1 := ((hasDerivAt_isoscelesAreaFunction_nonneg hq0 hq1).comp x harg).const_mul (2 - b)
    have hd2 := hasDerivAt_isoscelesAreaFunction_nonneg (t := x) hq0 hq1
    have hd3 : HasDerivAt (fun u : ℝ => (b / 2) * u) (b / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (b / 2)
    exact (hd1.add hd2).sub hd3
  · intro x
    have h1 := abs_deriv_isoscelesAreaFunction_le (t := Real.pi - x / 2) hq0 hq1
    have h2 := abs_deriv_isoscelesAreaFunction_le (t := x) hq0 hq1
    have htri1 := abs_sub
      ((2 - b) * (2 * q * (Real.cos (Real.pi - x / 2) + q) /
        (1 + 2 * q * Real.cos (Real.pi - x / 2) + q ^ 2) * (-1 / 2)) +
        2 * q * (Real.cos x + q) / (1 + 2 * q * Real.cos x + q ^ 2)) (b / 2)
    have htri2 := abs_add_le
      ((2 - b) * (2 * q * (Real.cos (Real.pi - x / 2) + q) /
        (1 + 2 * q * Real.cos (Real.pi - x / 2) + q ^ 2) * (-1 / 2)))
      (2 * q * (Real.cos x + q) / (1 + 2 * q * Real.cos x + q ^ 2))
    have habs1 : |(2 - b) * (2 * q * (Real.cos (Real.pi - x / 2) + q) /
        (1 + 2 * q * Real.cos (Real.pi - x / 2) + q ^ 2) * (-1 / 2))| ≤
        ((2 - b) / 2) * (2 * q / (1 - q)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 - b)]
      have : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [this]
      nlinarith
    have habs3 : |b / 2| = |b| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [L]
    nlinarith

lemma obtuseH_lipschitz {qLo qHi b : ℝ}
    (hqLo0 : 0 ≤ qLo) (hqLoHi : qLo ≤ qHi) (hqHi1 : qHi < 1) (hb : b ≤ 2) (u m : ℝ) :
    ((2 - b) * isoscelesAreaFunction qHi (u / 2) - isoscelesAreaFunction qLo u -
      (b / 2) * (2 * Real.pi - u)) -
    ((2 - b) * isoscelesAreaFunction qHi (m / 2) - isoscelesAreaFunction qLo m -
      (b / 2) * (2 * Real.pi - m)) ≤
      (((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2) * |u - m| := by
  let L := ((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2
  have hqLo1 : qLo < 1 := lt_of_le_of_lt hqLoHi hqHi1
  have hqHi0 : 0 ≤ qHi := le_trans hqLo0 hqLoHi
  have hL : 0 ≤ L := by
    have : 0 ≤ 2 * qHi / (1 - qHi) := div_nonneg (by linarith) (by linarith)
    have : 0 ≤ (2 - b) / 2 + 1 := by linarith
    positivity
  have hmono_dq : 2 * qLo / (1 - qLo) ≤ 2 * qHi / (1 - qHi) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine lipschitz_bound_of_deriv hL
    (f := fun x => (2 - b) * isoscelesAreaFunction qHi (x / 2) - isoscelesAreaFunction qLo x -
      (b / 2) * (2 * Real.pi - x))
    (f' := fun x =>
      (2 - b) * (2 * qHi * (Real.cos (x / 2) + qHi) /
        (1 + 2 * qHi * Real.cos (x / 2) + qHi ^ 2) * (1 / 2)) -
      2 * qLo * (Real.cos x + qLo) / (1 + 2 * qLo * Real.cos x + qLo ^ 2) + b / 2) ?_ ?_ u m
  · intro x
    have harg : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have hd1 := ((hasDerivAt_isoscelesAreaFunction_nonneg hqHi0 hqHi1).comp x harg).const_mul (2 - b)
    have hd2 := hasDerivAt_isoscelesAreaFunction_nonneg (t := x) hqLo0 hqLo1
    have hd3 : HasDerivAt (fun v : ℝ => (b / 2) * (2 * Real.pi - v)) (-(b / 2)) x := by
      have h := ((hasDerivAt_id x).const_sub (2 * Real.pi)).const_mul (b / 2)
      convert h using 1
      · funext v; rfl
      · ring
    have hsub := (hd1.sub hd2).sub hd3
    convert hsub using 1
    · funext v; simp [Pi.sub_apply]
    · ring
  · intro x
    have h1 := abs_deriv_isoscelesAreaFunction_le (t := x / 2) hqHi0 hqHi1
    have h2 := abs_deriv_isoscelesAreaFunction_le (t := x) hqLo0 hqLo1
    have htri1 := abs_add_le
      ((2 - b) * (2 * qHi * (Real.cos (x / 2) + qHi) /
        (1 + 2 * qHi * Real.cos (x / 2) + qHi ^ 2) * (1 / 2)) -
        2 * qLo * (Real.cos x + qLo) / (1 + 2 * qLo * Real.cos x + qLo ^ 2)) (b / 2)
    have htri2 := abs_sub
      ((2 - b) * (2 * qHi * (Real.cos (x / 2) + qHi) /
        (1 + 2 * qHi * Real.cos (x / 2) + qHi ^ 2) * (1 / 2)))
      (2 * qLo * (Real.cos x + qLo) / (1 + 2 * qLo * Real.cos x + qLo ^ 2))
    have habs1 : |(2 - b) * (2 * qHi * (Real.cos (x / 2) + qHi) /
        (1 + 2 * qHi * Real.cos (x / 2) + qHi ^ 2) * (1 / 2))| ≤
        ((2 - b) / 2) * (2 * qHi / (1 - qHi)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 - b)]
      have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [this]
      nlinarith
    have habs3 : |b / 2| = |b| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [L]
    nlinarith

/-! ## Section 5: List-coverage induction and top-level soundness (`checkEnvelope_sound`) -/

private lemma midEven_props {lo hi : ℤ} (hlo0 : 0 ≤ lo) (hle : lo ≤ hi) :
    0 ≤ midEven lo hi ∧ midEven lo hi ≤ piLo ∧ midEven lo hi % 2 = 0 := by
  unfold midEven piLo
  dsimp only
  split_ifs with h
  · decide
  · refine ⟨by omega, by omega, by omega⟩

private lemma abs_sub_midEven_le {lo hi : ℤ} {t : ℝ}
    (ht1 : (lo : ℝ) ≤ t * (S : ℝ)) (ht2 : t * (S : ℝ) ≤ (hi : ℝ)) :
    |t - (midEven lo hi : ℝ) / (S : ℝ)| * (S : ℝ) ≤
      (max (Int.natAbs (midEven lo hi - lo) : ℤ) (Int.natAbs (hi - midEven lo hi) : ℤ) : ℝ) := by
  have hS := S_pos_real
  set m := midEven lo hi
  have heq : |t - (m : ℝ) / (S : ℝ)| * (S : ℝ) = |t * (S : ℝ) - (m : ℝ)| := by
    calc |t - (m : ℝ) / (S : ℝ)| * (S : ℝ)
        = |t - (m : ℝ) / (S : ℝ)| * |(S : ℝ)| := by rw [abs_of_pos hS]
      _ = |(t - (m : ℝ) / (S : ℝ)) * (S : ℝ)| := (abs_mul _ _).symm
      _ = |t * (S : ℝ) - (m : ℝ)| := by rw [sub_mul, div_mul_cancel₀ _ hS.ne']
  rw [heq, abs_le]
  push_cast
  constructor
  · have : (m : ℝ) - (lo : ℝ) ≤ |(m : ℝ) - (lo : ℝ)| := le_abs_self _
    linarith [le_max_left (|(m : ℝ) - (lo : ℝ)|) (|(hi : ℝ) - (m : ℝ)|)]
  · have : (hi : ℝ) - (m : ℝ) ≤ |(hi : ℝ) - (m : ℝ)| := le_abs_self _
    linarith [le_max_right (|(m : ℝ) - (lo : ℝ)|) (|(hi : ℝ) - (m : ℝ)|)]

/-- Coverage lemma: `checkPtsCover pts = true` implies every `x ∈ [0, piHi]`
lies in some consecutive pair `(lo, hi)` of `pts` with `0 ≤ lo < hi` and `p lo hi = true`. -/
private lemma checkPtsCover_exists_interval {p : ℤ → ℤ → Bool} {pts : List ℤ}
    (hcov : checkPtsCover pts = true) (hint : checkIntervals p pts = true)
    {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ (piHi : ℝ)) :
    ∃ lo hi : ℤ, 0 ≤ lo ∧ lo < hi ∧ (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) ∧ p lo hi = true := by
  cases pts with
  | nil => simp [checkPtsCover] at hcov
  | cons p0 rest =>
    simp only [checkPtsCover, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
    rcases hcov with ⟨rfl, htail⟩
    cases rest with
    | nil =>
      simp [checkPtsTail, piHi] at htail
    | cons p1 rest' =>
      have hgen : ∀ (a b : ℤ) (tl : List ℤ),
          0 ≤ a →
          checkPtsTail a (b :: tl) = true →
          checkIntervals p (a :: b :: tl) = true →
          ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ (piHi : ℝ) →
            ∃ lo hi : ℤ, 0 ≤ lo ∧ lo < hi ∧ (lo : ℝ) ≤ y ∧ y ≤ (hi : ℝ) ∧ p lo hi = true := by
        intro a b tl
        induction tl generalizing a b with
        | nil =>
          intro ha0 ht hi y hy1 hy2
          rw [checkPtsTail, checkPtsTail] at ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          rw [checkIntervals] at hi
          simp only [Bool.and_eq_true] at hi
          have hpi_le : (piHi : ℝ) ≤ (b : ℝ) := by exact_mod_cast ht.2
          exact ⟨a, b, ha0, ht.1, hy1, le_trans hy2 hpi_le, hi.1⟩
        | cons c tl' ih =>
          intro ha0 ht hi y hy1 hy2
          rw [checkPtsTail] at ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          rw [checkIntervals] at hi
          simp only [Bool.and_eq_true] at hi
          by_cases hyb : y ≤ (b : ℝ)
          · exact ⟨a, b, ha0, ht.1, hy1, hyb, hi.1⟩
          · push Not at hyb
            exact ih b c (by omega) ht.2 hi.2 y hyb.le hy2
      exact hgen 0 p1 rest' le_rfl htail hint x (by simpa using hx0) hxpi

private lemma checkObtuseSlices_exists_slice {qMaxHi : ℤ} {bI aI : ℤ × ℤ}
    {slices : List (ℤ × ℤ × List ℤ)}
    (hs : checkObtuseSlices qMaxHi bI aI slices = true)
    {qS : ℝ} (hq0 : 0 ≤ qS) (hq_le : qS ≤ (qMaxHi : ℝ)) :
    ∃ slice ∈ slices,
      (slice.1 : ℝ) ≤ qS ∧ qS ≤ (slice.2.1 : ℝ) ∧ checkObtuseSlice bI aI slice = true := by
  cases slices with
  | nil => simp [checkObtuseSlices] at hs
  | cons s0 rest =>
    rcases s0 with ⟨qLo0, qHi0, uPts0⟩
    simp only [checkObtuseSlices, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] at hs
    rcases hs with ⟨⟨⟨rfl, htail⟩, hs0⟩, hrest⟩
    by_cases hq_in0 : qS ≤ (qHi0 : ℝ)
    · exact ⟨(0, qHi0, uPts0), List.mem_cons_self .., by simpa using hq0, hq_in0, hs0⟩
    · push Not at hq_in0
      have hgen : ∀ (prevHi : ℤ) (tl : List (ℤ × ℤ × List ℤ)),
          checkObtuseSlicesTail qMaxHi prevHi tl = true →
          (∀ s ∈ tl, checkObtuseSlice bI aI s = true) →
          (prevHi : ℝ) < qS →
          ∃ slice ∈ tl, (slice.1 : ℝ) ≤ qS ∧ qS ≤ (slice.2.1 : ℝ) ∧
            checkObtuseSlice bI aI slice = true := by
        intro prevHi tl
        induction tl generalizing prevHi with
        | nil =>
          intro ht _ hprev
          simp only [checkObtuseSlicesTail, decide_eq_true_eq] at ht
          have h1 : (qMaxHi : ℝ) ≤ (prevHi : ℝ) := by exact_mod_cast ht
          linarith
        | cons s tl' ih =>
          rcases s with ⟨qLo, qHi, uPts⟩
          intro ht hall hprev
          rw [checkObtuseSlicesTail] at ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          have hs_ok := hall (qLo, qHi, uPts) (List.mem_cons_self ..)
          have hqLo_le : (qLo : ℝ) ≤ (prevHi : ℝ) := by exact_mod_cast ht.1
          by_cases hq_in : qS ≤ (qHi : ℝ)
          · exact ⟨(qLo, qHi, uPts), List.mem_cons_self .., le_trans hqLo_le hprev.le, hq_in, hs_ok⟩
          · push Not at hq_in
            obtain ⟨sl, hsl_mem, hsl1, hsl2, hsl_ok⟩ :=
              ih qHi ht.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hq_in
            exact ⟨sl, List.mem_cons_of_mem _ hsl_mem, hsl1, hsl2, hsl_ok⟩
      obtain ⟨sl, hsl_mem, hsl1, hsl2, hsl_ok⟩ := hgen qHi0 rest htail hrest hq_in0
      exact ⟨sl, List.mem_cons_of_mem _ hsl_mem, hsl1, hsl2, hsl_ok⟩

/-- Main Soundness Theorem (P1): If `checkEnvelope cert = true`, then
`envelopeG q b t ≤ a` for all `0 < q ≤ qMax` and `0 ≤ t ≤ 2π`. -/
theorem checkEnvelope_sound (cert : EnvelopeCertificate)
    (hcheck : checkEnvelope cert = true) :
    ∀ q t : ℝ, 0 < q → q ≤ (cert.qMaxNum : ℝ) / (cert.qMaxDen : ℝ) →
      0 ≤ t → t ≤ 2 * Real.pi →
      envelopeG q ((cert.bNum : ℝ) / (cert.bDen : ℝ)) t ≤
        (cert.aNum : ℝ) / (cert.aDen : ℝ) := by
  unfold checkEnvelope at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hden hparam hqI_ok
  push Not at hden hparam hqI_ok
  have hqDen_pos : 0 < cert.qMaxDen := by
    have : cert.qMaxDen ≠ 0 := by
      intro h; apply hden; simp [h]
    omega
  have haDen_pos : 0 < cert.aDen := by
    have : cert.aDen ≠ 0 := by
      intro h; apply hden; simp [h]
    omega
  have hbDen_pos : 0 < cert.bDen := by
    have : cert.bDen ≠ 0 := by
      intro h; apply hden; simp [h]
    omega
  simp only [ne_eq, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hparam hqI_ok
  simp only [Bool.and_eq_true] at hcheck
  rcases hparam with ⟨⟨hqNum_pos, hqNum_half⟩, hb_le2_Z⟩
  rcases hqI_ok with ⟨hqMaxI0, hqMaxI_lt⟩
  rcases hcheck with ⟨⟨hacute_cov, hacute_int⟩, hobtuse_ok⟩
  set qMax : ℝ := (cert.qMaxNum : ℝ) / (cert.qMaxDen : ℝ)
  set a : ℝ := (cert.aNum : ℝ) / (cert.aDen : ℝ)
  set b : ℝ := (cert.bNum : ℝ) / (cert.bDen : ℝ)
  set qMaxI := ofRatI cert.qMaxNum cert.qMaxDen
  set aI := ofRatI cert.aNum cert.aDen
  set bI := ofRatI cert.bNum cert.bDen
  have hqMaxI : memI qMaxI qMax := memI_ofRatI hqDen_pos
  have haI : memI aI a := memI_ofRatI haDen_pos
  have hbI : memI bI b := memI_ofRatI hbDen_pos
  have hqMax_pos : 0 < qMax :=
    div_pos (by exact_mod_cast hqNum_pos) (by exact_mod_cast hqDen_pos)
  have hqMax_lt1 : qMax < 1 := by
    rw [div_lt_one (by exact_mod_cast hqDen_pos)]
    have h1 : (2 : ℝ) * (cert.qMaxNum : ℝ) < (cert.qMaxDen : ℝ) := by exact_mod_cast hqNum_half
    have h2 : (0 : ℝ) < (cert.qMaxNum : ℝ) := by exact_mod_cast hqNum_pos
    linarith
  have hb_le2 : b ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hbDen_pos)]
    have : (cert.bNum : ℝ) ≤ 2 * (cert.bDen : ℝ) := by exact_mod_cast hb_le2_Z
    linarith
  have hS := S_pos_real
  intro q t hq0 hq_le ht0 ht_le
  have hq1 : q < 1 := lt_of_le_of_lt hq_le hqMax_lt1
  by_cases ht_pi : t ≤ Real.pi
  · -- Acute branch: t ∈ [0, π], reduce to q = qMax via monotonicity
    have hmono1 := isoscelesAreaFunction_mono_q hq0 hq_le hqMax_lt1
      (t := Real.pi - t / 2) ⟨by linarith, by linarith⟩
    have hmono2 := isoscelesAreaFunction_mono_q hq0 hq_le hqMax_lt1
      (t := t) ⟨ht0, ht_pi⟩
    have hG_qMax : envelopeG q b t ≤ envelopeG qMax b t := by
      unfold envelopeG
      nlinarith
    -- Find acute interval covering t * S ∈ [0, piHi]
    have htS_le : t * (S : ℝ) ≤ (piHi : ℝ) := le_trans (mul_le_mul_of_nonneg_right ht_pi hS.le) memI_pi.2
    obtain ⟨lo, hi, hlo0, hlt, htlo, hthi, hok⟩ :=
      checkPtsCover_exists_interval hacute_cov hacute_int (mul_nonneg ht0 hS.le) htS_le
    unfold checkAcuteInterval at hok
    simp only [decide_eq_true_eq] at hok
    set m := midEven lo hi
    set h := max (Int.natAbs (m - lo) : ℤ) (Int.natAbs (hi - m) : ℤ)
    obtain ⟨hm0, hm_le, hm_even⟩ := midEven_props hlo0 hlt.le
    have heval := evalAcuteHi_sound hqMaxI hbI hqMaxI0 hqMaxI_lt hm0 hm_le hm_even
    have hlip_val := lipHi_sound hqMaxI hbI hqMaxI0 hqMaxI_lt
    have hlip := envelopeG_lipschitz hqMax_pos.le hqMax_lt1 hb_le2 t ((m : ℝ) / (S : ℝ))
    have habs : |t - (m : ℝ) / (S : ℝ)| * (S : ℝ) ≤ (h : ℝ) := by
      simpa [h, m] using abs_sub_midEven_le htlo hthi
    have hceil := div_le_divCeil (a := lipHi qMaxI bI * h) (b := S) S_pos
    push_cast at hceil
    have hL_nn : 0 ≤ (((2 - b) / 2 + 1) * (2 * qMax / (1 - qMax)) + |b| / 2) := by
      have : 0 ≤ 2 * qMax / (1 - qMax) := div_nonneg (by linarith) (by linarith)
      have : 0 ≤ (2 - b) / 2 + 1 := by linarith
      positivity
    have hlip_scaled :
        ((((2 - b) / 2 + 1) * (2 * qMax / (1 - qMax)) + |b| / 2) * |t - (m : ℝ) / (S : ℝ)|) * (S : ℝ) ≤
          ((divCeil (lipHi qMaxI bI * h) S : ℤ) : ℝ) := by
      have h1 : ((((2 - b) / 2 + 1) * (2 * qMax / (1 - qMax)) + |b| / 2) * (S : ℝ)) *
          (|t - (m : ℝ) / (S : ℝ)| * (S : ℝ)) ≤
          (lipHi qMaxI bI : ℝ) * (h : ℝ) :=
        mul_le_mul hlip_val habs (mul_nonneg (abs_nonneg _) hS.le)
          (le_trans (mul_nonneg hL_nn hS.le) hlip_val)
      have h2 : ((((2 - b) / 2 + 1) * (2 * qMax / (1 - qMax)) + |b| / 2) * |t - (m : ℝ) / (S : ℝ)|) * (S : ℝ) =
          ((((2 - b) / 2 + 1) * (2 * qMax / (1 - qMax)) + |b| / 2) * (S : ℝ)) *
            (|t - (m : ℝ) / (S : ℝ)| * (S : ℝ)) / (S : ℝ) := by
        field_simp [hS.ne']
      rw [h2]
      exact le_trans (div_le_div_of_nonneg_right h1 hS.le) hceil
    have hokR : (evalAcuteHi qMaxI bI m : ℝ) + ((divCeil (lipHi qMaxI bI * h) S : ℤ) : ℝ) ≤
        (aI.1 : ℝ) := by exact_mod_cast hok
    have hG_S : envelopeG qMax b t * (S : ℝ) ≤ a * (S : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlip hS.le
      linarith [heval, hlip_scaled, hokR, haI.1]
    have hG_a : envelopeG qMax b t ≤ a := by nlinarith
    exact le_trans hG_qMax hG_a
  · -- Obtuse branch: t ∈ (π, 2π], set u = 2π - t ∈ [0, π]
    push Not at ht_pi
    set u := 2 * Real.pi - t
    have hu0 : 0 ≤ u := by linarith
    have hu_pi : u ≤ Real.pi := by linarith
    have hqS_le : q * (S : ℝ) ≤ (qMaxI.2 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hq_le hS.le) hqMaxI.2
    obtain ⟨⟨qLoZ, qHiZ, uPts⟩, _, hqLo_le, hq_le_qHi, hslice_ok⟩ :=
      checkObtuseSlices_exists_slice hobtuse_ok (mul_nonneg hq0.le hS.le) hqS_le
    unfold checkObtuseSlice at hslice_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hslice_ok
    rcases hslice_ok with ⟨⟨⟨⟨hqLoZ0, hqLoHiZ⟩, hqHiZ_lt⟩, hu_cov⟩, hu_int⟩
    set qLo : ℝ := (qLoZ : ℝ) / (S : ℝ)
    set qHi : ℝ := (qHiZ : ℝ) / (S : ℝ)
    have hqLo_nn : 0 ≤ qLo := div_nonneg (by exact_mod_cast hqLoZ0) hS.le
    have hqLo_le_q : qLo ≤ q := by rw [div_le_iff₀ hS]; exact hqLo_le
    have hq_le_qHi' : q ≤ qHi := by rw [le_div_iff₀ hS]; exact hq_le_qHi
    have hqLo_le_qHi : qLo ≤ qHi := le_trans hqLo_le_q hq_le_qHi'
    have hqHi_lt1 : qHi < 1 := by
      rw [div_lt_one hS]
      have h1 : (qHiZ : ℝ) < (S / 2 : ℤ) := by exact_mod_cast hqHiZ_lt
      have h2 : ((S / 2 : ℤ) : ℝ) < (S : ℝ) := by exact_mod_cast (by decide : S / 2 < S)
      linarith
    -- Rewrite envelopeG q b t in terms of u = 2π - t and bound by obtuse H(u)
    have hG_eq : envelopeG q b t =
        (2 - b) * isoscelesAreaFunction q (u / 2) - isoscelesAreaFunction q u -
          (b / 2) * (2 * Real.pi - u) := by
      unfold envelopeG
      have h1 : Real.pi - t / 2 = u / 2 := by dsimp [u]; ring
      have h2 : t = 2 * Real.pi - u := by dsimp [u]; ring
      rw [h1, h2, isoscelesAreaFunction_two_pi_sub]
      ring
    have hf1_le : isoscelesAreaFunction q (u / 2) ≤ isoscelesAreaFunction qHi (u / 2) :=
      isoscelesAreaFunction_mono_q hq0 hq_le_qHi' hqHi_lt1
        ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hf2_ge : isoscelesAreaFunction qLo u ≤ isoscelesAreaFunction q u := by
      rcases eq_or_lt_of_le hqLo_nn with hzero | hqLo_pos
      · rw [← hzero]
        have hf0 : isoscelesAreaFunction 0 u = 0 := by unfold isoscelesAreaFunction; simp
        rw [hf0]
        exact isoscelesAreaFunction_nonneg hq0 hq1 ⟨hu0, hu_pi⟩
      · exact isoscelesAreaFunction_mono_q hqLo_pos hqLo_le_q hq1 ⟨hu0, hu_pi⟩
    have hG_le_H : envelopeG q b t ≤
        (2 - b) * isoscelesAreaFunction qHi (u / 2) - isoscelesAreaFunction qLo u -
          (b / 2) * (2 * Real.pi - u) := by
      rw [hG_eq]; nlinarith
    -- Find u-interval covering u * S ∈ [0, piHi]
    have huS_le : u * (S : ℝ) ≤ (piHi : ℝ) := le_trans (mul_le_mul_of_nonneg_right hu_pi hS.le) memI_pi.2
    obtain ⟨lo, hi, hlo0, hlt, hulo, huhi, hok⟩ :=
      checkPtsCover_exists_interval hu_cov hu_int (mul_nonneg hu0 hS.le) huS_le
    simp only [decide_eq_true_eq] at hok
    set m := midEven lo hi
    set h := max (Int.natAbs (m - lo) : ℤ) (Int.natAbs (hi - m) : ℤ)
    obtain ⟨hm0, hm_le, hm_even⟩ := midEven_props hlo0 hlt.le
    have heval := evalObtuseHi_sound (memI_pt qLoZ) (memI_pt qHiZ) hbI
      hqLoZ0 (lt_of_le_of_lt hqLoHiZ hqHiZ_lt) (le_trans hqLoZ0 hqLoHiZ) hqHiZ_lt
      hm0 hm_le hm_even
    have hlip_val := lipHi_sound (memI_pt qHiZ) hbI (le_trans hqLoZ0 hqLoHiZ) hqHiZ_lt
    have hlip := obtuseH_lipschitz hqLo_nn hqLo_le_qHi hqHi_lt1 hb_le2 u ((m : ℝ) / (S : ℝ))
    have habs : |u - (m : ℝ) / (S : ℝ)| * (S : ℝ) ≤ (h : ℝ) := by
      simpa [h, m] using abs_sub_midEven_le hulo huhi
    have hceil := div_le_divCeil (a := lipHi (qHiZ, qHiZ) bI * h) (b := S) S_pos
    push_cast at hceil
    have hL_nn : 0 ≤ (((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2) := by
      have : 0 ≤ 2 * qHi / (1 - qHi) := div_nonneg (by linarith) (by linarith)
      have : 0 ≤ (2 - b) / 2 + 1 := by linarith
      positivity
    have hlip_scaled :
        ((((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2) * |u - (m : ℝ) / (S : ℝ)|) * (S : ℝ) ≤
          ((divCeil (lipHi (qHiZ, qHiZ) bI * h) S : ℤ) : ℝ) := by
      have h1 : ((((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2) * (S : ℝ)) *
          (|u - (m : ℝ) / (S : ℝ)| * (S : ℝ)) ≤
          (lipHi (qHiZ, qHiZ) bI : ℝ) * (h : ℝ) :=
        mul_le_mul hlip_val habs (mul_nonneg (abs_nonneg _) hS.le)
          (le_trans (mul_nonneg hL_nn hS.le) hlip_val)
      have h2 : ((((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2) * |u - (m : ℝ) / (S : ℝ)|) * (S : ℝ) =
          ((((2 - b) / 2 + 1) * (2 * qHi / (1 - qHi)) + |b| / 2) * (S : ℝ)) *
            (|u - (m : ℝ) / (S : ℝ)| * (S : ℝ)) / (S : ℝ) := by
        field_simp [hS.ne']
      rw [h2]
      exact le_trans (div_le_div_of_nonneg_right h1 hS.le) hceil
    have hokR : (evalObtuseHi (qLoZ, qLoZ) (qHiZ, qHiZ) bI m : ℝ) +
        ((divCeil (lipHi (qHiZ, qHiZ) bI * h) S : ℤ) : ℝ) ≤ (aI.1 : ℝ) := by
      exact_mod_cast hok
    have hH_S : ((2 - b) * isoscelesAreaFunction qHi (u / 2) - isoscelesAreaFunction qLo u -
        (b / 2) * (2 * Real.pi - u)) * (S : ℝ) ≤ a * (S : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlip hS.le
      linarith [heval, hlip_scaled, hokR, haI.1]
    have hH_a : (2 - b) * isoscelesAreaFunction qHi (u / 2) - isoscelesAreaFunction qLo u -
        (b / 2) * (2 * Real.pi - u) ≤ a := by nlinarith
    exact le_trans hG_le_H hH_a

/-- Transfer Theorem (P1.4): Any verified `EnvelopeCertificate` directly yields the
inscribed spherical triangle affine upper bound required by `IntegerDegreeGeneral`. -/
theorem inscribedTriangle_affine_bound_of_cert (cert : EnvelopeCertificate)
    (hcheck : checkEnvelope cert = true) :
    ∀ (q t₁ t₂ t₃ : ℝ), 0 < q → q ≤ (cert.qMaxNum : ℝ) / (cert.qMaxDen : ℝ) →
      0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ → t₁ + t₂ + t₃ = 2 * Real.pi →
      isoscelesAreaFunction q t₁ + isoscelesAreaFunction q t₂ + isoscelesAreaFunction q t₃ ≤
        (cert.aNum : ℝ) / (cert.aDen : ℝ) +
        ((cert.bNum : ℝ) / (cert.bDen : ℝ)) * (signedBaseAngle q t₁ + signedBaseAngle q t₃) := by
  have hcheck' := hcheck
  unfold checkEnvelope at hcheck'
  dsimp only at hcheck'
  split_ifs at hcheck' with hden hparam hqI_ok
  push Not at hden hparam hqI_ok
  have hqDen_pos : 0 < cert.qMaxDen := by
    have : cert.qMaxDen ≠ 0 := by intro h; apply hden; simp [h]
    omega
  have hbDen_pos : 0 < cert.bDen := by
    have : cert.bDen ≠ 0 := by intro h; apply hden; simp [h]
    omega
  simp only [ne_eq, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hparam
  rcases hparam with ⟨⟨hqNum_pos, hqNum_half⟩, hb_le2_Z⟩
  have hqMax_lt1 : (cert.qMaxNum : ℝ) / (cert.qMaxDen : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hqDen_pos)]
    have h1 : (2 : ℝ) * (cert.qMaxNum : ℝ) < (cert.qMaxDen : ℝ) := by exact_mod_cast hqNum_half
    have h2 : (0 : ℝ) < (cert.qMaxNum : ℝ) := by exact_mod_cast hqNum_pos
    linarith
  have hb_le2 : (cert.bNum : ℝ) / (cert.bDen : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hbDen_pos)]
    have : (cert.bNum : ℝ) ≤ 2 * (cert.bDen : ℝ) := by exact_mod_cast hb_le2_Z
    linarith
  intro q t₁ t₂ t₃ hq0 hq_le ht₁ ht₂ ht₃ hsum
  have hq1 : q < 1 := lt_of_le_of_lt hq_le hqMax_lt1
  have hid := inscribedTriangle_area_sub_angle q ((cert.bNum : ℝ) / (cert.bDen : ℝ)) t₁ t₂ t₃ hsum
  have hj := isoscelesAreaFunction_pair_jensen hq0 hq1 ht₁ ht₃ (by linarith)
  have hmid : (t₁ + t₃) / 2 = Real.pi - t₂ / 2 := by linarith
  rw [hmid] at hj
  have hG := checkEnvelope_sound cert hcheck q t₂ hq0 hq_le ht₂ (by linarith)
  unfold envelopeG at hG
  have h2b : 0 ≤ 2 - (cert.bNum : ℝ) / (cert.bDen : ℝ) := by linarith
  nlinarith

end Geodesy.Spherical.EnvelopeCert

