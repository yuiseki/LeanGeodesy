import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# S2: the cube projection and the quadratic `(u, v) → (s, t)` transform

The S2 geometry library (Google) projects the sphere from its centre onto the
six faces of the cube `[-1, 1]³`, then reparametrizes each face so that cells
have more even areas, then cuts each face into a `2^k × 2^k` grid ordered by a
Hilbert curve (`S2.CellId`).

* `axis`, `face`: the face of a point is its largest absolute coordinate
  (ties to the later axis, as in `S2::GetFace`), plus 3 if that coordinate is
  negative. `toUV f p` and `fromUV f u v` are S2's `ValidFaceXYZtoUV` and
  `FaceUVtoXYZ`.
* `fromUV_toUV`: the face point `fromUV (face p) (toUV (face p) p)` is the
  point `p / |p_axis|`, on the ray from the centre through `p`: the
  projection is central (gnomonic). `abs_toUV_le`: its `u` and `v` lie in
  `[-1, 1]`.
* `toUV_fromUV`: on the open faces `|u|, |v| < 1` the projection is inverted
  exactly, so the six open faces are disjoint and each is hit once.
* `eq_of_toUV_eq`: two points of the unit sphere with the same face and the
  same `(u, v)` are equal.
* `uvToST`, `stToUV`: S2's quadratic transform `s = √(1 + 3u)/2` (`u ≥ 0`),
  `s = 1 - √(1 - 3u)/2` (`u < 0`), and its inverse. They are mutually inverse
  on all of `ℝ` (`stToUV_uvToST`, `uvToST_stToUV`), strictly increasing
  (`stToUV_strictMono`, `uvToST_strictMono`), and carry `[-1, 1]` onto
  `[0, 1]` (`uvToST_mem_Icc`).
* `ijOfST k s`: the column of `s` in the `2^k` grid, clamped at `s = 1`; it is
  below `2^k` and halving it gives the column one level up
  (`ijOfST_succ_div_two`).
-/

namespace Geodesy.S2

open Real

noncomputable section

/-- Points of space. -/
abbrev R3 := Fin 3 → ℝ

/-! ### Faces -/

/-- The axis of the largest absolute coordinate, ties to the later axis. -/
def axis (p : R3) : Fin 3 :=
  if |p 1| < |p 0| then (if |p 2| < |p 0| then 0 else 2) else (if |p 2| < |p 1| then 1 else 2)

/-- The face: `0, 1, 2` for `+x, +y, +z` and `3, 4, 5` for `-x, -y, -z`. -/
def face (p : R3) : ℕ := (axis p : ℕ) + if p (axis p) < 0 then 3 else 0

/-- S2's `ValidFaceXYZtoUV`. -/
def toUV (f : ℕ) (p : R3) : ℝ × ℝ :=
  match f with
  | 0 => (p 1 / p 0, p 2 / p 0)
  | 1 => (-p 0 / p 1, p 2 / p 1)
  | 2 => (-p 0 / p 2, -p 1 / p 2)
  | 3 => (p 2 / p 0, p 1 / p 0)
  | 4 => (p 2 / p 1, -p 0 / p 1)
  | _ => (-p 1 / p 2, -p 0 / p 2)

/-- S2's `FaceUVtoXYZ`: the point `(u, v)` of face `f` of the cube. -/
def fromUV (f : ℕ) (u v : ℝ) : R3 :=
  match f with
  | 0 => ![1, u, v]
  | 1 => ![-u, 1, v]
  | 2 => ![-u, -v, 1]
  | 3 => ![-1, -v, -u]
  | 4 => ![v, -1, -u]
  | _ => ![v, u, -1]

theorem axis_spec (p : R3) :
    (axis p = 0 ∧ |p 1| ≤ |p 0| ∧ |p 2| ≤ |p 0|) ∨ (axis p = 1 ∧ |p 0| ≤ |p 1| ∧ |p 2| ≤ |p 1|) ∨
      (axis p = 2 ∧ |p 0| ≤ |p 2| ∧ |p 1| ≤ |p 2|) := by
  unfold axis
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, h1.le, h2.le⟩
  · exact Or.inr (Or.inr ⟨rfl, not_lt.1 h2, le_trans h1.le (not_lt.1 h2)⟩)
  · exact Or.inr (Or.inl ⟨rfl, not_lt.1 h1, h3.le⟩)
  · exact Or.inr (Or.inr ⟨rfl, le_trans (not_lt.1 h1) (not_lt.1 h3), not_lt.1 h3⟩)

theorem axis_eq_zero {p : R3} (h1 : |p 1| < |p 0|) (h2 : |p 2| < |p 0|) : axis p = 0 := by
  simp [axis, h1, h2]

theorem axis_eq_one {p : R3} (h0 : |p 0| ≤ |p 1|) (h2 : |p 2| < |p 1|) : axis p = 1 := by
  simp [axis, not_lt.2 h0, h2]

theorem axis_eq_two {p : R3} (h0 : |p 0| ≤ |p 2|) (h1 : |p 1| ≤ |p 2|) : axis p = 2 := by
  unfold axis
  split_ifs with a b c
  · exact absurd b (not_lt.2 h0)
  · rfl
  · exact absurd c (not_lt.2 h1)
  · rfl

/-- The largest coordinate of a nonzero point is nonzero. -/
theorem coord_axis_ne_zero {p : R3} (hp : p ≠ 0) : p (axis p) ≠ 0 := by
  intro h0
  apply hp
  have hz : ∀ i, |p i| ≤ |p (axis p)| := by
    intro i
    rcases axis_spec p with ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ <;> rw [ha] <;>
      fin_cases i <;> simp_all
  funext i
  have := hz i
  rw [h0, abs_zero] at this
  exact abs_nonpos_iff.1 this

theorem face_lt (p : R3) : face p < 6 := by
  have := (axis p).isLt
  unfold face
  split_ifs <;> omega

/-! ### The central projection -/

/-- **The S2 projection is central**: the face point of `p` is `p / |p_axis|`. -/
theorem fromUV_toUV {p : R3} (hp : p ≠ 0) :
    fromUV (face p) (toUV (face p) p).1 (toUV (face p) p).2 = (|p (axis p)|)⁻¹ • p := by
  have hc := coord_axis_ne_zero hp
  rcases axis_spec p with ⟨ha, -, -⟩ | ⟨ha, -, -⟩ | ⟨ha, -, -⟩ <;> rw [ha] at hc <;>
    rcases lt_or_gt_of_ne hc with hs | hs
  · have hf : face p = 3 := by simp [face, ha, hs]
    rw [hf, ha, abs_of_neg hs]
    funext i; fin_cases i <;> simp [fromUV, toUV] <;> field_simp
  · have hf : face p = 0 := by simp [face, ha, not_lt.2 hs.le]
    rw [hf, ha, abs_of_pos hs]
    funext i; fin_cases i <;> simp [fromUV, toUV] <;> field_simp
  · have hf : face p = 4 := by simp [face, ha, hs]
    rw [hf, ha, abs_of_neg hs]
    funext i; fin_cases i <;> simp [fromUV, toUV] <;> field_simp
  · have hf : face p = 1 := by simp [face, ha, not_lt.2 hs.le]
    rw [hf, ha, abs_of_pos hs]
    funext i; fin_cases i <;> simp [fromUV, toUV] <;> field_simp
  · have hf : face p = 5 := by simp [face, ha, hs]
    rw [hf, ha, abs_of_neg hs]
    funext i; fin_cases i <;> simp [fromUV, toUV] <;> field_simp
  · have hf : face p = 2 := by simp [face, ha, not_lt.2 hs.le]
    rw [hf, ha, abs_of_pos hs]
    funext i; fin_cases i <;> simp [fromUV, toUV] <;> field_simp

theorem abs_div_le_one {a b : ℝ} (h : |a| ≤ |b|) : |a / b| ≤ 1 := by
  rw [abs_div]
  rcases eq_or_ne b 0 with hb | hb
  · simp [hb]
  · exact (div_le_one (abs_pos.2 hb)).2 h

theorem abs_neg_div_le_one {a b : ℝ} (h : |a| ≤ |b|) : |-a / b| ≤ 1 := by
  rw [neg_div, abs_neg]; exact abs_div_le_one h

/-- **`u` and `v` lie in `[-1, 1]`.** -/
theorem abs_toUV_le (p : R3) :
    |(toUV (face p) p).1| ≤ 1 ∧ |(toUV (face p) p).2| ≤ 1 := by
  rcases axis_spec p with ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ <;>
    by_cases hs : p (axis p) < 0 <;> rw [ha] at hs
  · have hf : face p = 3 := by simp [face, ha, hs]
    rw [hf]; exact ⟨abs_div_le_one h2, abs_div_le_one h1⟩
  · have hf : face p = 0 := by simp [face, ha, hs]
    rw [hf]; exact ⟨abs_div_le_one h1, abs_div_le_one h2⟩
  · have hf : face p = 4 := by simp [face, ha, hs]
    rw [hf]; exact ⟨abs_div_le_one h2, abs_neg_div_le_one h1⟩
  · have hf : face p = 1 := by simp [face, ha, hs]
    rw [hf]; exact ⟨abs_neg_div_le_one h1, abs_div_le_one h2⟩
  · have hf : face p = 5 := by simp [face, ha, hs]
    rw [hf]
    exact ⟨abs_neg_div_le_one h2,
      abs_neg_div_le_one h1⟩
  · have hf : face p = 2 := by simp [face, ha, hs]
    rw [hf]
    exact ⟨abs_neg_div_le_one h1,
      abs_neg_div_le_one h2⟩

/-- **On the open faces the projection is inverted exactly.** -/
theorem toUV_fromUV {f : ℕ} (hf : f < 6) {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    face (fromUV f u v) = f ∧ toUV f (fromUV f u v) = (u, v) := by
  interval_cases f
  · have ha : axis (fromUV 0 u v) = 0 := axis_eq_zero (by simpa [fromUV] using hu)
      (by simpa [fromUV] using hv)
    refine ⟨by rw [face, ha]; simp [fromUV], by simp [toUV, fromUV]⟩
  · have ha : axis (fromUV 1 u v) = 1 := axis_eq_one (by simpa [fromUV] using hu.le)
      (by simpa [fromUV] using hv)
    refine ⟨by rw [face, ha]; simp [fromUV], by simp [toUV, fromUV]⟩
  · have ha : axis (fromUV 2 u v) = 2 := axis_eq_two (by simpa [fromUV] using hu.le)
      (by simpa [fromUV] using hv.le)
    refine ⟨by rw [face, ha]; simp [fromUV], by simp [toUV, fromUV]⟩
  · have ha : axis (fromUV 3 u v) = 0 := axis_eq_zero (by simpa [fromUV] using hv)
      (by simpa [fromUV] using hu)
    refine ⟨by rw [face, ha]; simp [fromUV], by simp [toUV, fromUV]⟩
  · have ha : axis (fromUV 4 u v) = 1 := axis_eq_one (by simpa [fromUV] using hv.le)
      (by simpa [fromUV] using hu)
    refine ⟨by rw [face, ha]; simp [fromUV], by simp [toUV, fromUV]⟩
  · have ha : axis (fromUV 5 u v) = 2 := axis_eq_two (by simpa [fromUV] using hv.le)
      (by simpa [fromUV] using hu.le)
    refine ⟨by rw [face, ha]; simp [fromUV], by simp [toUV, fromUV]⟩

/-- Points of the unit sphere. -/
def OnSphere (p : R3) : Prop := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1

/-- **Two points of the unit sphere with the same face and `(u, v)` are equal.** -/
theorem eq_of_toUV_eq {p q : R3} (hp : OnSphere p) (hq : OnSphere q) (hf : face p = face q)
    (huv : toUV (face p) p = toUV (face q) q) : p = q := by
  have hp0 : p ≠ 0 := by intro h; simp [OnSphere, h] at hp
  have hq0 : q ≠ 0 := by intro h; simp [OnSphere, h] at hq
  have e1 := fromUV_toUV hp0
  have e2 := fromUV_toUV hq0
  rw [← huv, ← hf] at e2
  rw [e1] at e2
  set c := |p (axis p)|
  set d := |q (axis q)|
  have hc : 0 < c := abs_pos.2 (coord_axis_ne_zero hp0)
  have hd : 0 < d := abs_pos.2 (coord_axis_ne_zero hq0)
  -- `q = (d / c) • p`
  have hqp : q = (d / c) • p := by
    funext i
    have := congrFun e2 i
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp at this ⊢
    linarith
  have hk : d / c = 1 := by
    have hs : (d / c) ^ 2 = 1 := by
      have := hq
      simp only [OnSphere, hqp, Pi.smul_apply, smul_eq_mul] at this
      have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := hp
      nlinarith
    have hpos : 0 < d / c := div_pos hd hc
    nlinarith
  rw [hqp, hk, one_smul]

/-! ### The quadratic transform -/

/-- S2's `UVtoST` (quadratic projection). -/
def uvToST (u : ℝ) : ℝ := if 0 ≤ u then √(1 + 3 * u) / 2 else 1 - √(1 - 3 * u) / 2

/-- S2's `STtoUV`. -/
def stToUV (s : ℝ) : ℝ := if 1 / 2 ≤ s then (4 * s ^ 2 - 1) / 3 else (1 - 4 * (1 - s) ^ 2) / 3

theorem stToUV_uvToST (u : ℝ) : stToUV (uvToST u) = u := by
  unfold uvToST
  split_ifs with hu
  · have h1 : 1 ≤ √(1 + 3 * u) := by rw [one_le_sqrt]; linarith
    rw [stToUV, ite_eq_left (by linarith), div_pow, sq_sqrt (by linarith)]
    ring
  · have h1 : 1 < √(1 - 3 * u) := by rw [lt_sqrt zero_le_one]; linarith
    rw [stToUV, ite_eq_right (by linarith), show 1 - (1 - √(1 - 3 * u) / 2) = √(1 - 3 * u) / 2 by ring,
      div_pow, sq_sqrt (by linarith)]
    ring

theorem uvToST_stToUV (s : ℝ) : uvToST (stToUV s) = s := by
  unfold stToUV
  split_ifs with hs
  · have hu : 0 ≤ (4 * s ^ 2 - 1) / 3 := by nlinarith
    rw [uvToST, ite_eq_left hu, show 1 + 3 * ((4 * s ^ 2 - 1) / 3) = (2 * s) ^ 2 by ring,
      sqrt_sq (by linarith)]
    ring
  · have hu : ¬ 0 ≤ (1 - 4 * (1 - s) ^ 2) / 3 := by
      rw [not_le]; nlinarith
    rw [uvToST, ite_eq_right hu, show 1 - 3 * ((1 - 4 * (1 - s) ^ 2) / 3) = (2 * (1 - s)) ^ 2 by ring,
      sqrt_sq (by linarith)]
    ring

theorem stToUV_strictMono : StrictMono stToUV := by
  intro s t hst
  unfold stToUV
  split_ifs with h1 h2 h2
  · nlinarith
  · exact absurd (le_trans h1 hst.le) h2
  · nlinarith
  · nlinarith

theorem uvToST_strictMono : StrictMono uvToST := by
  intro u v huv
  by_contra h
  rw [not_lt] at h
  have := stToUV_strictMono.monotone h
  rw [stToUV_uvToST, stToUV_uvToST] at this
  linarith

theorem uvToST_neg_one : uvToST (-1) = 0 := by
  rw [uvToST, ite_eq_right (by norm_num), show (1 : ℝ) - 3 * -1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

theorem uvToST_one : uvToST 1 = 1 := by
  rw [uvToST, ite_eq_left (by norm_num), show (1 : ℝ) + 3 * 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

/-- **The quadratic transform carries `[-1, 1]` onto `[0, 1]`.** -/
theorem uvToST_mem_Icc {u : ℝ} (hu : |u| ≤ 1) : 0 ≤ uvToST u ∧ uvToST u ≤ 1 := by
  rw [abs_le] at hu
  constructor
  · rw [← uvToST_neg_one]; exact uvToST_strictMono.monotone hu.1
  · rw [← uvToST_one]; exact uvToST_strictMono.monotone hu.2

/-! ### Grid columns -/

/-- The column of `s` in the `2^k` grid of a face, clamped so that `s = 1`
falls in the last column. -/
def ijOfST (k : ℕ) (s : ℝ) : ℕ := min ⌊(2 : ℝ) ^ k * s⌋₊ (2 ^ k - 1)

theorem ijOfST_lt (k : ℕ) (s : ℝ) : ijOfST k s < 2 ^ k := by
  have : 0 < 2 ^ k := pow_pos (by norm_num) k
  unfold ijOfST
  omega

/-- **Halving the column gives the column one level up.** -/
theorem ijOfST_succ_div_two (k : ℕ) {s : ℝ} (h1 : s ≤ 1) :
    ijOfST (k + 1) s / 2 = ijOfST k s := by
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hfl : ⌊(2 : ℝ) ^ (k + 1) * s⌋₊ / 2 = ⌊(2 : ℝ) ^ k * s⌋₊ := by
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    ring
  have hb : ⌊(2 : ℝ) ^ k * s⌋₊ ≤ 2 ^ k := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith
  have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  unfold ijOfST
  rw [hP]
  generalize ⌊(2 : ℝ) ^ (k + 1) * s⌋₊ = A at hfl ⊢
  generalize ⌊(2 : ℝ) ^ k * s⌋₊ = B at hfl hb ⊢
  generalize 2 ^ k = M at hp hb ⊢
  omega

end

end Geodesy.S2
