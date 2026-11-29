import LeanGeodesy.LocalFrame

/-!
# Local frames: inverse, NED, and changes of frame

Continuation of `LocalFrame.lean`.

* **ENU → ECEF**: `ofEnu φ λ l = l₀ east + l₁ north + l₂ up` is the inverse of
  `enu` on both sides (`ofEnu_enu`, `enu_ofEnu`), so a point given in local
  coordinates at the origin `p₀` has the ECEF position `p₀ + ofEnu l`
  (`enu_localToECEF`). Both directions preserve length.
* **NED** coordinates are `(north, east, −up)` inner products (`ned`); they are
  ENU coordinates with the first two swapped and the third negated
  (`ned_eq_enu`), preserve length (`norm_ned`), and the NED basis is right
  handed (`north × east = −up`, `north_cross_east` of `LocalFrame.lean`).
  The coordinate map ENU → NED (swap, then negate) has determinant `+1`
  (`swapNeg_det`): a proper rotation, consistent with both frames being right
  handed; a swap alone would reverse orientation.
* **Change of origin** (same `φ, λ`): coordinates at `p₁` are those at `p₀`
  minus those of `p₁` (`enu_change_origin`): a translation, exact, not an
  approximation.
* **Change of frame** (different `φ, λ`): `enu φ₂ λ₂ ∘ ofEnu φ₁ λ₁` preserves
  length (`norm_enu_ofEnu`): frames at two points differ by a rotation of
  coordinates, again exactly.

None of these say that the local horizontal plane approximates the Earth's
surface; that is the separate, approximate statement of
`LocalApproximation.lean`.
-/

namespace Geodesy

open Real

/-- The ECEF displacement with ENU coordinates `l`. -/
noncomputable def ofEnu (φ lam : ℝ) (l : E3) : E3 :=
  l 0 • east lam + l 1 • north φ lam + l 2 • up φ lam

theorem ofEnu_enu (φ lam : ℝ) (d : E3) : ofEnu φ lam (enu φ lam d) = d := by
  simpa [ofEnu, enu] using enu_reconstruct φ lam d

theorem enu_ofEnu (φ lam : ℝ) (l : E3) : enu φ lam (ofEnu φ lam l) = l := by
  have ee : inner ℝ (east lam) (east lam) = 1 := by rw [real_inner_self_eq_norm_sq, norm_east]; norm_num
  have nn : inner ℝ (north φ lam) (north φ lam) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_north]; norm_num
  have uu : inner ℝ (up φ lam) (up φ lam) = 1 := by rw [real_inner_self_eq_norm_sq, norm_up]; norm_num
  have en := inner_east_north φ lam
  have eu := inner_east_up φ lam
  have nu := inner_north_up φ lam
  have ne : inner ℝ (north φ lam) (east lam) = 0 := by rw [real_inner_comm]; exact en
  have ue : inner ℝ (up φ lam) (east lam) = 0 := by rw [real_inner_comm]; exact eu
  have un : inner ℝ (up φ lam) (north φ lam) = 0 := by rw [real_inner_comm]; exact nu
  rw [← vec3_eta l]
  simp only [enu, ofEnu, vec3_0, inner_add_left, inner_smul_left, ee, nn, uu, en, eu, nu, ne, ue, un]
  apply vec3_congr <;> simp

/-- **Local coordinates at `p₀` of the point `p₀ + ofEnu l` are `l`.** -/
theorem enu_localToECEF (φ lam : ℝ) (p₀ l : E3) : enu φ lam ((p₀ + ofEnu φ lam l) - p₀) = l := by
  rw [add_sub_cancel_left, enu_ofEnu]

theorem norm_ofEnu (φ lam : ℝ) (l : E3) : ‖ofEnu φ lam l‖ = ‖l‖ := by
  conv_rhs => rw [← enu_ofEnu φ lam l]
  rw [norm_enu]

/-! ## NED -/

/-- NED coordinates of a displacement. -/
noncomputable def ned (φ lam : ℝ) (d : E3) : E3 :=
  vec3 (inner ℝ d (north φ lam)) (inner ℝ d (east lam)) (-inner ℝ d (up φ lam))

/-- **NED is ENU with the horizontal axes swapped and the vertical negated.** -/
theorem ned_eq_enu (φ lam : ℝ) (d : E3) :
    ned φ lam d = vec3 (enu φ lam d 1) (enu φ lam d 0) (-enu φ lam d 2) := by
  simp [ned, enu]

theorem norm_ned (φ lam : ℝ) (d : E3) : ‖ned φ lam d‖ = ‖d‖ := by
  have h : ‖ned φ lam d‖ ^ 2 = ‖enu φ lam d‖ ^ 2 := by
    rw [ned_eq_enu, norm_vec3_sq, ← vec3_eta (enu φ lam d), norm_vec3_sq]
    simp only [vec3_0]
    simp [vec3]; ring
  rw [← norm_enu φ lam d]
  nlinarith [norm_nonneg (ned φ lam d), norm_nonneg (enu φ lam d),
    sq_nonneg (‖ned φ lam d‖ - ‖enu φ lam d‖), sq_nonneg (‖ned φ lam d‖ + ‖enu φ lam d‖)]

/-- The coordinate map ENU → NED as a matrix has determinant `+1`. -/
theorem swapNeg_det : (!![0, 1, 0; 1, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
  simp [Matrix.det_fin_three]

/-! ## Changes of origin and of frame -/

/-- **Change of origin** in a common frame is a translation. -/
theorem enu_change_origin (φ lam : ℝ) (p₀ p₁ p : E3) :
    enu φ lam (p - p₁) = enu φ lam (p - p₀) - enu φ lam (p₁ - p₀) := by
  rw [← enu_sub, sub_sub_sub_cancel_right]

/-- **Change of frame** preserves lengths of coordinate vectors. -/
theorem norm_enu_ofEnu (φ₁ lam₁ φ₂ lam₂ : ℝ) (l : E3) :
    ‖enu φ₂ lam₂ (ofEnu φ₁ lam₁ l)‖ = ‖l‖ := by
  rw [norm_enu, norm_ofEnu]

end Geodesy
