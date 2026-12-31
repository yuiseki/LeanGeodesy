import LeanGeodesy.Elevation.Residual

/-!
# Elevations in three bytes

Terrarium stores `(h + 32768) · 256` and Mapbox Terrain-RGB `(h + 10000) · 10`, both rounded to a
whole number below `2²⁴` and split into three bytes.

* `joinBytes_splitBytes`: no whole number is lost by the split.
* `abs_sub_terrarium_le`: Terrarium is off by at most `1/512` m.
* `abs_sub_mapbox_le`: Terrain-RGB is off by at most `1/20` m.

Both need the height to be in the range of the format; heights outside are cut to it.
-/

namespace Geodesy.Elevation

/-- Red, green and blue of a whole number. -/
def splitBytes (v : ℕ) : ℕ × ℕ × ℕ := (v / 65536 % 256, v / 256 % 256, v % 256)

/-- The whole number of three bytes. -/
def joinBytes (c : ℕ × ℕ × ℕ) : ℕ := c.1 * 65536 + c.2.1 * 256 + c.2.2

theorem joinBytes_splitBytes {v : ℕ} (h : v < 2 ^ 24) : joinBytes (splitBytes v) = v := by
  unfold joinBytes splitBytes
  dsimp only
  omega

theorem splitBytes_joinBytes {c : ℕ × ℕ × ℕ} (h1 : c.1 < 256) (h2 : c.2.1 < 256)
    (h3 : c.2.2 < 256) : splitBytes (joinBytes c) = c := by
  obtain ⟨r, g, b⟩ := c
  dsimp only at h1 h2 h3
  simp only [joinBytes, splitBytes, Prod.mk.injEq]
  omega

/-- The number stored for the height `h` with the offset `o` and `k` steps a metre. -/
noncomputable def stored (o k h : ℝ) : ℕ := (roundUp ((h + o) * k)).toNat

/-- The height read back. -/
noncomputable def heightOf (o k : ℝ) (c : ℕ × ℕ × ℕ) : ℝ := joinBytes c / k - o

/-- **Half a step at most is lost** where the number fits. -/
theorem abs_sub_heightOf_le {o k h : ℝ} (hk : 0 < k) (h0 : 0 ≤ h + o)
    (h1 : (h + o) * k ≤ 2 ^ 24 - 1) :
    |h - heightOf o k (splitBytes (stored o k h))| ≤ 1 / (2 * k) := by
  have hx : 0 ≤ (h + o) * k := mul_nonneg h0 hk.le
  have hr : 0 ≤ roundUp ((h + o) * k) := Int.floor_nonneg.2 (by linarith)
  have hc : ((stored o k h : ℕ) : ℝ) = roundUp ((h + o) * k) := by
    rw [stored]
    exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hr)
  have hlt : stored o k h < 2 ^ 24 := by
    have : roundUp ((h + o) * k) < 2 ^ 24 := by
      rw [roundUp, Int.floor_lt]
      push_cast
      linarith
    rw [stored]
    omega
  have hb := abs_sub_roundUp_le ((h + o) * k)
  rw [heightOf, joinBytes_splitBytes hlt, hc,
    show h - ((roundUp ((h + o) * k) : ℝ) / k - o) = ((h + o) * k - roundUp ((h + o) * k)) / k by
      field_simp; ring, abs_div, abs_of_pos hk, div_le_div_iff₀ hk (by positivity)]
  nlinarith

/-- **Terrarium**: from `-32768` m to `32768 - 1/256` m, within `1/512` m. -/
theorem abs_sub_terrarium_le {h : ℝ} (h0 : -32768 ≤ h) (h1 : h ≤ 32768 - 1 / 256) :
    |h - heightOf 32768 256 (splitBytes (stored 32768 256 h))| ≤ 1 / 512 := by
  have := abs_sub_heightOf_le (o := 32768) (k := 256) (h := h) (by norm_num) (by linarith)
    (by norm_num; linarith)
  norm_num at this ⊢
  exact this

/-- The formula of the format: `256 R + G + B / 256 - 32768`. -/
theorem heightOf_terrarium (r g b : ℕ) :
    heightOf 32768 256 (r, g, b) = 256 * r + g + b / 256 - 32768 := by
  simp only [heightOf, joinBytes]
  push_cast
  ring

/-- **Mapbox Terrain-RGB**: from `-10000` m to `1667721.5` m, within 5 cm. -/
theorem abs_sub_mapbox_le {h : ℝ} (h0 : -10000 ≤ h) (h1 : h ≤ 1667721.5) :
    |h - heightOf 10000 10 (splitBytes (stored 10000 10 h))| ≤ 1 / 20 := by
  have := abs_sub_heightOf_le (o := 10000) (k := 10) (h := h) (by norm_num) (by linarith)
    (by norm_num at h1 ⊢; linarith)
  norm_num at this ⊢
  exact this

end Geodesy.Elevation
