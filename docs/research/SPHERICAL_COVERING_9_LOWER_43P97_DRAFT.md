# Draft Certificate Package: Improved Unconditional Lower Bound $r(9) \ge 43.97^\circ$ for `spherical-covering-9`

**Status**: Complete unconditional Lean 4 proof in `LeanGeodesy` (`LeanGeodesy/Spherical/CoveringCert9Sharp.lean`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). Improves upon our clean-room verified `43.909°` proof (`SPHERICAL_COVERING_9_LOWER_43P909_DRAFT.md`) by `+0.061°` (`+0.354°` above L. Fejes Tóth 1943's `43.6164°`). Pending clean-room commit pin and third-party attestation prior to any external PR to `daniel-munro/leaps-in-bounds`.

## 1. Audited Theorems & Exact External Types

1. **`Geodesy.Spherical.covering_nine_lower_arccos_837_1163`** (`CoveringCert9Sharp.lean`):
   ```lean
   ∀ {p : Fin 9 → UnitSphere} {r : ℝ}, IsCovering p r → Real.arccos (837 / 1163) ≤ r
   ```
   (Exact threshold: $\arccos(837/1163) \approx 43.9711^\circ$.)
2. **`Geodesy.Spherical.arccos_837_div_1163_gt_43_97_deg`**:
   ```lean
   (4397 / 100 : ℝ) < (180 / Real.pi) * Real.arccos (837 / 1163)
   ```
3. **`Geodesy.Spherical.leaps_sphericalCovering_lower_nine_43_97`**: matches `LowerBound 9 (4397 / 100)` by `Iff.rfl`.
4. **`Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_97`**: matches `RadicalLowerBound 9 [(4397, 1)] 100` by `Iff.rfl`.

All four theorems depend **only** on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).

## 2. Draft Certificate YAML (Hold for Human Review & Third-Party Attestation)

Target filename: `certificates/spherical-covering/spherical-covering-9-lower-43p97.yml`

```yaml
constant: spherical-covering-9
bound: lower
value: '43.97'
kind: lean
lean:
  url: https://github.com/yuiseki/LeanGeodesy/blob/<PINNED_COMMIT_SHA>/LeanGeodesy/Spherical/CoveringCert9Sharp.lean
  theorem: Geodesy.Spherical.leaps_sphericalCovering_radicalLower_nine_43_97
attestation:
  by: PENDING_THIRD_PARTY_ATTESTATION
  checker: PENDING_CHECKER_URL_AT_FULL_COMMIT_SHA
  command: PENDING_VERIFIER_COMMAND
  notes: >-
    Obtain Palomar registration or an independent Comparator audit before submission.
submitted_by: yuiseki
date: 2026-12-02
notes: >-
  Proved in Lean 4 (v4.35.0 / Mathlib v4.35.0) by an AI agent (Antigravity) directed by
  yuiseki. Uses LeanGeodesy's generic EnvelopeCertificate checker (`by decide`, zero
  `native_decide`) at `qMax = 163/1000` (`cos R0 = 837/1163`, `R0 ≈ 43.9711°`),
  general-position convex-hull Delaunay triangulation, and integer-degree secant
  contradiction at `k = 4` (`F = 14`, `sum d(v) = 42`), improving upon L. Fejes Tóth
  (1943) (`≈ 43.6164°`) by `+0.354°`. Uses only `[propext, Classical.choice, Quot.sound]`.
```
