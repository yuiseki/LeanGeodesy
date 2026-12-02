# Draft Certificate Package: Unconditional Lower Bound $r(11) \ge 39.25^\circ$ for `spherical-covering-11`

**Status**: Complete unconditional Lean 4 proof in `LeanGeodesy` (`LeanGeodesy/Spherical/CoveringCert11.lean`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). Pending clean-room commit pin and third-party attestation (Palomar / Comparator) prior to any external PR to `daniel-munro/leaps-in-bounds`.

## 1. Audited Theorems & Exact External Types

1. **`Geodesy.Spherical.covering_eleven_lower_arccos_17457_22543`** (`CoveringCert11.lean`):
   ```lean
   ∀ {p : Fin 11 → UnitSphere} {r : ℝ}, IsCovering p r → Real.arccos (17457 / 22543) ≤ r
   ```
   (Exact threshold: $\arccos(17457/22543) \approx 39.2505^\circ$, beating L. Fejes Tóth (1943) $\approx 39.1482^\circ$ by $> 0.102^\circ$.)
2. **`Geodesy.Spherical.arccos_17457_div_22543_gt_39_25_deg`**:
   ```lean
   (3925 / 100 : ℝ) < (180 / Real.pi) * Real.arccos (17457 / 22543)
   ```
3. **`Geodesy.Spherical.leaps_sphericalCovering_lower_eleven_39_25`**: matches `LowerBound 11 (3925 / 100)` by `Iff.rfl`.
4. **`Geodesy.Spherical.leaps_sphericalCovering_radicalLower_eleven_39_25`**: matches `RadicalLowerBound 11 [(3925, 1)] 100` by `Iff.rfl`.

All four theorems depend **only** on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).

## 2. Draft Certificate YAML (Hold for Human Review & Third-Party Attestation)

Target filename: `certificates/spherical-covering/spherical-covering-11-lower-39p25.yml`

```yaml
constant: spherical-covering-11
bound: lower
value: '39.25'
kind: lean
lean:
  url: https://github.com/yuiseki/LeanGeodesy/blob/<PINNED_COMMIT_SHA>/LeanGeodesy/Spherical/CoveringCert11.lean
  theorem: Geodesy.Spherical.leaps_sphericalCovering_radicalLower_eleven_39_25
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
  `native_decide`) at `qMax = 2543/20000` (`cos R0 = 17457/22543`, `R0 ≈ 39.2505°`),
  general-position convex-hull Delaunay triangulation, and integer-degree secant
  contradiction at `k = 4` (`F = 18`, `sum d(v) = 54`), beating L. Fejes Tóth (1943)
  (`≈ 39.1482°`) by more than `0.10°`. Uses only `[propext, Classical.choice, Quot.sound]`.
```
