# Generic Envelope Certificate Checker & Systematic Spherical Covering Lower Bounds

This document describes the generic computable envelope certificate checker implemented in `LeanGeodesy` (P1–P6) and summarizes all unconditionally proved spherical covering bounds derived from it.

## 1. Architecture (`EnvelopeCertificate.lean` & `EnvelopeCertificateSound.lean`)

To prove an unconditional lower bound $r(N) \ge \arccos((1 - q_{\max}) / (1 + q_{\max}))$ via the generic integer-degree secant contradiction (`covering_lower_arccos_of_two_affine_bounds`), it suffices to certify two 1D envelope inequalities:
$$\forall q \in (0, q_{\max}], \; \forall t \in [0, 2\pi], \quad G_{q, b}(t) := (2 - b) f_q(\pi - t/2) + f_q(t) - \frac{b}{2} t \le a.$$

### Key Design Choices
1. **Exact fixed-point `Int` interval arithmetic (`S = 10^9`)**:
   - Every real $x$ is enclosed by `(lo, hi) : ℤ × ℤ` meaning $\text{lo} \le x \cdot S \le \text{hi}$, using exact floor/ceiling integer division (`divFloor`, `divCeil`) with **zero `ℚ` GCD overhead**.
   - Reduces cleanly inside the Lean 4 kernel via `by decide` (**zero `native_decide`**, **zero `sorry`**, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only).
2. **Range-reduced alternating Taylor evaluators**:
   - `sin` (degree 11 lower / degree 9 upper) and `cos` (degree 10 lower / degree 12 upper) range-reduced to $[0, \pi/2]$ via `Real.pi_gt_d20` / `Real.pi_lt_d20`.
   - `arctan` on $[0, \infty)$ using `poly7_le_arctan` at the lower endpoint and `arctan_le_poly9` at the upper endpoint (exploiting monotonicity of `arctan`).
   - On the acute branch $t \in [0, \pi]$, $\sin(\pi - t/2) = \sin(t/2)$ and $\cos(\pi - t/2) = -\cos(t/2)$ avoid $\pi$-subtraction completely.
3. **Uniform `q`-handling for all $b \le 2$ and $0 < q_{\max} < 1/2$**:
   - **Acute branch ($t \in [0, \pi]$)**: Both $f_q(\pi - t/2)$ and $f_q(t)$ are non-decreasing in $q$, so $G_{q,b}(t) \le G_{q_{\max}, b}(t)$ (1D subdivision in $t$).
   - **Obtuse branch ($t = 2\pi - u \in [\pi, 2\pi]$)**: On each $q$-slice $[q_{\text{lo}}, q_{\text{hi}}]$, $G_{q,b}(2\pi - u) \le (2 - b) f_{q_{\text{hi}}}(u/2) - f_{q_{\text{lo}}}(u) - (b/2)(2\pi - u)$ (2D `(qLo, qHi, uPts)` slices; works for positive, zero, and negative $b$ alike).
4. **Sharp global Lipschitz bound**:
   - $|f'_q(t)| = |2q(\cos t + q) / (1 + 2q\cos t + q^2)| \le 2q / (1 - q)$ for all $0 \le q < 1$ and all $t \in \mathbb{R}$, yielding $L_t = ((2 - b)/2 + 1)\cdot 2q_{\text{hi}}/(1 - q_{\text{hi}}) + |b|/2$.

### Generator Script
- Untrusted Python generator: [`scripts/research/gen_envelope_cert.py`](../../scripts/research/gen_envelope_cert.py).
- Soundness is proved entirely in Lean (`checkEnvelope_sound`, `inscribedTriangle_affine_bound_of_cert`); the generator is never trusted.

---

## 2. Certified Results Summary

All theorems below are proved unconditionally in Lean 4 with `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `native_decide`).

| $N$ | Fejes Tóth (1943) | Certified Lower Bound | Exact `arccos` Threshold | Module | Leaps in Bounds Theorem |
|---:|---:|---:|---|---|---|
| **6** | $54.7356^\circ$ | **Exact optimal** | $\arccos(1/\sqrt{3})$ | `FejesTothBound.lean` | `covering_6_optimal` |
| **9** | $43.6164^\circ$ | **$43.909^\circ$** (P0/P2) | $\arccos(67/93) \approx 43.9100^\circ$ | `LeapsInBounds.lean` / `CoveringCert9Repro.lean` | `leaps_sphericalCovering_radicalLower_nine_43_909` |
| **9** | $43.6164^\circ$ | **$43.97^\circ$** (P3) | $\arccos(837/1163) \approx 43.9711^\circ$ | `CoveringCert9Sharp.lean` | `leaps_sphericalCovering_radicalLower_nine_43_97` |
| **11** | $39.1482^\circ$ | **$39.25^\circ$** (P4) | $\arccos(17457/22543) \approx 39.2505^\circ$ | `CoveringCert11.lean` | `leaps_sphericalCovering_radicalLower_eleven_39_25` |
| **12** | $37.3774^\circ$ | **Exact optimal** (P6) | $\arccos(\sqrt{(5+2\sqrt{5})/15})$ | `FejesTothBound.lean` | `covering_12_optimal` |
| **13** | $35.8283^\circ$ | **$35.86^\circ$** (P5) | $\arccos(8953/11047) \approx 35.8604^\circ$ | `CoveringCertBatch13to18.lean` | `leaps_sphericalCovering_radicalLower_thirteen_35_86` |
| **15** | $33.2343^\circ$ | **$33.31^\circ$** (P5) | $\arccos(1821/2179) \approx 33.3107^\circ$ | `CoveringCertBatch13to18.lean` | `leaps_sphericalCovering_radicalLower_fifteen_33_31` |
| **16** | $32.1328^\circ$ | **$32.23^\circ$** (P5) | $\arccos(1833/2167) \approx 32.2347^\circ$ | `CoveringCertBatch13to18.lean` | `leaps_sphericalCovering_radicalLower_sixteen_32_23` |
| **17** | $31.1344^\circ$ | **$31.24^\circ$** (P5) | $\arccos(4609/5391) \approx 31.2465^\circ$ | `CoveringCertBatch13to18.lean` | `leaps_sphericalCovering_radicalLower_seventeen_31_24` |
| **18** | $30.2238^\circ$ | **$30.33^\circ$** (P5) | $\arccos(1853/2147) \approx 30.3375^\circ$ | `CoveringCertBatch13to18.lean` | `leaps_sphericalCovering_radicalLower_eighteen_30_33` |

## 3. Negative Tests (`CoveringCert9Repro.lean`)

`CoveringCert9Repro.lean` includes 7 kernel-decided negative tests confirming `checkEnvelope` rejects:
- zero denominators (`neg_zero_den`),
- $q_{\max} \ge 1/2$ (`neg_qmax_too_large`),
- $b > 2$ (`neg_slope_gt_two`),
- incomplete $[0, \pi]$ coverage (`neg_incomplete_acute_cover`),
- non-increasing breakpoints (`neg_nonincreasing_acute_pts`),
- gaps in obtuse $q$-slices (`neg_obtuse_q_gap`),
- underestimated intercepts (`neg_underestimated_intercept`).
