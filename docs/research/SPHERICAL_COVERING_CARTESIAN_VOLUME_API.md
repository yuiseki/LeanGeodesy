# Cartesian volume and horizontal-section API notes

This note records the Mathlib route used by
`LeanGeodesy/Spherical/CartesianVolume.lean` (Lean `v4.35.0`, the repository's
locked Mathlib revision). It is based on compiled declarations, not guessed API
names.

## Coordinate split

The implementation uses `E3` and `E2` as Euclidean `WithLp 2` spaces over
`Fin 3 → ℝ` and `Fin 2 → ℝ`. It factors the coordinate map through
`Fin 3 → ℝ`, extracts coordinate `2` using
`MeasurableEquiv.piFinSuccAbove`, applies `MeasurableEquiv.prodComm`, and
converts the remaining two coordinates back to `E2` with
`MeasurableEquiv.toLp`.

Verified declarations:

- `PiLp.homeomorph`: `PiLp p β ≃ₜ (Π i, β i)`; used with its symmetry for the
  finite-coordinate split's continuity and inverse continuity.
- `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`: the
  Euclidean-space to finite-Pi measure conversion.
- `MeasureTheory.volume_preserving_piFinSuccAbove`: the coordinate
  extraction preserves the finite-Pi volume.
- `Measure.measurePreserving_swap`: the product factor swap preserves volume.
- `PiLp.volume_preserving_toLp (Fin 2)`: conversion of the planar finite-Pi
  volume to Euclidean volume.
- `MeasurePreserving.prod` and `MeasurePreserving.comp`: assemble the complete
  map `E3 → E2 × ℝ`.

The resulting `measurePreserving_splitE3` targets
`(volume : Measure E2).prod (volume : Measure ℝ)`. The independently proved
identity `splitE3_norm_sq` confirms that the squared norm decomposes as planar
squared norm plus height squared. No claim is made that `E2 × ℝ` with its
default product norm is isometric to `E3`.

## Product measure and horizontal sections

For a measurable `S : Set (E2 × ℝ)`, `Measure.prod_apply_symm` expresses
`(volume.prod volume) S` as the ENNReal integral over `z : ℝ` of
`volume {w : E2 | (w, z) ∈ S}`. Applying this to `S = splitE3 '' K` and
rewriting the sections through `splitE3.symm` yields
`volume_eq_lintegral_horizontalSection` for every measurable `K : Set E3`.

The section measurability proof is the preimage of `K` under the continuous
slice map `w ↦ splitE3.symm (w, z)`. The product-section theorem supplies the
integral formula, so no separate real-valued Fubini conversion or finiteness
assumption is needed.

## Regression checks

- `unitCoordinateCubeE3` is the image of `[0,1]^3` under `WithLp.toLp 2`;
  `volume_unitCoordinateCubeE3` proves its volume is exactly `1` using
  `PiLp.volume_preserving_toLp`, `volume_pi_pi`, and `Real.volume_Icc`.
- `horizontalSection_unitBall_eq` proves that the section of the open unit
  ball at height `z` is `{w | ‖w‖ ^ 2 < 1 - z ^ 2}` using
  `splitE3_norm_sq`.

The unit-ball integral, disk-area evaluation, and spherical-cap-specific
section formula remain later steps; this API note does not claim those results.


## Acute cap horizontal-section calculation (A8–A12)

`LeanGeodesy/Spherical/CapArea.lean` reuses the split above. The north-pole
radial cone at threshold `k` (`0 < k < 1`) has exact sections: empty for
`z ≤ 0` or `1 ≤ z`; the closed disk with squared radius
`((1-k^2)/k^2) z^2` for `0 < z < k`; and the open disk with squared radius
`1-z^2` for `k ≤ z < 1`. The switch is intentionally open at the second
branch because the ambient unit ball constraint is strict.

For `E2 = EuclideanSpace ℝ (Fin 2)`, Mathlib's
`EuclideanSpace.volume_ball_fin_two` gives the ball volume as
`ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi`; the same formula applies to
`closedBall`. Rewriting with `ENNReal.ofReal_mul` and `ENNReal.ofReal_pow`
produces `ENNReal.ofReal (π * R^2)`. The `Ioc` indicator integrals are then
evaluated using `integral_pow` and interval-integral linearity. Their exact sum
is `ENNReal.ofReal ((2π/3) * (1-k))`. Multiplying by three via
`surfaceAreaMeasure_apply_eq_three_mul_volume` proves the acute cap formula.
