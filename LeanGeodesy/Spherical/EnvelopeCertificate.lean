import Mathlib.Data.Int.Basic

/-!
# Generic Envelope Certificate Checker (Computable Core)

This module defines the computable fixed-point (`S = 10^9`) integer-interval
certificate checker `checkEnvelope : EnvelopeCertificate → Bool` for proving
global 1D envelope upper bounds of the form

  `∀ q t, 0 < q → q ≤ qMax → 0 ≤ t → t ≤ 2π → envelopeG q b t ≤ a`

for arbitrary rational parameters `(qMax, a, b)` with `0 < qMax < 1/2` and `b ≤ 2`.

All arithmetic uses exact `Int` floor/ceiling division (`divFloor`, `divCeil`)
with scale `S = 10^9` (zero `ℚ` GCD overhead), so `checkEnvelope cert = true`
reduces cleanly via pure Lean kernel `decide` (no `native_decide`).

Soundness (`checkEnvelope_sound`) and transfer to inscribed spherical triangles
are proved in `LeanGeodesy.Spherical.EnvelopeCertificateSound`.
-/

namespace Geodesy.Spherical.EnvelopeCert

/-- Fixed-point scale `S = 10^9`. An integer pair `(lo, hi)` represents
reals `x` satisfying `lo ≤ x * S ≤ hi`. -/
def S : ℤ := 1000000000

/-- Rigorous lower bound on `π * S` (from `Real.pi_gt_d20`). -/
def piLo : ℤ := 3141592653

/-- Rigorous upper bound on `π * S` (from `Real.pi_lt_d20`). -/
def piHi : ℤ := 3141592654

/-- Threshold `⌈(π / 2) * S⌉` for range-reducing `sin` / `cos` to `[0, π/2]`. -/
def piHalfHi : ℤ := 1570796327

/-- Exact floor division `⌊a / b⌋` for `b > 0` (Lean's `Int.ediv`). -/
def divFloor (a b : ℤ) : ℤ := a / b

/-- Exact ceiling division `⌈a / b⌉` for `b > 0`. -/
def divCeil (a b : ℤ) : ℤ := -((-a) / b)

/-- Enclosure of a rational `p / q` (for `q > 0`) scaled by `S`. -/
def ofRatI (p : ℤ) (q : ℕ) : ℤ × ℤ :=
  (divFloor (p * S) (q : ℤ), divCeil (p * S) (q : ℤ))

/-- Interval addition. -/
def addI (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)

/-- Interval subtraction. -/
def subI (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.2, x.2 - y.1)

/-- Interval negation. -/
def negI (x : ℤ × ℤ) : ℤ × ℤ := (-x.2, -x.1)

/-- Interval multiplication scaled by `1 / S`. -/
def mulI (x y : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := x.1 * y.1
  let p2 := x.1 * y.2
  let p3 := x.2 * y.1
  let p4 := x.2 * y.2
  (divFloor (min (min p1 p2) (min p3 p4)) S,
   divCeil (max (max p1 p2) (max p3 p4)) S)

/-- Interval division `x / y` scaled by `S`, valid whenever `0 < y.1 ≤ y.2`. -/
def divPosI (x y : ℤ × ℤ) : ℤ × ℤ :=
  let nLo := x.1 * S
  let nHi := x.2 * S
  (min (divFloor nLo y.1) (divFloor nLo y.2),
   max (divCeil nHi y.1) (divCeil nHi y.2))

/-- Alternating Taylor enclosure of `sin x` for `0 ≤ x ≤ π` (tight on `[0, π/2]`). -/
def sinSmallI (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2l := divFloor (x.1 * x.1) S
  let x2u := divCeil (x.2 * x.2) S
  let x3l := divFloor (x2l * x.1) S
  let x3u := divCeil (x2u * x.2) S
  let x5l := divFloor (x3l * x2l) S
  let x5u := divCeil (x3u * x2u) S
  let x7l := divFloor (x5l * x2l) S
  let x7u := divCeil (x5u * x2u) S
  let x9l := divFloor (x7l * x2l) S
  let x9u := divCeil (x7u * x2u) S
  let x11u := divCeil (x9u * x2u) S
  let lo := x.1 - divCeil x3u 6 + divFloor x5l 120 - divCeil x7u 5040 +
    divFloor x9l 362880 - divCeil x11u 39916800
  let hi := x.2 - divFloor x3l 6 + divCeil x5u 120 - divFloor x7l 5040 +
    divCeil x9u 362880
  (max 0 lo, min S hi)

/-- Alternating Taylor enclosure of `cos x` for `0 ≤ x` (tight on `[0, π/2]`). -/
def cosSmallI (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2l := divFloor (x.1 * x.1) S
  let x2u := divCeil (x.2 * x.2) S
  let x4l := divFloor (x2l * x2l) S
  let x4u := divCeil (x2u * x2u) S
  let x6l := divFloor (x4l * x2l) S
  let x6u := divCeil (x4u * x2u) S
  let x8l := divFloor (x6l * x2l) S
  let x8u := divCeil (x6u * x2u) S
  let x10l := divFloor (x8l * x2l) S
  let x10u := divCeil (x8u * x2u) S
  let x12u := divCeil (x10u * x2u) S
  let lo := S - divCeil x2u 2 + divFloor x4l 24 - divCeil x6u 720 +
    divFloor x8l 40320 - divCeil x10u 3628800
  let hi := S - divFloor x2l 2 + divCeil x4u 24 - divFloor x6l 720 +
    divCeil x8u 40320 - divFloor x10l 3628800 + divCeil x12u 479001600
  (max (-S) lo, min S hi)

/-- Rigorous `(sin, cos)` enclosure at the point `t = tInt / S` for `0 ≤ tInt ≤ piLo`. -/
def sinCosPt (tInt : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if tInt ≤ piHalfHi then
    (sinSmallI (tInt, tInt), cosSmallI (tInt, tInt))
  else
    let r := (piLo - tInt, piHi - tInt)
    (sinSmallI r, negI (cosSmallI r))

/-- Rigorous enclosure of `arctan y` for `0 ≤ y.1 ≤ y.2` using `poly7` at `y.1`
and `poly9` at `y.2`. -/
def arctanNonnegI (y : ℤ × ℤ) : ℤ × ℤ :=
  let yl := y.1
  let yl2l := divFloor (yl * yl) S
  let yl2u := divCeil (yl * yl) S
  let yl3u := divCeil (yl2u * yl) S
  let yl5l := divFloor (divFloor (yl2l * yl2l) S * yl) S
  let yl7u := divCeil (divCeil (yl2u * yl2u) S * yl3u) S
  let lo := yl - divCeil yl3u 3 + divFloor yl5l 5 - divCeil yl7u 7
  let yh := y.2
  let yh2l := divFloor (yh * yh) S
  let yh2u := divCeil (yh * yh) S
  let yh3l := divFloor (yh2l * yh) S
  let yh5u := divCeil (divCeil (yh2u * yh2u) S * yh) S
  let yh7l := divFloor (divFloor (yh2l * yh2l) S * yh3l) S
  let yh9u := divCeil (divCeil (yh5u * yh2u) S * yh2u) S
  let hi := yh - divFloor yh3l 3 + divCeil yh5u 5 - divFloor yh7l 7 + divCeil yh9u 9
  (max 0 lo, hi)

/-- Rigorous enclosure of `f_q(t) = 2 * arctan (q * sin t / (1 + q * cos t))`
at `t = tInt / S` (`0 ≤ tInt ≤ piLo`) for `q ∈ qI` (`0 ≤ qI.1 ≤ qI.2 < S / 2`). -/
def fqPtI (qI : ℤ × ℤ) (tInt : ℤ) : ℤ × ℤ :=
  if qI.2 ≤ 0 then
    (0, 0)
  else
    let (sI, cI) := sinCosPt tInt
    let num0 := mulI qI sI
    let num := (max 0 num0.1, max 0 num0.2)
    let den := addI (S, S) (mulI qI cI)
    let y0 := divPosI num den
    let y := (max 0 y0.1, max 0 y0.2)
    let aI := arctanNonnegI y
    (2 * aI.1, 2 * aI.2)

/-- Rigorous upper bound on `envelopeG qMax b (tInt / S)` for even `tInt ∈ [0, piLo]`.
Uses `sin (π - t/2) = sin (t/2)` and `cos (π - t/2) = -cos (t/2)`. -/
def evalAcuteHi (qMaxI bI : ℤ × ℤ) (tInt : ℤ) : ℤ :=
  let half := tInt / 2
  let (sH, cH) := sinCosPt half
  let num10 := mulI qMaxI sH
  let num1 := (max 0 num10.1, max 0 num10.2)
  let den1 := subI (S, S) (mulI qMaxI cH)
  let y10 := divPosI num1 den1
  let y1 := (max 0 y10.1, max 0 y10.2)
  let a1 := arctanNonnegI y1
  let f1 := (2 * a1.1, 2 * a1.2)
  let f2 := fqPtI qMaxI tInt
  let twoMinusB := subI (2 * S, 2 * S) bI
  let term1 := mulI twoMinusB f1
  let bHalfT := mulI bI (half, half)
  (subI (addI term1 f2) bHalfT).2

/-- Rigorous upper bound on `(2 - b) f_{qHi}(u/2) - f_{qLo}(u) - b * (π - u/2)`
at `u = uInt / S` for even `uInt ∈ [0, piLo]`. -/
def evalObtuseHi (qLoI qHiI bI : ℤ × ℤ) (uInt : ℤ) : ℤ :=
  let half := uInt / 2
  let f1 := fqPtI qHiI half
  let f2 := fqPtI qLoI uInt
  let twoMinusB := subI (2 * S, 2 * S) bI
  let term1 := mulI twoMinusB f1
  let piMinusHalf := (piLo - half, piHi - half)
  let term3 := mulI bI piMinusHalf
  (subI (subI term1 f2) term3).2

/-- Rigorous upper bound on the Lipschitz constant
`L_t = ((2 - b) / 2 + 1) * (2 qHi / (1 - qHi)) + |b| / 2`. -/
def lipHi (qHiI bI : ℤ × ℤ) : ℤ :=
  let twoMinusBHalf := (divFloor (2 * S - bI.2) 2, divCeil (2 * S - bI.1) 2)
  let factor := addI twoMinusBHalf (S, S)
  let dq := divPosI (2 * qHiI.1, 2 * qHiI.2) (subI (S, S) qHiI)
  let absB : ℤ := max (Int.natAbs bI.1 : ℤ) (Int.natAbs bI.2 : ℤ)
  let absBHalf := divCeil absB 2
  (addI (mulI factor dq) (0, absBHalf)).2

/-- Choose an even midpoint in `[0, piLo - 1]` for `[lo, hi]`. -/
def midEven (lo hi : ℤ) : ℤ :=
  let m0 := ((lo + hi) / 2) / 2 * 2
  if m0 > piLo - 1 then piLo - 1 else m0

/-- Check that a list of breakpoints is strictly increasing and ends at `≥ piHi`. -/
def checkPtsTail : ℤ → List ℤ → Bool
  | prev, [] => prev ≥ piHi
  | prev, next :: rest => decide (prev < next) && checkPtsTail next rest

/-- Check that `pts` covers `[0, piHi]` with strictly increasing breakpoints starting at `0`. -/
def checkPtsCover : List ℤ → Bool
  | [] => false
  | p0 :: rest => decide (p0 == 0) && checkPtsTail p0 rest

/-- Check all consecutive intervals of `pts` using a per-interval predicate `p`. -/
def checkIntervals (p : ℤ → ℤ → Bool) : List ℤ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => p x y && checkIntervals p (y :: rest)

/-- Check one acute interval `[lo, hi]` at fixed `q = qMax`. -/
def checkAcuteInterval (qMaxI bI aI : ℤ × ℤ) (L : ℤ) (lo hi : ℤ) : Bool :=
  let m := midEven lo hi
  let h := max (Int.natAbs (m - lo) : ℤ) (Int.natAbs (hi - m) : ℤ)
  decide (evalAcuteHi qMaxI bI m + divCeil (L * h) S ≤ aI.1)

/-- Check one obtuse `q`-slice `(qLo, qHi, uPts)`. -/
def checkObtuseSlice (bI aI : ℤ × ℤ) (slice : ℤ × ℤ × List ℤ) : Bool :=
  let (qLo, qHi, uPts) := slice
  let qLoI := (qLo, qLo)
  let qHiI := (qHi, qHi)
  let L := lipHi qHiI bI
  decide (0 ≤ qLo) && decide (qLo ≤ qHi) && decide (qHi < S / 2) &&
    checkPtsCover uPts &&
    checkIntervals (fun lo hi =>
      let m := midEven lo hi
      let h := max (Int.natAbs (m - lo) : ℤ) (Int.natAbs (hi - m) : ℤ)
      decide (evalObtuseHi qLoI qHiI bI m + divCeil (L * h) S ≤ aI.1)) uPts

/-- Check that a list of obtuse `q`-slices covers `[0, qMaxHi]` without gaps. -/
def checkObtuseSlicesTail (qMaxHi : ℤ) : ℤ → List (ℤ × ℤ × List ℤ) → Bool
  | prevHi, [] => decide (qMaxHi ≤ prevHi)
  | prevHi, (qLo, qHi, _) :: rest =>
      decide (qLo ≤ prevHi) && checkObtuseSlicesTail qMaxHi qHi rest

/-- Check that obtuse slices cover `[0, qMaxHi]` and every slice passes. -/
def checkObtuseSlices (qMaxHi : ℤ) (bI aI : ℤ × ℤ) : List (ℤ × ℤ × List ℤ) → Bool
  | [] => false
  | (qLo, qHi, uPts) :: rest =>
      decide (qLo == 0) &&
      checkObtuseSlicesTail qMaxHi qHi rest &&
      checkObtuseSlice bI aI (qLo, qHi, uPts) &&
      rest.all (checkObtuseSlice bI aI)

/-- Generic envelope certificate for `envelopeG q b t ≤ a` on `(0, qMax] × [0, 2π]`. -/
structure EnvelopeCertificate where
  qMaxNum : ℤ
  qMaxDen : ℕ
  aNum : ℤ
  aDen : ℕ
  bNum : ℤ
  bDen : ℕ
  acutePts : List ℤ
  obtuseSlices : List (ℤ × ℤ × List ℤ)
  deriving Repr

/-- Top-level computable certificate checker. Returns `true` only when the
certificate proves `envelopeG q b t ≤ a` for all `0 < q ≤ qMax` and `0 ≤ t ≤ 2π`. -/
def checkEnvelope (cert : EnvelopeCertificate) : Bool :=
  if cert.qMaxDen == 0 || cert.aDen == 0 || cert.bDen == 0 then
    false
  else if !(0 < cert.qMaxNum && 2 * cert.qMaxNum < (cert.qMaxDen : ℤ) &&
            cert.bNum ≤ 2 * (cert.bDen : ℤ)) then
    false
  else
    let qMaxI := ofRatI cert.qMaxNum cert.qMaxDen
    let aI := ofRatI cert.aNum cert.aDen
    let bI := ofRatI cert.bNum cert.bDen
    if !(0 ≤ qMaxI.1 && qMaxI.2 < S / 2) then
      false
    else
      let L := lipHi qMaxI bI
      checkPtsCover cert.acutePts &&
      checkIntervals (checkAcuteInterval qMaxI bI aI L) cert.acutePts &&
      checkObtuseSlices qMaxI.2 bI aI cert.obtuseSlices

end Geodesy.Spherical.EnvelopeCert
