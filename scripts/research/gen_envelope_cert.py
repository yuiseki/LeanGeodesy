#!/usr/bin/env python3
"""
Untrusted Python certificate generator for LeanGeodesy's generic EnvelopeCertificate checker.

Generates Lean 4 `EnvelopeCertificate` definitions (scaled by S = 10^9) for
arbitrary (N, k, qMax, a, b) that are verified inside Lean 4 via pure kernel `decide`
(zero `native_decide`, zero `sorry`, standard 3 axioms only).
"""
import argparse
import math
from fractions import Fraction

S = 10**9
PI_LO = 3141592653
PI_HI = 3141592654
PI_HALF_LO = 1570796326
PI_HALF_HI = 1570796327


def div_floor(a: int, b: int) -> int:
    assert b > 0
    return a // b


def div_ceil(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def of_rat(p: int, q: int):
    return (div_floor(p * S, q), div_ceil(p * S, q))


def addI(x, y):
    return (x[0] + y[0], x[1] + y[1])


def subI(x, y):
    return (x[0] - y[1], x[1] - y[0])


def negI(x):
    return (-x[1], -x[0])


def mulI(x, y):
    ps = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return (div_floor(min(ps), S), div_ceil(max(ps), S))


def divPosI(x, y):
    assert y[0] > 0
    lo = min(div_floor(x[0] * S, y[0]), div_floor(x[0] * S, y[1]))
    hi = max(div_ceil(x[1] * S, y[0]), div_ceil(x[1] * S, y[1]))
    return (lo, hi)


def sin_small_I(x):
    assert x[0] >= 0
    x1 = x
    x2 = (div_floor(x[0] * x[0], S), div_ceil(x[1] * x[1], S))
    x3 = (div_floor(x2[0] * x[0], S), div_ceil(x2[1] * x[1], S))
    x5 = (div_floor(x3[0] * x2[0], S), div_ceil(x3[1] * x2[1], S))
    x7 = (div_floor(x5[0] * x2[0], S), div_ceil(x5[1] * x2[1], S))
    x9 = (div_floor(x7[0] * x2[0], S), div_ceil(x7[1] * x2[1], S))
    x11 = (div_floor(x9[0] * x2[0], S), div_ceil(x9[1] * x2[1], S))
    lo = (x1[0] - div_ceil(x3[1], 6) + div_floor(x5[0], 120)
          - div_ceil(x7[1], 5040) + div_floor(x9[0], 362880)
          - div_ceil(x11[1], 39916800))
    hi = (x1[1] - div_floor(x3[0], 6) + div_ceil(x5[1], 120)
          - div_floor(x7[0], 5040) + div_ceil(x9[1], 362880))
    return (max(0, lo), min(S, hi))


def cos_small_I(x):
    assert x[0] >= 0
    x2 = (div_floor(x[0] * x[0], S), div_ceil(x[1] * x[1], S))
    x4 = (div_floor(x2[0] * x2[0], S), div_ceil(x2[1] * x2[1], S))
    x6 = (div_floor(x4[0] * x2[0], S), div_ceil(x4[1] * x2[1], S))
    x8 = (div_floor(x6[0] * x2[0], S), div_ceil(x6[1] * x2[1], S))
    x10 = (div_floor(x8[0] * x2[0], S), div_ceil(x8[1] * x2[1], S))
    x12 = (div_floor(x10[0] * x2[0], S), div_ceil(x10[1] * x2[1], S))
    lo = (S - div_ceil(x2[1], 2) + div_floor(x4[0], 24)
          - div_ceil(x6[1], 720) + div_floor(x8[0], 40320)
          - div_ceil(x10[1], 3628800))
    hi = (S - div_floor(x2[0], 2) + div_ceil(x4[1], 24)
          - div_floor(x6[0], 720) + div_ceil(x8[1], 40320)
          - div_floor(x10[0], 3628800) + div_ceil(x12[1], 479001600))
    return (max(-S, lo), min(S, hi))


def sin_cos_pt(t_int: int):
    """Exact mirror of Lean's `sinCosPt` for 0 <= t_int <= PI_LO."""
    if t_int <= PI_HALF_HI:
        x = (t_int, t_int)
        return sin_small_I(x), cos_small_I(x)
    else:
        lo = PI_LO - t_int
        hi = PI_HI - t_int
        if lo < 0:
            lo = 0
        if hi < 0:
            hi = 0
        x = (lo, hi)
        return sin_small_I(x), negI(cos_small_I(x))


def arctan_nonneg_I(y):
    assert y[0] >= 0
    yl = y[0]
    yl2_l = div_floor(yl * yl, S)
    yl2_u = div_ceil(yl * yl, S)
    yl3_u = div_ceil(yl2_u * yl, S)
    yl5_l = div_floor(div_floor(yl2_l * yl2_l, S) * yl, S)
    yl7_u = div_ceil(div_ceil(yl2_u * yl2_u, S) * yl3_u, S)
    lo = yl - div_ceil(yl3_u, 3) + div_floor(yl5_l, 5) - div_ceil(yl7_u, 7)

    yh = y[1]
    yh2_l = div_floor(yh * yh, S)
    yh2_u = div_ceil(yh * yh, S)
    yh3_l = div_floor(yh2_l * yh, S)
    yh5_u = div_ceil(div_ceil(yh2_u * yh2_u, S) * yh, S)
    yh7_l = div_floor(div_floor(yh2_l * yh2_l, S) * yh3_l, S)
    yh9_u = div_ceil(div_ceil(yh5_u * yh2_u, S) * yh2_u, S)
    hi = yh - div_floor(yh3_l, 3) + div_ceil(yh5_u, 5) - div_floor(yh7_l, 7) + div_ceil(yh9_u, 9)
    return (max(0, lo), hi)


def fq_pt_I(qI, t_int: int):
    if qI[1] <= 0:
        return (0, 0)
    sI, cI = sin_cos_pt(t_int)
    num = mulI(qI, sI)
    num = (max(0, num[0]), max(0, num[1]))
    den = addI((S, S), mulI(qI, cI))
    yI = divPosI(num, den)
    yI = (max(0, yI[0]), max(0, yI[1]))
    aI = arctan_nonneg_I(yI)
    return (2 * aI[0], 2 * aI[1])


def eval_acute_hi(qMaxI, bI, t_int: int):
    """Exact mirror of Lean's `evalAcuteHi` for even t_int with 0 <= t_int <= PI_LO."""
    half = t_int // 2
    s_h, c_h = sin_cos_pt(half)
    num1 = mulI(qMaxI, s_h)
    num1 = (max(0, num1[0]), max(0, num1[1]))
    den1 = subI((S, S), mulI(qMaxI, c_h))
    y1 = divPosI(num1, den1)
    y1 = (max(0, y1[0]), max(0, y1[1]))
    a1 = arctan_nonneg_I(y1)
    f1 = (2 * a1[0], 2 * a1[1])
    f2 = fq_pt_I(qMaxI, t_int)
    two_minus_b = subI((2 * S, 2 * S), bI)
    term1 = mulI(two_minus_b, f1)
    b_half_t = mulI(bI, (half, half))
    return subI(addI(term1, f2), b_half_t)[1]


def eval_obtuse_hi(qLoI, qHiI, bI, u_int: int):
    """Exact mirror of Lean's `evalObtuseHi` for even u_int with 0 <= u_int <= PI_LO."""
    half = u_int // 2
    f1 = fq_pt_I(qHiI, half)
    f2 = fq_pt_I(qLoI, u_int)
    two_minus_b = subI((2 * S, 2 * S), bI)
    term1 = mulI(two_minus_b, f1)
    pi_minus_half = (PI_LO - half, PI_HI - half)
    term3 = mulI(bI, pi_minus_half)
    return subI(subI(term1, f2), term3)[1]


def lip_hi(qHiI, bI):
    two_minus_b_half = (div_floor(2 * S - bI[1], 2), div_ceil(2 * S - bI[0], 2))
    factor = addI(two_minus_b_half, (S, S))
    dq = divPosI((2 * qHiI[0], 2 * qHiI[1]), subI((S, S), qHiI))
    abs_b_half = div_ceil(max(abs(bI[0]), abs(bI[1])), 2)
    return addI(mulI(factor, dq), (0, abs_b_half))[1]


def choose_midpoint(lo: int, hi: int) -> int:
    """Must match Lean's `midEven lo hi`: even integer in [0, PI_LO] closest to (lo+hi)/2."""
    m = ((lo + hi) // 2) & ~1
    if m > PI_LO - 1:
        m = (PI_LO - 1) & ~1
    return m


def build_acute(qMax: Fraction, a: Fraction, b: Fraction, max_depth: int = 24):
    qMaxI = of_rat(qMax.numerator, qMax.denominator)
    aI = of_rat(a.numerator, a.denominator)
    bI = of_rat(b.numerator, b.denominator)
    L = lip_hi(qMaxI, bI)
    pts = [0]

    def solve(lo, hi, depth=0):
        m = choose_midpoint(lo, hi)
        h = max(abs(m - lo), abs(hi - m))
        val = eval_acute_hi(qMaxI, bI, m) + div_ceil(L * h, S)
        if val <= aI[0]:
            pts.append(hi)
            return True
        if depth >= max_depth or hi - lo <= 8:
            return False
        mid = ((lo + hi) // 2) & ~1
        if mid <= lo or mid >= hi:
            return False
        return solve(lo, mid, depth + 1) and solve(mid, hi, depth + 1)

    ok = solve(0, PI_HI)
    return ok, pts


def build_obtuse(qMax: Fraction, a: Fraction, b: Fraction, max_slices: int = 8, max_depth: int = 24):
    qMaxI = of_rat(qMax.numerator, qMax.denominator)
    aI = of_rat(a.numerator, a.denominator)
    bI = of_rat(b.numerator, b.denominator)
    qHi_total = qMaxI[1]
    for n_q_slices in range(1, max_slices + 1):
        slices = []
        all_ok = True
        for i in range(n_q_slices):
            qLo = (qHi_total * i) // n_q_slices
            qHi = div_ceil(qHi_total * (i + 1), n_q_slices)
            qLoI = (qLo, qLo)
            qHiI = (qHi, qHi)
            L = lip_hi(qHiI, bI)
            pts = [0]

            def solve(lo, hi, depth=0):
                m = choose_midpoint(lo, hi)
                h = max(abs(m - lo), abs(hi - m))
                val = eval_obtuse_hi(qLoI, qHiI, bI, m) + div_ceil(L * h, S)
                if val <= aI[0]:
                    pts.append(hi)
                    return True
                if depth >= max_depth or hi - lo <= 8:
                    return False
                mid = ((lo + hi) // 2) & ~1
                if mid <= lo or mid >= hi:
                    return False
                return solve(lo, mid, depth + 1) and solve(mid, hi, depth + 1)

            if not solve(0, PI_HI):
                all_ok = False
                break
            slices.append((qLo, qHi, pts))
        if all_ok:
            return True, slices
    return False, []


def format_lean_cert(name: str, qMax: Fraction, a: Fraction, b: Fraction, acute_pts, obtuse_slices) -> str:
    def fmt_list(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"
    lines = [
        f"def {name} : EnvelopeCertificate where",
        f"  qMaxNum := {qMax.numerator}",
        f"  qMaxDen := {qMax.denominator}",
        f"  aNum := {a.numerator}",
        f"  aDen := {a.denominator}",
        f"  bNum := {b.numerator}",
        f"  bDen := {b.denominator}",
        f"  acutePts := {fmt_list(acute_pts)}",
        f"  obtuseSlices := [",
    ]
    for idx, (qLo, qHi, uPts) in enumerate(obtuse_slices):
        comma = "," if idx + 1 < len(obtuse_slices) else ""
        lines.append(f"    ({qLo}, {qHi}, {fmt_list(uPts)}){comma}")
    lines.append("  ]")
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--name", default="cert")
    p.add_argument("--qmax", required=True)
    p.add_argument("--a", required=True)
    p.add_argument("--b", required=True)
    args = p.parse_args()
    qM = Fraction(args.qmax)
    a = Fraction(args.a)
    b = Fraction(args.b)
    ok1, ap = build_acute(qM, a, b)
    ok2, os = build_obtuse(qM, a, b)
    if not (ok1 and ok2):
        raise SystemExit(f"Failed to build certificate: acute={ok1}, obtuse={ok2}")
    print(format_lean_cert(args.name, qM, a, b, ap, os))
