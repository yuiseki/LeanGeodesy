#!/usr/bin/env python3
"""Bounded exploratory perturbation of the current 18-cap witness.

This is not a certificate checker. It computes a floating-point objective to
propose or reject local candidates. Any candidate must be rationalized and
checked by the unchanged Leaps in Bounds checker before it can support a bound.
"""

from __future__ import annotations

import argparse
import math
import re
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.spatial import ConvexHull, QhullError


def read_vectors(path: Path) -> np.ndarray:
    text = path.read_text()
    match = re.search(r"(?m)^\s*data:\s*\|\s*\n((?:\s{4}.+\n?)+)", text)
    if not match:
        raise ValueError(f"No inline vectors found in {path}")
    vectors = []
    for row in match.group(1).splitlines():
        values = [Fraction(part.strip()) for part in row.strip().split(",")]
        if len(values) != 3:
            raise ValueError("Expected three rational coordinates per row")
        vectors.append([float(value) for value in values])
    points = np.asarray(vectors, dtype=np.float64)
    if points.shape != (18, 3):
        raise ValueError(f"Expected 18 centers, received shape {points.shape}")
    return points


def support_margin(points: np.ndarray) -> float:
    """Return min support of an origin-containing hull, or -inf otherwise."""
    try:
        hull = ConvexHull(points)
    except QhullError:
        return -math.inf
    offsets = hull.equations[:, -1]
    if np.any(offsets >= -1e-12):
        return -math.inf
    return float(np.min(-offsets))


def move_on_sphere(point: np.ndarray, direction: np.ndarray, step: float) -> np.ndarray:
    tangent = direction - np.dot(direction, point) * point
    norm = np.linalg.norm(tangent)
    if norm < 1e-14:
        return point.copy()
    tangent /= norm
    return math.cos(step) * point + math.sin(step) * tangent


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--seed", type=int, default=1802026)
    parser.add_argument("--evaluations", type=int, default=1200)
    args = parser.parse_args()
    if args.evaluations < 1:
        raise ValueError("evaluations must be positive")

    points = read_vectors(args.certificate)
    points /= np.linalg.norm(points, axis=1)[:, None]
    initial = support_margin(points)
    if not math.isfinite(initial):
        raise ValueError("Baseline hull does not strictly contain the origin")

    rng = np.random.default_rng(args.seed)
    best = points.copy()
    best_margin = initial
    start = time.monotonic()
    for iteration in range(args.evaluations):
        # Geometric cooling makes this a small, reproducible neighborhood probe.
        fraction = iteration / max(1, args.evaluations - 1)
        step = 2e-3 * (1 - fraction) + 2e-5 * fraction
        index = int(rng.integers(0, len(best)))
        trial = best.copy()
        trial[index] = move_on_sphere(trial[index], rng.normal(size=3), step)
        margin = support_margin(trial)
        if margin > best_margin:
            best, best_margin = trial, margin

    angle_initial = math.degrees(math.acos(min(1.0, max(-1.0, initial))))
    angle_best = math.degrees(math.acos(min(1.0, max(-1.0, best_margin))))
    print(f"seed={args.seed}")
    print(f"evaluations={args.evaluations}")
    print(f"initial_min_support={initial:.16g}")
    print(f"best_min_support={best_margin:.16g}")
    print(f"initial_angle_degrees={angle_initial:.12f}")
    print(f"best_angle_degrees={angle_best:.12f}")
    print(f"strict_improvement={best_margin > initial}")
    print(f"elapsed_seconds={time.monotonic() - start:.3f}")
    if best_margin > initial:
        print("candidate=found; not a proof and not yet rationalized or certified")
    else:
        print("candidate=none in this bounded local probe")


if __name__ == "__main__":
    main()
