import LeanGeodesy.Spherical.EnvelopeCertificateSound
import LeanGeodesy.Spherical.IntegerDegreeGeneral
import LeanGeodesy.Spherical.LeapsInBounds

/-!
# P2: Generic Checker Reproduction of `N = 9` (`43.909°`) & Negative Tests

This module reproduces the `N = 9` lower bound `r(9) ≥ arccos (67 / 93) > 43.909°`
purely through the generic `EnvelopeCertificate` checker (`checkEnvelope`,
`inscribedTriangle_affine_bound_of_cert`, `covering_lower_arccos_of_two_affine_bounds`),
without calling the hand-crafted `inscribedTriangle_L1_bound` or
`inscribedTriangle_L2_bound` theorems.

It also includes negative tests confirming that `checkEnvelope` rejects malformed
or unsound certificates.
-/

namespace Geodesy.Spherical

open Real EnvelopeCert

set_option maxRecDepth 10000

def cert9_43p909_L1 : EnvelopeCertificate where
  qMaxNum := 13
  qMaxDen := 80
  aNum := 353
  aDen := 500
  bNum := 4
  bDen := 25
  acutePts := [0, 785398162, 1178097244, 1374446784, 1472621554, 1570796326, 1619883710, 1668971096, 1693514788, 1718058480, 1742602172, 1754874018, 1767145866, 1779417712, 1791689558, 1803961404, 1816233250, 1828505096, 1834641018, 1840776942, 1846912864, 1853048788, 1859184712, 1865320636, 1871456558, 1877592482, 1883728404, 1889864328, 1896000250, 1902136174, 1908272098, 1914408022, 1920543944, 1926679868, 1932815790, 1938951714, 1945087636, 1951223560, 1957359484, 1963495408, 1969631330, 1975767254, 1981903176, 1988039100, 1994175022, 2000310946, 2006446868, 2012582792, 2018718714, 2024854638, 2037126484, 2049398330, 2061670178, 2073942024, 2086213870, 2110757562, 2135301254, 2159844948, 2208932332, 2258019718, 2356194490, 2454369260, 2552544030, 2748893572, 3141592654]
  obtuseSlices := [
    (0, 162500000, [0, 1570796326, 2356194490, 3141592654])
  ]

theorem cert9_43p909_L1_ok : checkEnvelope cert9_43p909_L1 = true := by decide

def cert9_43p909_L2 : EnvelopeCertificate where
  qMaxNum := 13
  qMaxDen := 80
  aNum := 303
  aDen := 200
  bNum := -41
  bDen := 100
  acutePts := [0, 785398162, 1570796326, 1767145866, 1963495408, 2061670178, 2110757562, 2159844948, 2208932332, 2233476024, 2258019718, 2282563410, 2307107104, 2319378950, 2331650796, 2343922642, 2356194490, 2368466336, 2380738182, 2393010028, 2399145950, 2405281874, 2411417796, 2417553720, 2423689642, 2429825566, 2435961488, 2442097412, 2448233336, 2454369260, 2460505182, 2466641106, 2472777028, 2478912952, 2481980912, 2485048874, 2488116836, 2491184798, 2494252758, 2497320720, 2500388682, 2503456644, 2506524604, 2509592566, 2512660528, 2515728490, 2521864412, 2528000336, 2534136258, 2540272182, 2546408106, 2552544030, 2558679952, 2564815876, 2570951798, 2577087722, 2583223644, 2589359568, 2595495490, 2601631414, 2607767336, 2613903260, 2626175106, 2638446952, 2650718800, 2662990646, 2675262492, 2687534338, 2699806186, 2724349878, 2748893572, 2773437264, 2797980956, 2847068342, 2896155726, 2945243112, 3043417882, 3141592654]
  obtuseSlices := [
    (0, 162500000, [0, 196349540, 392699080, 589048620, 785398162, 981747702, 1079922472, 1178097244, 1276272014, 1374446784, 1472621554, 1570796326, 1619883710, 1668971096, 1718058480, 1767145866, 1816233250, 1865320636, 1914408022, 1963495408, 2012582792, 2061670178, 2110757562, 2159844948, 2208932332, 2258019718, 2307107104, 2356194490, 2405281874, 2454369260, 2503456644, 2552544030, 2601631414, 2650718800, 2699806186, 2748893572, 2847068342, 2945243112, 3043417882, 3141592654])
  ]

theorem cert9_43p909_L2_ok : checkEnvelope cert9_43p909_L2 = true := by decide

/-- P2 reproduction of `r(9) ≥ arccos (67 / 93)` via the generic `EnvelopeCertificate` checker
(zero dependency on `inscribedTriangle_L1_bound` / `inscribedTriangle_L2_bound`). -/
theorem covering_nine_lower_arccos_67_93_via_cert {p : Fin 9 → UnitSphere} {r : ℝ}
    (hcov : IsCovering p r) : Real.arccos (67 / 93) ≤ r := by
  have hb1 := inscribedTriangle_affine_bound_of_cert cert9_43p909_L1 cert9_43p909_L1_ok
  have hb2 := inscribedTriangle_affine_bound_of_cert cert9_43p909_L2 cert9_43p909_L2_ok
  dsimp [cert9_43p909_L1] at hb1
  dsimp [cert9_43p909_L2] at hb2
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have h := covering_lower_arccos_of_two_affine_bounds (N := 9) (k := 4)
    (qMax := 13 / 80) (a₁ := 353 / 500) (b₁ := 4 / 25) (a₂ := 303 / 200) (b₂ := -41 / 100)
    (by decide) (by norm_num) (by norm_num)
    (by simpa using hb1) (by simpa using hb2)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hcov
  simpa [show (1 - (13 / 80 : ℝ)) / (1 + 13 / 80) = 67 / 93 by norm_num] using h

/-- P2 reproduction of `LowerBound 9 (43909 / 1000)` via the generic checker. -/
theorem leaps_sphericalCovering_lower_nine_43_909_via_cert :
    ∀ b : ℝ, ∀ x : Fin 9 → EuclideanSpace ℝ (Fin 3),
      ((∀ i, ‖x i‖ = 1) ∧
        ∀ y : EuclideanSpace ℝ (Fin 3),
          ‖y‖ = 1 →
            ∃ i, InnerProductGeometry.angle (x i) y ≤
              b * Real.pi / 180) →
      (43909 / 1000 : ℝ) ≤ b :=
  leaps_sphericalCovering_lower_of_arccos
    covering_nine_lower_arccos_67_93_via_cert
    arccos_67_div_93_gt_43_909_deg

/-! ### Negative tests: malformed and unsound certificates are rejected -/

theorem neg_zero_den :
    checkEnvelope { cert9_43p909_L1 with qMaxDen := 0 } = false := by decide

theorem neg_qmax_too_large :
    checkEnvelope { cert9_43p909_L1 with qMaxNum := 1, qMaxDen := 2 } = false := by decide

theorem neg_slope_gt_two :
    checkEnvelope { cert9_43p909_L1 with bNum := 3, bDen := 1 } = false := by decide

theorem neg_incomplete_acute_cover :
    checkEnvelope { cert9_43p909_L1 with acutePts := [0, 3000000000] } = false := by decide

theorem neg_nonincreasing_acute_pts :
    checkEnvelope { cert9_43p909_L1 with acutePts := [0, 2000000000, 1000000000, 3141592654] } =
      false := by decide

theorem neg_obtuse_q_gap :
    checkEnvelope { cert9_43p909_L2 with
      obtuseSlices := [(0, 50000000, [0, 3141592654]), (60000000, 162500000, [0, 3141592654])] } =
      false := by decide

theorem neg_underestimated_intercept :
    checkEnvelope { cert9_43p909_L1 with aNum := 1, aDen := 10 } = false := by decide

end Geodesy.Spherical
