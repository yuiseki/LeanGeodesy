import LeanGeodesy.Geodesic

/-!
# What intersections of hemispheres can be

Some programs build a polygon on the sphere as the intersection of the hemispheres on the inner side of its
edges. That can only give convex sets.

* `greatArc_mem_hemispheres`: **with two points that are not antipodal, an intersection of hemispheres contains
  the shorter arc between them.**
* `ne_hemispheres_of_greatArc_notMem`: so a region with a dent, one that misses a point of the arc between two
  of its points, is not an intersection of hemispheres, whichever hemispheres are chosen.
* `hemispheres_union`: the intersection of two such regions is again one; a union or a difference need not be.
-/

namespace Geodesy.Geodesic

open Real InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The points of the unit sphere on the inner side of every great circle with a normal in `N`. -/
def hemispheres (N : Set V) : Set V := {p | ‖p‖ = 1 ∧ ∀ n ∈ N, 0 ≤ (inner ℝ n p : ℝ)}

theorem hemispheres_union (M N : Set V) : hemispheres (M ∪ N) = hemispheres M ∩ hemispheres N := by
  ext p
  simp only [hemispheres, Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨⟨h, fun n hm => hn n (Or.inl hm)⟩, h, fun n hm => hn n (Or.inr hm)⟩
  · rintro ⟨⟨h, h1⟩, -, h2⟩
    exact ⟨h, fun n hm => hm.elim (h1 n) (h2 n)⟩

/-- The points of an arc as combinations of its ends. -/
theorem greatArc_eq_combination {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hs : 0 < sin (angle u w)) (t : ℝ) :
    greatArc u w t = (sin ((1 - t) * angle u w) / sin (angle u w)) • u +
      (sin (t * angle u w) / sin (angle u w)) • w := by
  have hc : (inner ℝ w u : ℝ) = cos (angle u w) := by
    rw [cos_angle, hu, hw, mul_one, div_one, real_inner_comm]
  have e : sin ((1 - t) * angle u w) =
      sin (angle u w) * cos (t * angle u w) - cos (angle u w) * sin (t * angle u w) := by
    rw [← sin_sub]; ring_nf
  rw [greatArc, arcNormal, hc, e]
  match_scalars
  · field_simp
    ring
  · field_simp

/-- **An intersection of hemispheres contains the shorter arc between any two of its points.** -/
theorem greatArc_mem_hemispheres {N : Set V} {u w : V} (hu : u ∈ hemispheres N) (hw : w ∈ hemispheres N)
    (hs : 0 < sin (angle u w)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : greatArc u w t ∈ hemispheres N := by
  refine ⟨norm_greatArc hu.1 hw.1 hs t, fun n hn => ?_⟩
  have h0 := angle_nonneg u w
  have hπ := angle_le_pi u w
  have h1 : 0 ≤ sin ((1 - t) * angle u w) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith [ht.2]) h0) (by nlinarith [ht.1, ht.2])
  have h2 : 0 ≤ sin (t * angle u w) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.1 h0) (by nlinarith [ht.1, ht.2])
  rw [greatArc_eq_combination hu.1 hw.1 hs, inner_add_right, inner_smul_right, inner_smul_right]
  have := hu.2 n hn
  have := hw.2 n hn
  positivity

/-- **A region with a dent is not an intersection of hemispheres.** -/
theorem ne_hemispheres_of_greatArc_notMem {A : Set V} {u w : V} (hu : u ∈ A) (hw : w ∈ A)
    (hs : 0 < sin (angle u w)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : greatArc u w t ∉ A) (N : Set V) :
    A ≠ hemispheres N := by
  rintro rfl
  exact h (greatArc_mem_hemispheres hu hw hs ht)

end Geodesy.Geodesic
