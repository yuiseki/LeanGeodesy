import LeanGeospatial.World.Reachability
import LeanSpatialStatistics.Randomization.Basic

/-!
# A displacement budget for composed randomizers (joint E/F)

Scenes are families of regions in a metric space. A pair list `D` and a
clearance `c` give the condition `Clear c D R`: regions paired in `D` keep
distance at least `c` (`Clear`). A randomizer step moves the whole scene by a
map displacing every point by at most `δ` (`small δ`, `move`).

* One step costs at most `2δ` of clearance (`clear_move`), so `n` steps cost
  at most `2nδ` (`clear_moves`).
* Positive clearance implies the `disjoint` constraints of LeanGeospatial
  (`valid_of_clear`), hence **a composition of `n` steps of size `δ` keeps the
  scene valid whenever `2nδ < c`** (`budget_valid`), and almost surely so for a
  random sequence of such steps (`ae_budget_valid`, via
  `SpatialStatistics.Randomization.ae_valid_random`).
* **Per-step bounds do not compose by themselves** (`drift_breaks`): two steps
  of size `3/10`, each below half the clearance `1`, merge `{0}` and `{1}`.
  Disjointness is preserved by every single step but is not an invariant set
  for the step family; the clearance budget is what composes.
-/

namespace JointWorld.Clearance

open Set MeasureTheory Geospatial.World

variable {X ι : Type*} [PseudoMetricSpace X]

/-- Paired regions keep distance at least `c`. -/
def Clear (c : ℝ) (D : List (ι × ι)) (R : ι → Set X) : Prop :=
  ∀ p ∈ D, ∀ a ∈ R p.1, ∀ b ∈ R p.2, c ≤ dist a b

/-- Maps that displace every point by at most `δ`. -/
def small (δ : ℝ) : Set (X → X) := {f | ∀ x, dist (f x) x ≤ δ}

/-- Move every region of a scene by `f`. -/
def move (f : X → X) (R : ι → Set X) : ι → Set X := fun i => f '' R i

/-- The `disjoint` constraints for the pairs of `D`. -/
def disjointCs (D : List (ι × ι)) : List (Constraint ι) := D.map fun p => .disjoint p.1 p.2

/-- **One step costs at most `2δ` of clearance.** -/
theorem clear_move {c δ : ℝ} {D : List (ι × ι)} {R : ι → Set X} (h : Clear c D R) {f : X → X}
    (hf : f ∈ small δ) : Clear (c - 2 * δ) D (move f R) := by
  rintro p hp _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have := h p hp a ha b hb
  have h1 := hf a
  have h2 := hf b
  have := dist_triangle a (f a) b
  have := dist_triangle (f a) (f b) b
  rw [dist_comm] at h1
  linarith

/-- **`n` steps cost at most `2nδ`.** -/
theorem clear_moves {δ : ℝ} (fs : List (X → X)) (hfs : ∀ f ∈ fs, f ∈ small δ) {c : ℝ}
    {D : List (ι × ι)} {R : ι → Set X} (h : Clear c D R) :
    Clear (c - 2 * δ * fs.length) D (fs.foldr move R) := by
  induction fs with
  | nil => simpa using h
  | cons f fs ih =>
    have := clear_move (ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)) (hfs f List.mem_cons_self)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    convert this using 1
    ring

/-- **Positive clearance gives the `disjoint` constraints.** -/
theorem valid_of_clear {c : ℝ} (hc : 0 < c) {D : List (ι × ι)} {R : ι → Set X} (h : Clear c D R) :
    Valid R (disjointCs D) := by
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  show Geospatial.Disjoint (R p.1) (R p.2)
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx1 hx2
  have := h p hp x hx1 x hx2
  rw [dist_self] at this
  linarith

/-- **A clearance budget keeps a composed randomization valid.** -/
theorem budget_valid {δ c : ℝ} (fs : List (X → X)) (hfs : ∀ f ∈ fs, f ∈ small δ)
    (hb : 2 * δ * fs.length < c) {D : List (ι × ι)} {R : ι → Set X} (h : Clear c D R) :
    Valid (fs.foldr move R) (disjointCs D) :=
  valid_of_clear (by linarith) (clear_moves fs hfs h)

/-- **…almost surely for random step sequences.** -/
theorem ae_budget_valid {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (F : Ω → List (X → X))
    {n : ℕ} {δ c : ℝ} (hlen : ∀ᵐ ω ∂ν, (F ω).length = n) (hsmall : ∀ᵐ ω ∂ν, ∀ f ∈ F ω, f ∈ small δ)
    (hb : 2 * δ * n < c) {D : List (ι × ι)} {R : ι → Set X} (h : Clear c D R) :
    ∀ᵐ ω ∂ν, Valid ((F ω).foldr move R) (disjointCs D) := by
  filter_upwards [hlen, hsmall] with ω h1 h2
  exact budget_valid (F ω) h2 (by rw [h1]; exact hb) h

/-- A step of size `s` towards `1/2`. -/
noncomputable def toward (s : ℝ) (x : ℝ) : ℝ := if x < 1 / 2 then x + s else x - s

theorem toward_small {s : ℝ} (hs : 0 ≤ s) : toward s ∈ small s := by
  intro x
  unfold toward
  split_ifs <;> simp [abs_of_nonneg hs]

/-- **Per-step bounds do not compose**: two steps of size `3/10 < 1/2` merge
`{0}` and `{1}`, which have clearance `1`. -/
theorem drift_breaks :
    Clear 1 [(0, 1)] ![({0} : Set ℝ), {1}] ∧ toward (3 / 10) ∈ small (3 / 10) ∧
      toward (2 / 10) ∈ small (3 / 10) ∧
      ¬ Valid ([toward (2 / 10), toward (3 / 10)].foldr move ![({0} : Set ℝ), {1}])
        (disjointCs [((0 : Fin 2), (1 : Fin 2))]) := by
  refine ⟨?_, toward_small (by norm_num), fun x => (toward_small (by norm_num) x).trans (by norm_num),
    fun hv => ?_⟩
  · intro p hp a ha b hb
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_singleton_iff] at ha hb
    subst ha hb
    norm_num [Real.dist_eq]
  · have h := hv _ List.mem_cons_self
    change Geospatial.Disjoint _ _ at h
    have hmem : (1 / 2 : ℝ) ∈ ([toward (2 / 10), toward (3 / 10)].foldr move
        ![({0} : Set ℝ), {1}]) 0 ∩ ([toward (2 / 10), toward (3 / 10)].foldr move ![({0} : Set ℝ), {1}]) 1 := by
      simp only [List.foldr_cons, List.foldr_nil, move, Matrix.cons_val_zero, Matrix.cons_val_one,
        image_singleton, mem_inter_iff, mem_singleton_iff, toward]
      norm_num
    rw [h] at hmem
    exact hmem

end JointWorld.Clearance
