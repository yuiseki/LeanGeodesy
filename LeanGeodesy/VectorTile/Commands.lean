import LeanGeodesy.Elevation.Residual
import Mathlib.Tactic.Linarith

/-!
# The geometry of a vector tile as a list of numbers

A vector tile writes points, lines and rings as commands (`MoveTo` 1, `LineTo` 2, `ClosePath` 7, with
a count) followed by the steps from point to point, each step as a number without a sign.

* `readPoints_writePoints`, `readPaths_writePaths`: **points, lines and rings are read back.**  The
  cursor stays on the last point when a ring is closed; writer and reader have to agree on that.
* `zigzag_lt`, `command_lt`, `step_bound`: when every number fits in 32 bits.
* `points_example`, `lines_example`, `polygon_example`, `polygons_example`: the examples of the
  specification.
-/

namespace Geodesy.VectorTile

open Elevation (zigzag unzigzag unzigzag_zigzag zigzag_le)

/-- A command and how often it is carried out. -/
def command (id count : ℕ) : ℕ := id + 8 * count

theorem command_mod {id : ℕ} (h : id < 8) (n : ℕ) : command id n % 8 = id := by
  unfold command; omega

theorem command_div {id : ℕ} (h : id < 8) (n : ℕ) : command id n / 8 = n := by
  unfold command; omega

/-- A point in whole tile units. -/
abbrev Pt := ℤ × ℤ

/-- The steps from the cursor through the points. -/
def steps : Pt → List Pt → List ℕ
  | _, [] => []
  | c, p :: ps => zigzag (p.1 - c.1) :: zigzag (p.2 - c.2) :: steps p ps

/-- Read `n` steps: the points, the cursor, and what follows. -/
def readSteps : ℕ → Pt → List ℕ → Option (List Pt × Pt × List ℕ)
  | 0, c, l => some ([], c, l)
  | n + 1, c, a :: b :: l =>
    let p : Pt := (c.1 + unzigzag a, c.2 + unzigzag b)
    (readSteps n p l).map fun r => (p :: r.1, r.2)
  | _ + 1, _, _ => none

theorem readSteps_steps (ps : List Pt) (c : Pt) (l : List ℕ) :
    readSteps ps.length c (steps c ps ++ l) = some (ps, ps.getLastD c, l) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    have e : ((c.1 + (p.1 - c.1), c.2 + (p.2 - c.2)) : Pt) = p := by ext <;> simp
    simp only [steps, List.length_cons, List.cons_append, readSteps, unzigzag_zigzag, e, ih,
      Option.map_some, List.getLastD_cons]

/-! ### Points -/

/-- A feature of points. -/
def writePoints (ps : List Pt) : List ℕ := command 1 ps.length :: steps (0, 0) ps

/-- Read a feature of points. -/
def readPoints : List ℕ → Option (List Pt)
  | [] => none
  | h :: l => if h % 8 = 1 then (readSteps (h / 8) (0, 0) l).map Prod.fst else none

/-- **Points are read back.** -/
theorem readPoints_writePoints (ps : List Pt) : readPoints (writePoints ps) = some ps := by
  have h := readSteps_steps ps (0, 0) []
  rw [List.append_nil] at h
  simp [writePoints, readPoints, command_mod, command_div, h]

/-! ### Lines and rings -/

/-- A line or a ring: where it begins, and the points after that. -/
abbrev Path := Pt × List Pt

/-- Lines (`close = false`) or rings (`close = true`), one after the other. -/
def writePaths (close : Bool) : Pt → List Path → List ℕ
  | _, [] => []
  | c, (a, ps) :: rs => command 1 1 :: (steps c [a] ++ (command 2 ps.length :: (steps a ps ++
      ((if close then [command 7 1] else []) ++ writePaths close (ps.getLastD a) rs))))

/-- Take the command that closes a ring. -/
def takeClose : Bool → List ℕ → Option (List ℕ)
  | false, l => some l
  | true, e :: l => if e = command 7 1 then some l else none
  | true, [] => none

/-- Read at most `n` lines or rings. -/
def readPaths (close : Bool) : ℕ → Pt → List ℕ → Option (List Path)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, c, h :: l =>
    if h = command 1 1 then
      (readSteps 1 c l).bind fun r =>
        match r.2.2 with
        | [] => none
        | k :: l' => if k % 8 = 2 then
            (readSteps (k / 8) r.2.1 l').bind fun s => (takeClose close s.2.2).bind fun m =>
              (readPaths close n s.2.1 m).map ((r.2.1, s.1) :: ·)
          else none
    else none

/-- **Lines and rings are read back.** -/
theorem readPaths_writePaths (close : Bool) (rs : List Path) (n : ℕ) (hn : rs.length ≤ n) (c : Pt) :
    readPaths close n c (writePaths close c rs) = some rs := by
  induction rs generalizing n c with
  | nil => cases n <;> rfl
  | cons r rs ih =>
    obtain ⟨a, ps⟩ := r
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 := fun l => readSteps_steps [a] c l
    simp only [List.length_singleton, List.getLastD_cons, List.getLastD_nil] at h1
    have h2 : ∀ l, takeClose close ((if close then [command 7 1] else []) ++ l) = some l := by
      intro l; cases close <;> simp [takeClose]
    rw [writePaths, readPaths, ite_eq_left rfl, h1]
    simp only [Option.bind_some, command_mod (show 2 < 8 by decide), command_div (show 2 < 8 by decide),
      ↓reduceIte, readSteps_steps, h2, ih n (by simpa using hn), Option.map_some]

/-! ### 32 bits -/

/-- **A step fits in 32 bits** when it is at most `2^31 - 1` either way. -/
theorem zigzag_lt {v : ℤ} (h : |v| ≤ 2 ^ 31 - 1) : zigzag v < 2 ^ 32 := by
  have := zigzag_le v
  have : (zigzag v : ℤ) < 2 ^ 32 := by linarith
  exact_mod_cast this

/-- A command fits in 32 bits when its count is below `2^29`. -/
theorem command_lt {id n : ℕ} (hi : id < 8) (hn : n < 2 ^ 29) : command id n < 2 ^ 32 := by
  unfold command; omega

/-- **Points within `2^30 - 1` of the corner have steps that fit.** -/
theorem step_bound {a b : ℤ} (ha : |a| ≤ 2 ^ 30 - 1) (hb : |b| ≤ 2 ^ 30 - 1) : zigzag (a - b) < 2 ^ 32 :=
  zigzag_lt ((abs_sub a b).trans (by linarith))

/-! ### The examples of the specification -/

theorem points_example : writePoints [(5, 7), (3, 2)] = [17, 10, 14, 3, 9] := by decide

theorem lines_example : writePaths false (0, 0) [((2, 2), [(2, 10), (10, 10)]), ((1, 1), [(3, 5)])] =
    [9, 4, 4, 18, 0, 16, 16, 0, 9, 17, 17, 10, 4, 8] := by decide

theorem polygon_example : writePaths true (0, 0) [((3, 6), [(8, 12), (20, 34)])] =
    [9, 6, 12, 18, 10, 12, 24, 44, 15] := by decide

theorem polygons_example : writePaths true (0, 0) [((0, 0), [(10, 0), (10, 10), (0, 10)]),
    ((11, 11), [(20, 11), (20, 20), (11, 20)]), ((13, 13), [(13, 17), (17, 17), (17, 13)])] =
    [9, 0, 0, 26, 20, 0, 0, 20, 19, 0, 15, 9, 22, 2, 26, 18, 0, 0, 18, 17, 0, 15, 9, 4, 13, 26, 0, 8,
      8, 0, 0, 7, 15] := by decide

end Geodesy.VectorTile
