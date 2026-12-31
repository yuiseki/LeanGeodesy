import LeanGeodesy.MapLibre.Words
import LeanGeodesy.MapLibre.Text

/-!
# Readers for the bytes of a MapLibre tile

A reader takes something from the front of a list and returns what follows.  `Gives r w a` says that
it gives `a` on `w`, whatever follows; such statements are joined with `Gives.andThen`.
-/

namespace Geodesy.MapLibre

open Elevation (writeVarint)

variable {α β : Type*}

/-! ### Readers -/

/-- A reader takes some bytes and returns what follows. -/
abbrev Reader (α : Type*) := List ℕ → Option (α × List ℕ)

/-- The reader gives `a` on the bytes `w`, whatever follows them. -/
def Gives (r : Reader α) (w : List ℕ) (a : α) : Prop := ∀ m, r (w ++ m) = some (a, m)

/-- Read nothing. -/
def give (a : α) : Reader α := fun l => some (a, l)

/-- Read one thing and go on. -/
def andThen (r : Reader α) (f : α → Reader β) : Reader β := fun l => (r l).bind fun p => f p.1 p.2

/-- Go on only when there is a value. -/
def check (o : Option α) : Reader α := fun l => o.map fun a => (a, l)

theorem gives_give (a : α) : Gives (give a) [] a := fun _ => rfl

theorem gives_check {o : Option α} {a : α} (h : o = some a) : Gives (check o) [] a := fun _ => by
  rw [check, h]; rfl

theorem Gives.andThen {r : Reader α} {f : α → Reader β} {w v : List ℕ} {a : α} {b : β} (h : Gives r w a)
    (h' : Gives (f a) v b) : Gives (andThen r f) (w ++ v) b := fun m => by
  rw [MapLibre.andThen, List.append_assoc, h, Option.bind_some, h']

/-- The last step reads nothing more. -/
theorem Gives.last {r : Reader α} {f : α → Reader β} {w : List ℕ} {a : α} {b : β} (h : Gives r w a)
    (h' : Gives (f a) [] b) : Gives (MapLibre.andThen r f) w b := by
  have := h.andThen h'
  rwa [List.append_nil] at this

/-- The first step reads nothing. -/
theorem Gives.first {r : Reader α} {f : α → Reader β} {v : List ℕ} {a : α} {b : β} (h : Gives r [] a)
    (h' : Gives (f a) v b) : Gives (MapLibre.andThen r f) v b := h.andThen h'

/-- One byte. -/
def byte : Reader ℕ
  | [] => none
  | b :: l => some (b, l)

theorem gives_byte (b : ℕ) : Gives byte [b] b := fun _ => rfl

theorem gives_num (n : ℕ) : Gives readNum (writeVarint n) n := fun m => readNum_writeVarint n m

theorem gives_takeN (w : List ℕ) : Gives (takeN w.length) w w := fun m => takeN_append w m

/-- The same reader `n` times. -/
def times (r : Reader α) : ℕ → Reader (List α)
  | 0 => give []
  | n + 1 => andThen r fun a => andThen (times r n) fun l => give (a :: l)

theorem gives_times {r : Reader α} {f : α → List ℕ} {l : List α} (h : ∀ a ∈ l, Gives r (f a) a) :
    Gives (times r l.length) (l.flatMap f) l := by
  induction l with
  | nil => exact gives_give []
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    exact h1.andThen ((ih h2).last (gives_give _))

/-- Read until nothing is left; `fuel` bounds the number of steps. -/
def untilEnd (r : Reader α) : ℕ → List ℕ → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: l => (r (b :: l)).bind fun p => (untilEnd r fuel p.2).map (p.1 :: ·)

theorem untilEnd_flatMap {r : Reader α} {f : α → List ℕ} (l : List α) (h : ∀ a ∈ l, Gives r (f a) a)
    (h0 : ∀ a ∈ l, f a ≠ []) (fuel : ℕ) (hf : (l.flatMap f).length ≤ fuel) :
    untilEnd r fuel (l.flatMap f) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 h0
    have hp := List.length_pos_iff.2 h3
    rw [List.flatMap_cons, List.length_append] at hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have e := h1 (l.flatMap f)
    rw [List.flatMap_cons]
    generalize hw : f a ++ l.flatMap f = w at e ⊢
    cases w with
    | nil => exact absurd (List.append_eq_nil_iff.1 hw).1 h3
    | cons b w => rw [untilEnd, e, Option.bind_some, ih h2 h4 fuel (by omega)]; rfl

/-! ### Bits -/

theorem toBits_eq (l : List Bool) (k : ℕ) :
    toBits (l.length + k) (ofBits l) = l ++ List.replicate k false := by
  induction l with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.length_nil, Nat.zero_add, List.nil_append, ofBits] at ih ⊢
      rw [toBits, List.replicate_succ, Nat.zero_div, ih]; rfl
  | cons a l ih =>
    rw [List.length_cons, Nat.add_right_comm, ofBits, toBits]
    have h1 : (a.toNat + 2 * ofBits l) / 2 = ofBits l := by cases a <;> simp; omega
    have h2 : ((a.toNat + 2 * ofBits l) % 2 == 1) = a := by cases a <;> simp
    rw [h1, h2, ih, List.cons_append]

end Geodesy.MapLibre
