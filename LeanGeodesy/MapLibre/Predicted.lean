import LeanGeodesy.MapLibre.Stream
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Predicted vertices of MapLibre tiles, version 2

Version 2 guesses each vertex from the vertices before it and stores the difference in a Rice code, whose
parameters depend on the class of the vertex.  A vertex may instead be a copy of an earlier one, or the end of
a line part may name a vertex of an earlier line part.

* `readCode_code`: a Rice codeword gives its number back, for every parameter, with the escape for large ones.
* `restore_residuals`: the guesses and the differences give the vertices back.
* `readPredicted_of`: **the payload gives the vertices back**, whatever guesses, parameters, copies and
  references were chosen, and with or without padding at the start of each run.
* `exists_predicted`: every list of vertices can be stored, with every choice of guesses and parameters.

A vertex has three coordinates here.  For a layer without heights the third is zero and has no codeword.
-/

namespace Geodesy.MapLibre

open Elevation (writeVarint)

/-! ### Rice codes -/

theorem ofBits_toBits (k v : ℕ) : ofBits (toBits k v) = v % 2 ^ k := by
  induction k generalizing v with
  | zero => simp [toBits, ofBits, Nat.mod_one]
  | succ k ih =>
    rw [toBits, ofBits, ih, pow_succ', Nat.mod_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem length_toBits (k v : ℕ) : (toBits k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [toBits, List.length_cons, ih]

/-- Take `k` bits as a number, the lowest first. -/
def takeBits (k : ℕ) (l : List Bool) : Option (ℕ × List Bool) := (takeN k l).map fun r => (ofBits r.1, r.2)

theorem takeBits_toBits {k v : ℕ} (h : v < 2 ^ k) (l : List Bool) :
    takeBits k (toBits k v ++ l) = some (v, l) := by
  have := takeN_append (toBits k v) l
  rw [length_toBits] at this
  rw [takeBits, this, Option.map_some, ofBits_toBits, Nat.mod_eq_of_lt h]

/-- **The codeword of a number**: the high part in unary and the low `k` bits, or sixteen zeros, a width and the
excess in that width. -/
def code (k v : ℕ) : List Bool :=
  if v / 2 ^ k < 16 then List.replicate (v / 2 ^ k) false ++ true :: toBits k (v % 2 ^ k)
  else List.replicate 16 false ++ (toBits 6 (v - 16 * 2 ^ k).size ++
    toBits (v - 16 * 2 ^ k).size (v - 16 * 2 ^ k))

/-- Count zeros, at most `n`; whether a one ended them. -/
def zeros : ℕ → List Bool → Option (ℕ × Bool × List Bool)
  | 0, l => some (0, false, l)
  | _ + 1, [] => none
  | _ + 1, true :: l => some (0, true, l)
  | n + 1, false :: l => (zeros n l).map fun r => (r.1 + 1, r.2)

/-- Read a codeword.  Numbers have at most 32 bits. -/
def readCode (k : ℕ) (l : List Bool) : Option (ℕ × List Bool) :=
  (zeros 16 l).bind fun r => (if r.2.1 then (takeBits k r.2.2).map fun s => (r.1 * 2 ^ k + s.1, s.2)
    else (takeBits 6 r.2.2).bind fun s => if s.1 ≤ 32 then
      (takeBits s.1 s.2).map fun t => (16 * 2 ^ k + t.1, t.2) else none).bind fun s =>
        if s.1 < 2 ^ 32 then some s else none

theorem zeros_one {q n : ℕ} (h : q < n) (l : List Bool) :
    zeros n (List.replicate q false ++ true :: l) = some (q, true, l) := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    cases q with
    | zero => rfl
    | succ q => rw [List.replicate_succ, List.cons_append, zeros, ih (by omega)]; rfl

theorem zeros_all (n : ℕ) (l : List Bool) : zeros n (List.replicate n false ++ l) = some (n, false, l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, zeros, ih]; rfl

/-- **A codeword gives its number back.** -/
theorem readCode_code (k : ℕ) {v : ℕ} (hv : v < 2 ^ 32) (l : List Bool) :
    readCode k (code k v ++ l) = some (v, l) := by
  have hp : 0 < 2 ^ k := by positivity
  rw [readCode, code]
  split
  · rename_i h
    rw [List.append_assoc, List.cons_append, zeros_one h, Option.bind_some]
    dsimp only
    rw [ite_eq_left rfl, takeBits_toBits (Nat.mod_lt _ hp), Option.map_some, Option.bind_some]
    dsimp only
    rw [Nat.div_add_mod', ite_eq_left hv]
  · rename_i h
    have h1 : 16 * 2 ^ k ≤ v := (Nat.le_div_iff_mul_le hp).1 (not_lt.1 h)
    have h2 : (v - 16 * 2 ^ k).size ≤ 32 := Nat.size_le.2 (by omega)
    rw [List.append_assoc, zeros_all, Option.bind_some]
    dsimp only
    rw [ite_eq_right (by decide), List.append_assoc, takeBits_toBits (by omega), Option.bind_some]
    dsimp only
    rw [ite_eq_left h2, takeBits_toBits (Nat.lt_size_self _), Option.map_some, Option.bind_some]
    dsimp only
    rw [Nat.add_sub_cancel' h1, ite_eq_left hv]

/-! ### Runs and guesses -/

/-- Three coordinates. -/
abbrev Place := BitVec 32 × BitVec 32 × BitVec 32

/-- What the topology says of the vertices: some points of one shape, a ring, or a part of a line. -/
inductive Piece
  | points (n : ℕ)
  | ring (n : ℕ)
  | line (n : ℕ)

/-- The guess for a vertex. -/
inductive Guess
  | origin
  | place (s : ℕ)
  | previous
  | extend
  | corner

/-- What is known of a vertex before the payload is read: its class, its guess, whether a run or a shape of
points starts here, and among how many vertices of earlier line parts it may be. -/
structure Step where
  kind : ℕ
  guess : Guess
  first : Bool
  slots : ℕ

/-- The choices for the whole stream. -/
structure Header where
  start : Bool
  line : ℕ
  copies : Bool
  references : Bool
  aligned : Bool

/-- The six bits of the header. -/
def Header.code (h : Header) : ℕ :=
  h.start.toNat + 2 * h.line + 8 * h.copies.toNat + 16 * h.references.toNat + 32 * h.aligned.toNat

/-- Read them. -/
def Header.ofCode (n : ℕ) : Option Header :=
  if n / 2 % 4 = 3 ∨ 64 ≤ n then none else
    some ⟨n % 2 == 1, n / 2 % 4, n / 8 % 2 == 1, n / 16 % 2 == 1, n / 32 % 2 == 1⟩

theorem Header.ofCode_code {h : Header} (hl : h.line < 3) : Header.ofCode h.code = some h := by
  obtain ⟨a, l, c, r, g⟩ := h
  dsimp only at hl
  interval_cases l <;> cases a <;> cases c <;> cases r <;> cases g <;> rfl

/-- The guess for the first vertex of a run. -/
def Header.startGuess (h : Header) (run : Option ℕ) : Guess :=
  if h.start then run.elim .origin .place else .previous

/-- The guess for a vertex of a line part of `n` vertices, from the third on. -/
def Header.lineGuess (h : Header) (n : ℕ) : Guess :=
  if h.line = 2 ∨ h.line = 1 ∧ 6 ≤ n then .extend else .previous

/-- The steps of one piece; `run` is where the run before started, `slots` counts vertices of line parts. -/
def Piece.steps (h : Header) (run : Option ℕ) (slots : ℕ) : Piece → List Step
  | .points n => (List.range n).map fun k => ⟨1, .previous, k == 0, 0⟩
  | .ring n => (List.range n).map fun k =>
      if k = 0 then ⟨0, h.startGuess run, true, 0⟩
      else if k = 3 ∧ n = 4 then ⟨3, .corner, false, 0⟩ else ⟨2, .previous, false, 0⟩
  | .line n => (List.range n).map fun k =>
      if k = 0 then ⟨0, h.startGuess run, true, slots⟩
      else ⟨if k = 1 then 4 else 5, if k = 1 then .previous else h.lineGuess n, false,
        if k + 1 = n then slots else 0⟩

/-- The steps of all pieces, from vertex `i` on. -/
def stepsFrom (h : Header) : ℕ → Option ℕ → ℕ → List Piece → List Step
  | _, _, _, [] => []
  | i, run, slots, .points n :: ps => (Piece.points n).steps h run slots ++ stepsFrom h (i + n) run slots ps
  | i, run, slots, .ring n :: ps => (Piece.ring n).steps h run slots ++
      stepsFrom h (i + n) (if n = 0 then run else some i) slots ps
  | i, run, slots, .line n :: ps => (Piece.line n).steps h run slots ++
      stepsFrom h (i + n) (if n = 0 then run else some i) (slots + n) ps

/-- The vertices of line parts, in order. -/
def lineVertices : ℕ → List Piece → List ℕ
  | _, [] => []
  | i, .points n :: ps => lineVertices (i + n) ps
  | i, .ring n :: ps => lineVertices (i + n) ps
  | i, .line n :: ps => List.range' i n ++ lineVertices (i + n) ps

/-- The ring that a vertex is in: its first vertex and how many it has. -/
def ringAt (s : ℕ) : ℕ → List Piece → Option (ℕ × ℕ)
  | _, [] => none
  | i, .points n :: ps => ringAt s (i + n) ps
  | i, .line n :: ps => ringAt s (i + n) ps
  | i, .ring n :: ps => if i ≤ s ∧ s < i + n then some (i, n) else ringAt s (i + n) ps

/-- The vertex with the number `s`, where `rev` holds the `i` vertices before, the latest first. -/
def pick (i : ℕ) (rev : List Place) (s : ℕ) : Option Place := if s < i then rev[i - 1 - s]? else none

/-- The guess, with the origin for a vertex that does not exist. -/
def Guess.value (i : ℕ) (rev : List Place) : Guess → Place
  | .origin => 0
  | .place s => (pick i rev s).getD 0
  | .previous => rev.getD 0 0
  | .extend => rev.getD 0 0 + rev.getD 0 0 - rev.getD 1 0
  | .corner => rev.getD 2 0 + rev.getD 0 0 - rev.getD 1 0

/-! ### Differences -/

/-- The differences from the guesses; nothing for a vertex that is shared. -/
def residuals : ℕ → List Place → List (Step × Option ℕ) → List Place → List Place
  | i, rev, (_, some _) :: l, v :: vs => 0 :: residuals (i + 1) (v :: rev) l vs
  | i, rev, (t, none) :: l, v :: vs => (v - t.guess.value i rev) :: residuals (i + 1) (v :: rev) l vs
  | _, _, _, _ => []

/-- Each shared vertex is where its source is, and there are as many vertices as steps. -/
def Shares : ℕ → List Place → List (Step × Option ℕ) → List Place → Prop
  | _, _, [], [] => True
  | i, rev, (_, some s) :: l, v :: vs => pick i rev s = some v ∧ Shares (i + 1) (v :: rev) l vs
  | i, rev, (_, none) :: l, v :: vs => Shares (i + 1) (v :: rev) l vs
  | _, _, _, _ => False

/-- The vertices from the differences. -/
def restore : ℕ → List Place → List (Step × Option ℕ) → List Place → Option (List Place)
  | i, rev, (_, some s) :: l, _ :: rs => (pick i rev s).bind fun v => (restore (i + 1) (v :: rev) l rs).map
      (v :: ·)
  | i, rev, (t, none) :: l, r :: rs =>
    let v := t.guess.value i rev + r
    (restore (i + 1) (v :: rev) l rs).map (v :: ·)
  | _, _, [], [] => some []
  | _, _, _, _ => none

/-- **The guesses and the differences give the vertices back.** -/
theorem restore_residuals {i : ℕ} {rev : List Place} {l : List (Step × Option ℕ)} {vs : List Place}
    (h : Shares i rev l vs) : restore i rev l (residuals i rev l vs) = some vs := by
  induction l generalizing i rev vs with
  | nil => cases vs <;> simp_all [Shares, residuals, restore]
  | cons a l ih =>
    obtain ⟨t, _ | s⟩ := a <;> cases vs with
    | nil => simp [Shares] at h
    | cons v vs =>
      first
      | rw [Shares] at h
        rw [residuals, restore, add_sub_cancel, ih h]; rfl
      | rw [Shares] at h
        rw [residuals, restore, h.1, Option.bind_some, ih h.2]; rfl

/-! ### The bits -/

/-- The parameters of a class.  With `flat` the third coordinate has no codewords. -/
structure Rice where
  x : ℕ
  y : ℕ
  z : ℕ
  flat : Bool
deriving Inhabited

/-- The codewords of a difference. -/
def Rice.bits (p : Rice) (r : Place) : List Bool :=
  code p.x (zigzag r.1).toNat ++ (code p.y (zigzag r.2.1).toNat ++
    if p.flat then [] else code p.z (zigzag r.2.2).toNat)

/-- Read a coordinate. -/
def readPart (k : ℕ) (l : List Bool) : Option (BitVec 32 × List Bool) :=
  (readCode k l).map fun r => (unzigzag (BitVec.ofNat 32 r.1), r.2)

theorem readPart_code (k : ℕ) (x : BitVec 32) (l : List Bool) :
    readPart k (code k (zigzag x).toNat ++ l) = some (x, l) := by
  rw [readPart, readCode_code k (zigzag x).isLt, Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    unzigzag_zigzag]

/-- Read the codewords of a difference. -/
def Rice.read (p : Rice) (l : List Bool) : Option (Place × List Bool) :=
  (readPart p.x l).bind fun a => (readPart p.y a.2).bind fun b =>
    if p.flat then some ((a.1, b.1, 0), b.2) else (readPart p.z b.2).map fun c => ((a.1, b.1, c.1), c.2)

theorem Rice.read_bits {p : Rice} {r : Place} (h : p.flat = true → r.2.2 = 0) (l : List Bool) :
    p.read (p.bits r ++ l) = some (r, l) := by
  obtain ⟨x, y, z⟩ := r
  rw [Rice.read, Rice.bits, List.append_assoc, readPart_code, Option.bind_some]
  dsimp only
  rw [List.append_assoc, readPart_code, Option.bind_some]
  dsimp only at h ⊢
  cases hf : p.flat
  · simp only [Bool.false_eq_true, ↓reduceIte, readPart_code, Option.map_some]
  · simp [h hf]

/-- Zeros up to the next whole byte. -/
def padding (pos : ℕ) : List Bool := List.replicate ((8 - pos % 8) % 8) false

/-- The bits of all differences, from the bit `pos` on, and zeros to fill the last byte. -/
def layBits (aligned : Bool) (ps : ℕ → Rice) : ℕ → List (Step × Option ℕ) → List Place → List Bool
  | pos, (t, s) :: l, r :: rs =>
    let w := (if aligned && t.first then padding pos else []) ++ if s.isSome then [] else (ps t.kind).bits r
    w ++ layBits aligned ps (pos + w.length) l rs
  | pos, _, _ => padding pos

/-- Skip zeros to the next whole byte.  The bits end with a whole byte. -/
def align (l : List Bool) : Option (List Bool) :=
  if (l.take (l.length % 8)).any id then none else some (l.drop (l.length % 8))

/-- Read the bits: a difference for each vertex that is not shared, and then only padding. -/
def readBits (aligned : Bool) (ps : ℕ → Rice) : List (Step × Option ℕ) → List Bool → Option (List Place)
  | [], l => if l.length < 8 ∧ l.any id = false then some [] else none
  | (t, s) :: l, bs => (if aligned && t.first then align bs else some bs).bind fun bs =>
      if s.isSome then (readBits aligned ps l bs).map (0 :: ·)
      else ((ps t.kind).read bs).bind fun r => (readBits aligned ps l r.2).map (r.1 :: ·)

theorem length_padding (pos : ℕ) : (padding pos).length = (8 - pos % 8) % 8 := List.length_replicate

theorem any_padding (pos : ℕ) : (padding pos).any id = false := by simp [padding]

theorem length_layBits (aligned : Bool) (ps : ℕ → Rice) (pos : ℕ) (l : List (Step × Option ℕ))
    (rs : List Place) : (pos + (layBits aligned ps pos l rs).length) % 8 = 0 := by
  induction l generalizing pos rs with
  | nil =>
    rw [layBits, length_padding]
    · omega
    · simp
  | cons a l ih =>
    cases rs with
    | nil =>
      rw [layBits, length_padding]
      · omega
      · simp
    | cons r rs => rw [layBits, List.length_append, ← Nat.add_assoc]; exact ih _ _

theorem align_padding {pos : ℕ} {l : List Bool} (h : (pos + (padding pos).length + l.length) % 8 = 0) :
    align (padding pos ++ l) = some l := by
  have h1 : (padding pos ++ l).length % 8 = (padding pos).length := by
    rw [List.length_append]; rw [length_padding] at h ⊢; omega
  rw [align, h1, List.take_left' rfl, List.drop_left' rfl, any_padding]; rfl

/-- What is asked of the differences: none for a shared vertex, and a zero where there is no codeword. -/
def Flat (ps : ℕ → Rice) : List (Step × Option ℕ) → List Place → Prop
  | [], [] => True
  | (t, s) :: l, r :: rs => (if s.isSome then r = 0 else (ps t.kind).flat = true → r.2.2 = 0) ∧ Flat ps l rs
  | _, _ => False

theorem readBits_layBits {aligned : Bool} {ps : ℕ → Rice} {l : List (Step × Option ℕ)} {rs : List Place}
    (h : Flat ps l rs) (pos : ℕ) : readBits aligned ps l (layBits aligned ps pos l rs) = some rs := by
  induction l generalizing pos rs with
  | nil =>
    cases rs with
    | nil =>
      rw [layBits, readBits, ite_eq_left ⟨by rw [length_padding]; omega, any_padding pos⟩]
      simp
    | cons r rs => simp [Flat] at h
  | cons a l ih =>
    obtain ⟨t, s⟩ := a
    cases rs with
    | nil => simp [Flat] at h
    | cons r rs =>
      rw [Flat] at h
      obtain ⟨h1, h2⟩ := h
      rw [layBits, readBits]
      set p := (if aligned && t.first then padding pos else []) with hp
      set c := (if s.isSome then [] else (ps t.kind).bits r) with hc
      set q := pos + (p ++ c).length with hq
      have h3 := length_layBits aligned ps q l rs
      have h4 : (if aligned && t.first then align (p ++ c ++ layBits aligned ps q l rs)
          else some (p ++ c ++ layBits aligned ps q l rs)) = some (c ++ layBits aligned ps q l rs) := by
        cases hb : aligned && t.first
        · simp [hp, hb]
        · rw [ite_eq_left rfl, hp, hb, ite_eq_left rfl, List.append_assoc]
          refine align_padding ?_
          have h5 : q = pos + (padding pos).length + c.length := by
            rw [hq, hp, hb, ite_eq_left rfl, List.length_append]; omega
          rw [List.length_append]; omega
      rw [h4, Option.bind_some]
      cases s with
      | some s =>
        simp only [Option.isSome_some, ↓reduceIte] at h1 hc ⊢
        rw [hc, List.nil_append, ih h2, h1]; rfl
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 hc ⊢
        rw [hc, Rice.read_bits h1, Option.bind_some, ih h2]; rfl

/-! ### Copies -/

/-- A copy: how many vertices to pass, how far back the source is, whether to step backwards, and how many
vertices follow the first. -/
structure Copy where
  gap : ℕ
  back : ℕ
  reverse : Bool
  more : ℕ

/-- Its three numbers. -/
def Copy.bytes (c : Copy) : List ℕ :=
  writeVarint c.gap ++ (writeVarint (2 * c.back + c.reverse.toNat) ++ writeVarint c.more)

/-- Read them. -/
def readCopy : Reader Copy := andThen readNum fun g => andThen readNum fun s => andThen readNum fun m =>
  give ⟨g, s / 2, s % 2 == 1, m⟩

theorem gives_copy (c : Copy) : Gives readCopy c.bytes c := by
  refine (gives_num _).andThen ((gives_num _).andThen ((gives_num _).last ?_))
  have h1 : (2 * c.back + c.reverse.toNat) / 2 = c.back := by cases c.reverse <;> simp; omega
  have h2 : ((2 * c.back + c.reverse.toNat) % 2 == 1) = c.reverse := by cases c.reverse <;> simp
  rw [h1, h2]; exact gives_give _

/-- The source after `s`: round a ring, or the next number. -/
def nextSource (ring : Option (ℕ × ℕ)) (reverse : Bool) (s : ℕ) : Option ℕ :=
  match ring with
  | some (a, n) => some (if reverse then (if s = a then a + n - 1 else s - 1)
      else if s + 1 = a + n then a else s + 1)
  | none => if reverse then (if s = 0 then none else some (s - 1)) else some (s + 1)

/-- The sources of the vertices from `i` on; each must come before the vertex. -/
def sourcesOf (ring : Option (ℕ × ℕ)) (reverse : Bool) : ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, s, i => if s < i then some [s] else none
  | n + 1, s, i => if s < i then (nextSource ring reverse s).bind fun s' =>
      (sourcesOf ring reverse n s' (i + 1)).map (s :: ·) else none

/-- The source of each vertex from `i` on that is copied, up to the vertex `total`. -/
def copied (ps : List Piece) (total : ℕ) : ℕ → List Copy → Option (List (Option ℕ))
  | i, [] => some (List.replicate (total - i) none)
  | i, c :: cs =>
    let d := i + c.gap
    if c.back = 0 ∨ d < c.back ∨ total ≤ d + c.more ∨ c.more = 0 ∧ c.reverse then none else
      (sourcesOf (ringAt (d - c.back) 0 ps) c.reverse c.more (d - c.back) d).bind fun l =>
        (copied ps total (d + c.more + 1) cs).map fun r => List.replicate c.gap none ++ (l.map some ++ r)

/-! ### References -/

/-- Bits of a number with the highest first. -/
def highBits (k v : ℕ) : List Bool := (toBits k v).reverse

/-- The reference that is chosen at each vertex, if any: a flag where one is possible, and then an index. -/
def referenceBits : List (Step × Option ℕ) → List (Option ℕ) → List Bool
  | (t, none) :: l, c :: cs => (if t.slots = 0 then [] else match c with
      | none => [false]
      | some j => true :: highBits (Nat.clog 2 t.slots) j) ++ referenceBits l cs
  | (_, some _) :: l, _ :: cs => referenceBits l cs
  | _, _ => []

/-- A reference names a slot, and only where one is possible. -/
def ReferencesFit : List (Step × Option ℕ) → List (Option ℕ) → Prop
  | [], [] => True
  | (t, s) :: l, c :: cs => (∀ j ∈ c, s = none ∧ j < t.slots) ∧ ReferencesFit l cs
  | _, _ => False

/-- Read the references, and then only padding. -/
def readReferences : List (Step × Option ℕ) → List Bool → Option (List (Option ℕ))
  | [], bs => if bs.length < 8 ∧ bs.any id = false then some [] else none
  | (_, some _) :: l, bs => (readReferences l bs).map (none :: ·)
  | (t, none) :: l, bs => if t.slots = 0 then (readReferences l bs).map (none :: ·) else match bs with
      | [] => none
      | false :: bs => (readReferences l bs).map (none :: ·)
      | true :: bs => (takeN (Nat.clog 2 t.slots) bs).bind fun r =>
          let j := ofBits r.1.reverse
          if j < t.slots then (readReferences l r.2).map (some j :: ·) else none

theorem referenceBits_cons (t : Step) (l : List (Step × Option ℕ)) (c : Option ℕ) (cs : List (Option ℕ)) :
    referenceBits ((t, none) :: l) (c :: cs) = (if t.slots = 0 then [] else match c with
      | none => [false]
      | some j => true :: highBits (Nat.clog 2 t.slots) j) ++ referenceBits l cs := by
  cases c <;> rfl

theorem readReferences_of {l : List (Step × Option ℕ)} {cs : List (Option ℕ)} (h : ReferencesFit l cs) {k : ℕ}
    (hk : k < 8) : readReferences l (referenceBits l cs ++ List.replicate k false) = some cs := by
  induction l generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [referenceBits, readReferences, hk]
    | cons c cs => simp [ReferencesFit] at h
  | cons a l ih =>
    obtain ⟨t, s⟩ := a
    cases cs with
    | nil => simp [ReferencesFit] at h
    | cons c cs =>
      rw [ReferencesFit] at h
      obtain ⟨h1, h2⟩ := h
      cases s with
      | some s =>
        cases c with
        | some j => simp at h1
        | none => rw [referenceBits, readReferences, ih h2]; rfl
      | none =>
        rw [referenceBits_cons, readReferences.eq_def]
        dsimp only
        by_cases h0 : t.slots = 0
        · cases c with
          | some j => have := (h1 j rfl).2; omega
          | none => rw [ite_eq_left h0, ite_eq_left h0, List.nil_append, ih h2]; rfl
        · rw [ite_eq_right h0, ite_eq_right h0]
          cases c with
          | none => simp only [List.cons_append, List.nil_append]; rw [ih h2]; rfl
          | some j =>
            have h3 := (h1 j rfl).2
            have h4 := takeN_append (highBits (Nat.clog 2 t.slots) j)
              (referenceBits l cs ++ List.replicate k false)
            rw [highBits, List.length_reverse, length_toBits] at h4
            simp only [List.cons_append, highBits, List.append_assoc]
            rw [h4, Option.bind_some]
            dsimp only
            rw [List.reverse_reverse, ofBits_toBits,
              Nat.mod_eq_of_lt (h3.trans_le (Nat.le_pow_clog (by decide) _)), ite_eq_left h3, ih h2]; rfl

/-! ### The payload -/

/-- The six classes. -/
def classes : List ℕ := [0, 1, 2, 3, 4, 5]

/-- How many vertices of a class there are. -/
def countOf (l : List Step) (c : ℕ) : ℕ := l.countP fun t => t.kind == c

/-- How many of them are shared. -/
def sharedOf (l : List (Step × Option ℕ)) (c : ℕ) : ℕ := l.countP fun t => t.1.kind == c && t.2.isSome

/-- The classes with a vertex. -/
def usedClasses (l : List Step) : List ℕ := classes.filter fun c => 0 < countOf l c

/-- The classes with a difference, when the numbers of shared vertices are `ns`. -/
def codedClasses (l : List Step) (ns : List ℕ) : List ℕ :=
  (((usedClasses l).zip ns).filter fun c => c.2 < countOf l c.1).map Prod.fst

/-- The parameters of a class, from a list for some classes. -/
def paramsOf (cs : List ℕ) (ps : List Rice) (c : ℕ) : Rice := ((cs.zip ps).lookup c).getD default

/-- One byte, or two when there are heights. -/
def Rice.bytes (heights : Bool) (p : Rice) : List ℕ :=
  (p.x + 16 * p.y) :: if heights then [p.z + 16 * p.flat.toNat] else []

/-- Parameters are below 16, and a class without codewords has zero. -/
def Rice.Good (heights : Bool) (p : Rice) : Prop :=
  p.x < 16 ∧ p.y < 16 ∧ p.z < 16 ∧ (p.flat = true → p.z = 0) ∧ (heights = false → p.flat = true)

/-- Read them. -/
def readRice (heights : Bool) : Reader Rice := andThen byte fun a =>
  if heights then andThen byte fun b => check (if b < 16 then some ⟨a % 16, a / 16, b, false⟩ else
    if b = 16 then some ⟨a % 16, a / 16, 0, true⟩ else none)
  else give ⟨a % 16, a / 16, 0, true⟩

theorem gives_rice {heights : Bool} {p : Rice} (h : p.Good heights) :
    Gives (readRice heights) (p.bytes heights) p := by
  obtain ⟨x, y, z, f⟩ := p
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  have e1 : (x + 16 * y) % 16 = x := by omega
  have e2 : (x + 16 * y) / 16 = y := by omega
  intro m
  cases heights
  · obtain rfl := h5 rfl
    obtain rfl := h4 rfl
    simp [readRice, Rice.bytes, andThen, byte, give, e1, e2]
  · cases f
    · simp [readRice, Rice.bytes, andThen, byte, check, e1, e2, h3]
    · obtain rfl := h4 rfl
      simp [readRice, Rice.bytes, andThen, byte, check, e1, e2]

/-- A reference as a vertex. -/
def sourceOf (lines : List ℕ) (s : Option ℕ) (c : Option ℕ) : Option ℕ :=
  match c with
  | some j => some (lines.getD j 0)
  | none => s

/-- **The payload stores these vertices**, with some copies, references and parameters. -/
def IsPredicted (h : Header) (heights : Bool) (ps : List Piece) (vs : List Place) (w : List ℕ) : Prop :=
  let steps := stepsFrom h 0 none 0 ps
  ∃ (cs : List Copy) (from₁ refs : List (Option ℕ)) (rice : List Rice) (bits last : List ℕ) (k : ℕ),
    (h.copies = false → cs = []) ∧ copied ps steps.length 0 cs = some from₁ ∧
    from₁.length = steps.length ∧ ReferencesFit (steps.zip from₁) refs ∧
    (h.references = false → refs = List.replicate steps.length none ∧ last = []) ∧
    (h.references = true → k < 8 ∧
      last.flatMap (highBits 8) = referenceBits (steps.zip from₁) refs ++ List.replicate k false) ∧
    let from₂ := from₁.zipWith (sourceOf (lineVertices 0 ps)) refs
    let ns := (usedClasses steps).map (sharedOf (steps.zip from₂))
    let coded := codedClasses steps ns
    let rs := residuals 0 [] (steps.zip from₂) vs
    Shares 0 [] (steps.zip from₂) vs ∧ rice.length = coded.length ∧ (∀ p ∈ rice, p.Good heights) ∧
    Flat (paramsOf coded rice) (steps.zip from₂) rs ∧
    bits.flatMap (toBits 8) = layBits h.aligned (paramsOf coded rice) 0 (steps.zip from₂) rs ∧
    w = (if h.copies || h.references then ns.flatMap writeVarint else []) ++
      ((if h.copies && h.references then writeVarint (cs.flatMap Copy.bytes).length else []) ++
        (rice.flatMap (Rice.bytes heights) ++
          ((if h.copies || h.references then writeVarint bits.length else []) ++
            (bits ++ (cs.flatMap Copy.bytes ++ last)))))

/-- **Read the vertices of a payload.** -/
def readPredicted (h : Header) (heights : Bool) (ps : List Piece) (w : List ℕ) : Option (List Place) :=
  let steps := stepsFrom h 0 none 0 ps
  let used := usedClasses steps
  (((if h.copies || h.references then times readNum used.length else give (used.map fun _ => 0)) w).bind
    fun a => ((if h.copies && h.references then readNum else give 0) a.2).bind
    fun b => (times (readRice heights) (codedClasses steps a.1).length b.2).bind
    fun c => ((if h.copies || h.references then andThen readNum takeN else fun l => some (l, [])) c.2).bind
    fun d => ((if h.copies then (if h.references then takeN b.1 else fun l => some (l, [])) else give [])
        d.2).bind
    fun e => (untilEnd readCopy e.1.length e.1).bind
    fun cs => (copied ps steps.length 0 cs).bind
    fun from₁ => (if h.references then readReferences (steps.zip from₁) (e.2.flatMap (highBits 8)) else
      if e.2 = [] then some (List.replicate steps.length none) else none).bind
    fun refs =>
      let l := steps.zip (from₁.zipWith (sourceOf (lineVertices 0 ps)) refs)
      if a.1 = used.map (sharedOf l) then
        (readBits h.aligned (paramsOf (codedClasses steps a.1) c.1) l (d.1.flatMap (toBits 8))).bind
          (restore 0 [] l)
      else none)

theorem Copy.bytes_ne_nil (c : Copy) : c.bytes ≠ [] := fun h => by
  have h1 := (List.append_eq_nil_iff.1 h).1
  have h2 := (strict_writeVarint c.gap).1
  rw [h1] at h2; exact h2

theorem sharedOf_none (l : List Step) (c : ℕ) (n : ℕ) :
    sharedOf (l.zip (List.replicate n none)) c = 0 := by
  rw [sharedOf, List.countP_eq_zero]
  rintro ⟨t, s⟩ hs
  obtain rfl := List.eq_of_mem_replicate (List.of_mem_zip hs).2
  simp

theorem Gives.run {α β : Type*} {r : Reader α} {w : List ℕ} {a : α} (h : Gives r w a) (v : List ℕ)
    (f : α × List ℕ → Option β) : (r (w ++ v)).bind f = f (a, v) := by rw [h, Option.bind_some]

/-- **The payload gives the vertices back.** -/
theorem readPredicted_of {h : Header} {heights : Bool} {ps : List Piece} {vs : List Place} {w : List ℕ}
    (H : IsPredicted h heights ps vs w) : readPredicted h heights ps w = some vs := by
  rw [IsPredicted] at H
  dsimp only at H
  rw [readPredicted]
  dsimp only
  set steps := stepsFrom h 0 none 0 ps with hsteps
  obtain ⟨cs, from₁, refs, rice, bits, last, k, h1, h2, h3, h4, h5, h6, H⟩ := H
  set l := steps.zip (from₁.zipWith (sourceOf (lineVertices 0 ps)) refs) with hl
  set ns := (usedClasses steps).map (sharedOf l) with hns
  obtain ⟨h7, h8, h9, h10, h11, rfl⟩ := H
  have g1 : Gives (if h.copies || h.references then times readNum (usedClasses steps).length else
      give ((usedClasses steps).map fun _ => 0))
      (if h.copies || h.references then ns.flatMap writeVarint else []) ns := by
    cases hs : h.copies || h.references
    · obtain ⟨hc, hr⟩ := Bool.or_eq_false_iff.1 hs
      have : ns = (usedClasses steps).map fun _ => 0 := by
        rw [hns]
        refine List.map_congr_left fun c _ => ?_
        have e1 : from₁ = List.replicate steps.length none := by
          rw [h1 hc] at h2; exact (Option.some.inj h2).symm
        rw [hl, (h5 hr).1, e1, List.zipWith_replicate]
        exact sharedOf_none _ _ _
      rw [this]; exact gives_give _
    · have := gives_times (r := readNum) (f := writeVarint) (l := ns) fun a _ => gives_num a
      rw [hns, List.length_map] at this; exact this
  have g2 : Gives (if h.copies && h.references then readNum else give 0)
      (if h.copies && h.references then writeVarint (cs.flatMap Copy.bytes).length else [])
      (if h.copies && h.references then (cs.flatMap Copy.bytes).length else 0) := by
    cases h.copies && h.references
    · exact gives_give _
    · exact gives_num _
  have g3 := gives_times (r := readRice heights) (f := Rice.bytes heights) (l := rice)
    fun p hp => gives_rice (h9 p hp)
  rw [h8] at g3
  rw [g1.run, g2.run, g3.run]
  dsimp only
  have g4 : (if h.copies || h.references then andThen readNum takeN else fun l => some (l, []))
      ((if h.copies || h.references then writeVarint bits.length else []) ++
        (bits ++ (cs.flatMap Copy.bytes ++ last))) = some (bits, cs.flatMap Copy.bytes ++ last) := by
    cases hs : h.copies || h.references
    · obtain ⟨hc, hr⟩ := Bool.or_eq_false_iff.1 hs
      simp [h1 hc, (h5 hr).2]
    · have := ((gives_num bits.length).andThen (f := takeN) (gives_takeN bits)) (cs.flatMap Copy.bytes ++ last)
      rw [List.append_assoc] at this; exact this
  rw [g4, Option.bind_some]
  dsimp only
  have g5 : (if h.copies then (if h.references then
      takeN (if h.copies && h.references then (cs.flatMap Copy.bytes).length else 0) else fun l => some (l, []))
        else give []) (cs.flatMap Copy.bytes ++ last) = some (cs.flatMap Copy.bytes, last) := by
    cases hc : h.copies
    · simp [h1 hc, give]
    · cases hr : h.references
      · simp [(h5 hr).2]
      · exact takeN_append _ _
  rw [g5, Option.bind_some]
  dsimp only
  rw [untilEnd_flatMap cs (fun c _ => gives_copy c) (fun c _ => c.bytes_ne_nil) _ le_rfl, Option.bind_some, h2,
    Option.bind_some]
  have g6 : (if h.references then readReferences (steps.zip from₁) (last.flatMap (highBits 8)) else
      if last = [] then some (List.replicate steps.length none) else none) = some refs := by
    cases hr : h.references
    · obtain ⟨e1, e2⟩ := h5 hr
      simp [e1, e2]
    · obtain ⟨e1, e2⟩ := h6 hr
      rw [ite_eq_left rfl, e2, readReferences_of h4 e1]
  rw [g6, Option.bind_some, ← hl, ite_eq_left hns, h11, readBits_layBits h10, Option.bind_some,
    restore_residuals h7]

/-! ### Every list can be stored -/

theorem paramsOf_mem (cs : List ℕ) (ps : List Rice) (c : ℕ) : paramsOf cs ps c = default ∨ paramsOf cs ps c
    ∈ ps := by
  induction cs generalizing ps with
  | nil => exact Or.inl rfl
  | cons a cs ih =>
    cases ps with
    | nil => exact Or.inl rfl
    | cons p ps =>
      rw [paramsOf, List.zip_cons_cons, List.lookup_cons]
      cases c == a
      · exact (ih ps).imp id fun h => List.mem_cons_of_mem _ h
      · exact Or.inr List.mem_cons_self

theorem shares_none (l : List Step) (vs : List Place) (h : vs.length = l.length) (i : ℕ) (rev : List Place) :
    Shares i rev (l.zip (List.replicate l.length none)) vs := by
  induction l generalizing vs i rev with
  | nil => obtain rfl := List.eq_nil_of_length_eq_zero h; exact trivial
  | cons t l ih =>
    cases vs with
    | nil => simp at h
    | cons v vs => exact ih vs (by simpa using h) _ _

theorem Guess.value_flat {rev : List Place} (h : ∀ v ∈ rev, v.2.2 = 0) (i : ℕ) (g : Guess) :
    (g.value i rev).2.2 = 0 := by
  have h1 : ∀ n, (rev.getD n 0).2.2 = 0 := fun n => by
    rw [List.getD_eq_getElem?_getD]
    cases h2 : rev[n]? with
    | none => rfl
    | some v => exact h v (List.mem_of_getElem? h2)
  cases g with
  | origin => rfl
  | place s =>
    rw [Guess.value, pick]
    split
    · rw [← List.getD_eq_getElem?_getD]; exact h1 _
    · rfl
  | previous => exact h1 0
  | extend => simp only [Guess.value, Prod.snd_sub, Prod.snd_add, h1]; rfl
  | corner => simp only [Guess.value, Prod.snd_sub, Prod.snd_add, h1]; rfl

theorem flat_none (params : ℕ → Rice) (l : List Step) (vs : List Place) (h : vs.length = l.length)
    (h1 : (∀ c, (params c).flat = false) ∨ ∀ v ∈ vs, v.2.2 = 0) (i : ℕ) (rev : List Place)
    (h2 : (∀ c, (params c).flat = false) ∨ ∀ v ∈ rev, v.2.2 = 0) :
    Flat params (l.zip (List.replicate l.length none))
      (residuals i rev (l.zip (List.replicate l.length none)) vs) := by
  induction l generalizing vs i rev with
  | nil => obtain rfl := List.eq_nil_of_length_eq_zero h; exact trivial
  | cons t l ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      refine ⟨?_, ih vs (by simpa using h) (h1.imp id fun h1 => (List.forall_mem_cons.1 h1).2) _ _ ?_⟩
      · rw [ite_eq_right (by simp)]
        intro h3
        rcases h1 with h1 | h1
        · rw [h1] at h3; simp at h3
        · rcases h2 with h2 | h2
          · rw [h2] at h3; simp at h3
          · rw [Prod.snd_sub, Prod.snd_sub, h1 v List.mem_cons_self, Guess.value_flat h2]; rfl
      · rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact h2.imp id fun h2 => List.forall_mem_cons.2 ⟨h1 v List.mem_cons_self, h2⟩

theorem unpack_pack_whole {l : List Bool} (h : l.length % 8 = 0) : (pack l).flatMap (toBits 8) = l := by
  obtain ⟨k, hk⟩ := unpack_pack l
  have h1 := congrArg List.length hk
  have h2 : ∀ bs : List ℕ, (bs.flatMap (toBits 8)).length = 8 * bs.length := fun bs => by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.flatMap_cons, List.length_append, length_toBits, ih, List.length_cons]; omega
  rw [h2, pack_length, List.length_append, List.length_replicate] at h1
  obtain rfl : k = 0 := by omega
  rw [hk, List.replicate_zero, List.append_nil]

/-- **Every list of vertices can be stored**, with every choice of guesses and of parameters below 16, and with or
without padding. -/
theorem exists_predicted (h : Header) (hc : h.copies = false) (hr : h.references = false) (heights : Bool)
    (ps : List Piece) (vs : List Place) (hv : vs.length = (stepsFrom h 0 none 0 ps).length)
    (hz : heights = false → ∀ v ∈ vs, v.2.2 = 0) (k : ℕ → ℕ × ℕ × ℕ)
    (hk : ∀ c, (k c).1 < 16 ∧ (k c).2.1 < 16 ∧ (k c).2.2 < 16) :
    ∃ w, IsPredicted h heights ps vs w := by
  set steps := stepsFrom h 0 none 0 ps with hsteps
  let none' : List (Option ℕ) := List.replicate steps.length none
  let rice (c : ℕ) : Rice := ⟨(k c).1, (k c).2.1, if heights then (k c).2.2 else 0, !heights⟩
  let coded := codedClasses steps ((usedClasses steps).map (sharedOf (steps.zip none')))
  have e : none'.zipWith (sourceOf (lineVertices 0 ps)) none' = none' := List.zipWith_replicate' ..
  have h1 : (∀ c, (paramsOf coded (coded.map rice) c).flat = false) ∨ ∀ v ∈ vs, v.2.2 = 0 := by
    cases heights
    · exact Or.inr (hz rfl)
    · refine Or.inl fun c => ?_
      rcases paramsOf_mem coded (coded.map rice) c with h | h
      · rw [h]; rfl
      · obtain ⟨d, -, h⟩ := List.mem_map.1 h
        rw [← h]; rfl
  let bits := pack (layBits h.aligned (paramsOf coded (coded.map rice)) 0 (steps.zip none')
    (residuals 0 [] (steps.zip none') vs))
  refine ⟨(coded.map rice).flatMap (Rice.bytes heights) ++ bits, [], none', none', coded.map rice, bits,
      [], 0, fun _ => rfl, rfl,
    List.length_replicate, ?_, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hr] at h, ?_⟩
  · have : ∀ l : List Step, ReferencesFit (l.zip (List.replicate l.length none)) (List.replicate l.length
      none) := by
      intro l
      induction l with
      | nil => exact trivial
      | cons t l ih => exact ⟨by simp, ih⟩
    exact this steps
  · dsimp only
    rw [← hsteps, e]
    refine ⟨shares_none _ _ hv _ _, List.length_map _, ?_, flat_none _ _ _ hv h1 _ _ (Or.inr (by simp)),
        ?_, by simp [hc, hr]⟩
    · intro p hp
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h2, h3, h4⟩ := hk c
      refine ⟨h2, h3, ?_, ?_, ?_⟩ <;> cases heights <;> simp [rice, h4]
    · refine unpack_pack_whole ?_
      have := length_layBits h.aligned (paramsOf coded (coded.map rice)) 0 (steps.zip none')
        (residuals 0 [] (steps.zip none') vs)
      rwa [Nat.zero_add] at this

end Geodesy.MapLibre
