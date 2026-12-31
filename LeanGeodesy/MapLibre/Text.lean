import LeanGeodesy.MapLibre.Topology
import LeanGeodesy.Elevation.Residual

/-!
# Properties and layers in a MapLibre tile

* `fill_present`: **a column with missing values is given back** by one bit for each feature and the
  values that are there; `fill_some`: a reader accepts nothing else.
* `readBytes_writeRuns`, `readBytes_exists`: the bytes of the bits, stored in runs, are read back, and
  every list of bytes can be stored.
* `ofBits_toBits`: eight bits in a byte, the first the lowest.
* `split_flatten` (of `MapLibre.Topology`) cuts a block of bytes into strings; `lookup_dictionary`: **a
  dictionary gives the strings back.**
* `symbols_across`: **when a block is compressed with a table of symbols, a symbol may reach from one
  string into the next**, so it has to be expanded as a whole and cut afterwards.
* `readFrames_writeFrames`: **a reader finds the layers it knows and skips the others.**
-/

namespace Geodesy.MapLibre

variable {α : Type*}

/-! ### Missing values -/

/-- One bit for each feature, and the values that are there. -/
def present (l : List (Option α)) : List Bool × List α := (l.map Option.isSome, l.reduceOption)

/-- Put the values where the bits are set.  No value may be missing or left over. -/
def fill : List Bool → List α → Option (List (Option α))
  | [], [] => some []
  | [], _ :: _ => none
  | false :: bs, l => (fill bs l).map (none :: ·)
  | true :: _, [] => none
  | true :: bs, a :: l => (fill bs l).map (some a :: ·)

/-- **A column with missing values is given back.** -/
theorem fill_present (l : List (Option α)) : fill (present l).1 (present l).2 = some l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [present] at ih
    cases a <;> simp [present, fill, ih]

/-- **A reader accepts nothing else.** -/
theorem fill_some {bs : List Bool} {l : List α} {r : List (Option α)} (h : fill bs l = some r) :
    present r = (bs, l) := by
  induction bs generalizing l r with
  | nil =>
    cases l with
    | nil => cases Option.some.inj h; rfl
    | cons a l => simp [fill] at h
  | cons b bs ih =>
    cases b with
    | false =>
      obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := ih h1
      simp only [present, Prod.mk.injEq] at this
      simp [present, this]
    | true =>
      cases l with
      | nil => simp [fill] at h
      | cons a l =>
        obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ih h1
        simp only [present, Prod.mk.injEq] at this
        simp [present, this]

/-! ### Bits in bytes -/

/-- The number of some bits, the first the lowest. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * ofBits l

/-- The lowest `n` bits. -/
def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: toBits n (k / 2)

/-- **The bits of a byte are given back**; those past the end are not looked at. -/
theorem toBits_ofBits (l m : List Bool) : toBits l.length (ofBits (l ++ m)) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, List.cons_append, ofBits, toBits]
    have h1 : (b.toNat + 2 * ofBits (l ++ m)) / 2 = ofBits (l ++ m) := by
      cases b <;> simp; omega
    have h2 : ((b.toNat + 2 * ofBits (l ++ m)) % 2 == 1) = b := by cases b <;> simp
    rw [h1, h2, ih]

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih =>
    have := b.toNat_le
    rw [ofBits, List.length_cons, pow_succ]; omega

/-! ### Runs of bytes -/

/-- A run: one byte `3` to `130` times, or `1` to `128` bytes as they are. -/
inductive Run
  | same (n b : ℕ)
  | plain (bs : List ℕ)

/-- The run has a length that can be written. -/
def Run.Fits : Run → Prop
  | .same n _ => 3 ≤ n ∧ n ≤ 130
  | .plain bs => 1 ≤ bs.length ∧ bs.length ≤ 128

/-- The bytes of a run. -/
def Run.bytes : Run → List ℕ
  | .same n b => List.replicate n b
  | .plain bs => bs

/-- What is stored: a byte that tells the length, and the bytes. -/
def Run.stored : Run → List ℕ
  | .same n b => [n - 3, b]
  | .plain bs => (256 - bs.length) :: bs

/-- Read runs; `fuel` bounds their number. -/
def readBytes : ℕ → List ℕ → Option (List ℕ)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c :: l =>
    if c < 128 then match l with
      | [] => none
      | b :: l => (readBytes fuel l).map (List.replicate (c + 3) b ++ ·)
    else (takeN (256 - c) l).bind fun r => (readBytes fuel r.2).map (r.1 ++ ·)

/-- **Runs of bytes are read back.** -/
theorem readBytes_writeRuns (rs : List Run) (h : ∀ r ∈ rs, r.Fits) (fuel : ℕ) (hf : rs.length ≤ fuel) :
    readBytes fuel (rs.flatMap Run.stored) = some (rs.flatMap Run.bytes) := by
  induction rs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have ih := ih h2 fuel (by simpa using hf)
    cases r with
    | same n b =>
      obtain ⟨h3, h4⟩ := h1
      simp only [List.flatMap_cons, Run.stored, Run.bytes, List.cons_append, List.nil_append, readBytes]
      rw [ite_eq_left (by omega), ih, Nat.sub_add_cancel h3]; rfl
    | plain bs =>
      obtain ⟨h3, h4⟩ := h1
      simp only [List.flatMap_cons, Run.stored, Run.bytes, List.cons_append, readBytes]
      rw [ite_eq_right (by omega), show 256 - (256 - bs.length) = bs.length by omega, takeN_append]
      simp [ih]

/-- **Every list of bytes can be stored.** -/
theorem readBytes_exists (l : List ℕ) : ∃ rs : List Run, (∀ r ∈ rs, r.Fits) ∧ rs.flatMap Run.bytes = l := by
  refine ⟨l.map fun b => .plain [b], ?_, ?_⟩
  · intro r hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
    simp [Run.Fits]
  · induction l with
    | nil => rfl
    | cons b l ih => simp [Run.bytes, ih]

/-- The example of the specification. -/
theorem runs_example : readBytes 2 [0x02, 0xFF, 0xFF, 0x2D] = some [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x2D] := by
  decide

/-! ### Dictionaries -/

/-- The entries that the codes name; none may be past the end. -/
def lookupAll (dict : List α) (codes : List ℕ) : Option (List α) := codes.mapM (dict[·]?)

/-- **A dictionary gives the values back**, when each value is in it. -/
theorem lookup_dictionary [DecidableEq α] (dict l : List α) (h : ∀ a ∈ l, a ∈ dict) :
    lookupAll dict (l.map dict.idxOf) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    have ih := ih h2
    rw [lookupAll] at ih ⊢
    rw [List.map_cons, List.mapM_cons, ih, List.getElem?_idxOf h1]
    rfl

/-! ### Symbols -/

/-- Expand codes: `255` says that the next byte stands for itself. -/
def expandSymbols (table : List (List ℕ)) : List ℕ → Option (List ℕ)
  | [] => some []
  | [c] => if c = 255 then none else table[c]?
  | c :: b :: l =>
    if c = 255 then (expandSymbols table l).map (b :: ·)
    else table[c]?.bind fun s => (expandSymbols table (b :: l)).map (s ++ ·)

/-- **A symbol may reach from one string into the next.**  The strings `"ab"`, `"cd"` with the symbol
`"bc"`: the block is expanded as a whole and then cut; no place in the codes separates the strings. -/
theorem symbols_across :
    let codes := [255, 97, 0, 255, 100]
    ((expandSymbols [[98, 99]] codes).bind fun b => (split [2, 2] b).map Prod.fst) =
        some [[97, 98], [99, 100]] ∧
      ∀ k ≤ codes.length, expandSymbols [[98, 99]] (codes.take k) ≠ some [97, 98] := by
  decide

/-- The example of the specification. -/
theorem symbols_example : (expandSymbols [[97, 98], [99, 100]] [0, 1, 0, 255, 0x7A]).bind
    (fun b => (split [4, 3] b).map Prod.fst) = some [[97, 98, 99, 100], [97, 98, 122]] := by decide

/-! ### Layers -/

open Elevation (readVarint writeVarint readVarint_writeVarint)

/-- A layer with the number of its format, after its size. -/
def writeFrame (f : ℕ × List ℕ) : List ℕ := writeVarint (f.2.length + 1) ++ f.1 :: f.2

/-- Read the layers whose format is known. -/
def readFrames (known : ℕ → Bool) : ℕ → List ℕ → Option (List (ℕ × List ℕ))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: l => (readVarint (b :: l)).bind fun s => (takeN s.1 s.2).bind fun r =>
      match r.1 with
      | [] => none
      | t :: body => (readFrames known fuel r.2).map fun fs => if known t then (t, body) :: fs else fs

/-- **A reader finds the layers it knows and skips the others.** -/
theorem readFrames_writeFrames (known : ℕ → Bool) (fs : List (ℕ × List ℕ)) (fuel : ℕ)
    (hf : fs.length ≤ fuel) :
    readFrames known fuel (fs.flatMap writeFrame) = some (fs.filter fun f => known f.1) := by
  induction fs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons f fs ih =>
    obtain ⟨t, body⟩ := f
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have ih := ih fuel (by simpa using hf)
    have h1 := readVarint_writeVarint (body.length + 1) (t :: body ++ fs.flatMap writeFrame)
    have h2 := takeN_append (t :: body) (fs.flatMap writeFrame)
    rw [List.length_cons] at h2
    rw [List.flatMap_cons, writeFrame, List.append_assoc]
    dsimp only
    generalize hw : writeVarint (body.length + 1) ++ (t :: body ++ fs.flatMap writeFrame) = w at h1 ⊢
    cases w with
    | nil => simp [readVarint] at h1
    | cons b w =>
      rw [readFrames, h1, Option.bind_some, h2, Option.bind_some]
      dsimp only
      rw [ih, List.filter_cons]
      rfl

/-- **Tiles are put together by putting their bytes together.** -/
theorem frames_append (fs gs : List (ℕ × List ℕ)) :
    (fs ++ gs).flatMap writeFrame = fs.flatMap writeFrame ++ gs.flatMap writeFrame := List.flatMap_append

end Geodesy.MapLibre
