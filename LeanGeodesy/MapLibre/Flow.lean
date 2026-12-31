import LeanGeodesy.MapLibre.Lanes
import LeanGeodesy.MapLibre.Layer
import LeanGeodesy.MapLibre.Predicted

/-!
# The streams of MapLibre tiles, version 2

A stream starts with one byte that names its coding.  What it is for follows from its place in the layer, and its
count is left out where the layer implies it.

* `gives_ints`: whole numbers, with each of the six codings and of the three layouts of words.
* `gives_floats`: floating-point numbers, as they are or as scaled integers.
* `gives_field`, `gives_bools`: bits, as they are or in runs of bytes.
* `gives_strings`: strings, with or without a dictionary, symbols and common prefixes.
* `gives_morton`, `gives_vertices`: the vertices.

Scaled integers are turned into floating-point numbers with the arithmetic of the machine that runs the reader.
The theorem says that the integers come back, and that the reader and the writer mean the same by them.
-/

namespace Geodesy.MapLibre.Two

open Elevation (writeVarint)

variable {b : ℕ}

/-! ### The first byte and the count -/

/-- The byte that names the coding, and the count if it is written. -/
def headBytes (e n : ℕ) (explicit : Bool) : List ℕ :=
  (e + 128 * explicit.toNat) :: if explicit then writeVarint n else []

/-- A count that is not written is implied. -/
def Counted (implied : Option ℕ) (n : ℕ) (explicit : Bool) : Prop := explicit = false → implied = some n

/-- Read them. -/
def readHead (implied : Option ℕ) : Reader (ℕ × ℕ) := andThen byte fun c =>
  if 256 ≤ c then fun _ => none else if 128 ≤ c then andThen readNum fun n => give (c - 128, n)
  else check (implied.map fun n => (c, n))

theorem gives_head {implied : Option ℕ} {e n : ℕ} {explicit : Bool} (he : e < 128)
    (h : Counted implied n explicit) : Gives (readHead implied) (headBytes e n explicit) (e, n) := by
  cases explicit
  · refine (gives_byte _).last ?_
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), h rfl]
    exact gives_check (by simp)
  · refine Gives.andThen (w := [_]) (gives_byte _) ?_
    rw [ite_eq_right (by simp; omega), ite_eq_left (by simp)]
    refine (gives_num n).last ?_
    simpa using gives_give (e, n)

/-- A length and then so many bytes. -/
def sized (w : List ℕ) : List ℕ := writeVarint w.length ++ w

/-- Read them. -/
def readSized : Reader (List ℕ) := andThen readNum takeN

theorem gives_sized (w : List ℕ) : Gives readSized (sized w) w := (gives_num _).andThen (gives_takeN w)

/-! ### Whole numbers -/

/-- How words are laid out: the two bits of the physical field. -/
def layoutCode : Layout → ℕ
  | .each .fixed => 1
  | .each .varint => 2
  | .blocks => 3

/-- Read them. -/
def layoutOf : ℕ → Option Layout
  | 1 => some (.each .fixed)
  | 2 => some (.each .varint)
  | 3 => some .blocks
  | _ => none

theorem layoutOf_code (y : Layout) : layoutOf (layoutCode y) = some y := by rcases y with (_ | _) | _ <;> rfl

theorem layoutCode_lt (y : Layout) : layoutCode y < 4 := by rcases y with (_ | _) | _ <;> decide

/-- **The bytes hold these words.**  A word of one byte is only stored as it is. -/
def IsWords : Layout → List (BitVec (8 * b)) → List ℕ → Prop
  | .each y, ws, w => (b = 1 → y = .fixed) ∧ w = ws.flatMap (wordBytes y)
  | .blocks, ws, w => (b = 4 ∨ b = 8) ∧ IsPacked (formTwo (b / 4)) (ws.map BitVec.toNat) w

/-- Read them. -/
def readWords (b : ℕ) : Layout → List ℕ → Option (List (BitVec (8 * b)))
  | .each y, w => if b = 1 ∧ y = .varint then none else untilEnd (readWord b y) w.length w
  | .blocks, w => if b = 4 ∨ b = 8 then (readPacked (formTwo (b / 4)) w).bind fun l =>
      l.mapM fun n => if n < 2 ^ (8 * b) then some (BitVec.ofNat _ n) else none else none

theorem readWords_of (hb : 0 < b) {y : Layout} {ws : List (BitVec (8 * b))} {w : List ℕ}
    (h : IsWords y ws w) : readWords b y w = some ws := by
  cases y with
  | each y =>
    obtain ⟨h1, rfl⟩ := h
    rw [readWords, ite_eq_right (by rintro ⟨h2, h3⟩; rw [h1 h2] at h3; exact absurd h3 (by decide))]
    exact untilEnd_flatMap _ (fun a _ => gives_word y a) (fun a _ => wordBytes_ne_nil hb y a) _ le_rfl
  | blocks =>
    obtain ⟨h4, h⟩ := h
    have hf : Fine (b / 4) := by rcases h4 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [readWords, ite_eq_left h4, readPacked_of (formTwo_good hf) h, Option.bind_some, mapM_toNat]

/-- The six codings: words of the values, of their differences or of the differences of these; runs, of values or
differences; and words of the same few bits.  `raw` words have no length. -/
inductive Coding
  | plain (y : Layout)
  | raw
  | delta (y : Layout)
  | delta₂ (y : Layout)
  | runs (diff : Bool)
  | packed
deriving DecidableEq

/-- The logical and the physical field. -/
def Coding.code : Coding → ℕ × ℕ
  | .plain y => (0, layoutCode y)
  | .raw => (0, 0)
  | .delta y => (1, layoutCode y)
  | .runs false => (2, 0)
  | .runs true => (3, 0)
  | .packed => (4, 0)
  | .delta₂ y => (5, layoutCode y)

/-- Read them. -/
def Coding.ofCode : ℕ → ℕ → Option Coding
  | 0, 0 => some .raw
  | 0, p => (layoutOf p).map .plain
  | 1, p => (layoutOf p).map .delta
  | 2, 0 => some (.runs false)
  | 3, 0 => some (.runs true)
  | 4, 0 => some .packed
  | 5, p => (layoutOf p).map .delta₂
  | _, _ => none

theorem Coding.ofCode_code (c : Coding) : Coding.ofCode c.code.1 c.code.2 = some c := by
  rcases c with ((_ | _) | _) | _ | ((_ | _) | _) | ((_ | _) | _) | (_ | _) | _ <;> rfl

theorem Coding.code_lt (c : Coding) : c.code.1 < 6 ∧ c.code.2 < 4 := by
  rcases c with ((_ | _) | _) | _ | ((_ | _) | _) | ((_ | _) | _) | (_ | _) | _ <;> decide

/-- The bytes of a run: how often, and the word, in one byte if it has only one. -/
def runBytes (r : ℕ × BitVec (8 * b)) : List ℕ :=
  writeVarint r.1 ++ wordBytes (if b = 1 then .fixed else .varint) r.2

/-- Read a run. -/
def readRun (b : ℕ) : Reader (ℕ × BitVec (8 * b)) := andThen readNum fun n =>
  andThen (readWord b (if b = 1 then .fixed else .varint)) fun v => give (n, v)

theorem gives_run (r : ℕ × BitVec (8 * b)) : Gives (readRun b) (runBytes r) r :=
  (gives_num _).andThen ((gives_word _ _).last (gives_give _))

theorem writeVarint_ne_nil (n : ℕ) : writeVarint n ≠ [] := fun h => by
  have := (strict_writeVarint n).1; rw [h] at this; exact this

/-- **The payload holds these values.** -/
def IsPayload (signed : Bool) (l : List (BitVec (8 * b))) (w : List ℕ) : Coding → Prop
  | .plain y => IsWords y (toWords signed false l) w
  | .raw => w = (toWords signed false l).flatMap (wordBytes .fixed)
  | .delta y => IsWords y (toWords signed true l) w
  | .delta₂ y => IsWords y (toWords signed true (MapLibre.delta 0 l)) w
  | .runs diff => ∃ rs : List (ℕ × BitVec (8 * b)),
      expand (rs.map Prod.fst) (rs.map Prod.snd) = toWords signed diff l ∧ w = rs.flatMap runBytes
  | .packed => ∃ (k : ℕ) (bs : List ℕ), (1 ≤ k ∧ k ≤ 32 ∧ k ≤ 8 * b) ∧ bs.length = (l.length * k + 7) / 8 ∧
      digitsOf (2 ^ k) l.length (ofDigitsOf 256 bs) = (toWords signed false l).map BitVec.toNat ∧ w = k :: bs

/-- Read them; there are `n`. -/
def readPayload (b : ℕ) (signed : Bool) (n : ℕ) (w : List ℕ) : Coding → Option (List (BitVec (8 * b)))
  | .plain y => (readWords b y w).map (ofWords signed false)
  | .raw => (untilEnd (readWord b .fixed) w.length w).map (ofWords signed false)
  | .delta y => (readWords b y w).map (ofWords signed true)
  | .delta₂ y => (readWords b y w).map fun ws => undelta 0 (ofWords signed true ws)
  | .runs diff => (untilEnd (readRun b) w.length w).bind fun rs =>
      if (rs.map Prod.fst).sum = n then
        some (ofWords signed diff (expand (rs.map Prod.fst) (rs.map Prod.snd))) else none
  | .packed => match w with
      | [] => none
      | k :: bs => if (1 ≤ k ∧ k ≤ 32 ∧ k ≤ 8 * b) ∧ bs.length = (n * k + 7) / 8 then
          some (ofWords signed false ((digitsOf (2 ^ k) n (ofDigitsOf 256 bs)).map (BitVec.ofNat _))) else none

theorem toWords_length {w : ℕ} (signed diff : Bool) (l : List (BitVec w)) :
    (toWords signed diff l).length = l.length := by
  unfold toWords; split_ifs <;> simp [delta_length]

theorem readPayload_of (hb : 0 < b) {signed : Bool} {l : List (BitVec (8 * b))} {w : List ℕ} {c : Coding}
    (h : IsPayload signed l w c) : readPayload b signed l.length w c = some l := by
  cases c with
  | plain y => rw [readPayload, readWords_of hb h, Option.map_some, ofWords_toWords]
  | raw =>
    rw [readPayload, show w = _ from h, untilEnd_flatMap _ (fun a _ => gives_word .fixed a)
      (fun a _ => wordBytes_ne_nil hb .fixed a) _ le_rfl, Option.map_some, ofWords_toWords]
  | delta y => rw [readPayload, readWords_of hb h, Option.map_some, ofWords_toWords]
  | delta₂ y => rw [readPayload, readWords_of hb h, Option.map_some, ofWords_toWords, undelta_delta]
  | runs diff =>
    obtain ⟨rs, h1, rfl⟩ := h
    have h2 := expand_length (rs.map Prod.fst) (rs.map Prod.snd) (by simp)
    rw [h1, toWords_length] at h2
    rw [readPayload, untilEnd_flatMap _ (fun a _ => gives_run a)
      (fun a _ e => writeVarint_ne_nil _ (List.append_eq_nil_iff.1 e).1) _ le_rfl, Option.bind_some,
      ite_eq_left h2.symm, h1, ofWords_toWords]
  | packed =>
    obtain ⟨k, bs, h1, h2, h3, rfl⟩ := h
    have h4 : ((toWords signed false l).map BitVec.toNat).map (BitVec.ofNat (8 * b)) = toWords signed false
        l := by
      rw [List.map_map]
      exact (List.map_congr_left fun v _ => by simp).trans (List.map_id _)
    rw [readPayload]
    rw [ite_eq_left ⟨h1, h2⟩, h3, h4, ofWords_toWords]

/-- **The bytes hold these numbers**, of `b` bytes each; `ext` is what the last two bits of the first byte say. -/
def IsInts (signed : Bool) (ext : ℕ) (implied : Option ℕ) (l : List (BitVec (8 * b))) (w : List ℕ) : Prop :=
  ∃ (c : Coding) (explicit : Bool) (p : List ℕ), ext < 4 ∧ Counted implied l.length explicit ∧
    IsPayload signed l p c ∧ w = headBytes (16 * c.code.1 + 4 * c.code.2 + ext) l.length explicit ++
      if c = .raw then p else sized p

/-- Read them, with the two bits. -/
def readInts (b : ℕ) (signed : Bool) (implied : Option ℕ) : Reader (ℕ × List (BitVec (8 * b))) :=
  andThen (readHead implied) fun h => andThen (check (Coding.ofCode (h.1 / 16) (h.1 / 4 % 4))) fun c =>
    andThen (if c = .raw then takeN (h.2 * b) else readSized) fun p => check ((readPayload b signed h.2 p c).bind
      fun l => if l.length = h.2 then some (h.1 % 4, l) else none)

theorem flatMap_length {α : Type*} {f : α → List ℕ} {n : ℕ} (h : ∀ a, (f a).length = n) (l : List α) :
    (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring

/-- **Whole numbers are read back**, whatever coding was chosen. -/
theorem gives_ints (hb : 0 < b) {signed : Bool} {ext : ℕ} {implied : Option ℕ} {l : List (BitVec (8 * b))}
    {w : List ℕ} (h : IsInts signed ext implied l w) : Gives (readInts b signed implied) w (ext, l) := by
  obtain ⟨c, explicit, p, h1, h2, h3, rfl⟩ := h
  obtain ⟨h4, h5⟩ := c.code_lt
  refine (gives_head (by omega) h2).andThen (Gives.first (gives_check (a := c) ?_) ?_)
  · dsimp only
    rw [show (16 * c.code.1 + 4 * c.code.2 + ext) / 16 = c.code.1 by omega,
      show (16 * c.code.1 + 4 * c.code.2 + ext) / 4 % 4 = c.code.2 by omega, Coding.ofCode_code]
  · refine Gives.last (a := p) ?_ (gives_check ?_)
    · split
      · rename_i hc
        subst hc
        have h6 : p.length = l.length * b := by
          rw [show p = _ from h3, flatMap_length (f := wordBytes .fixed) (fun v => lowFirst_length b _),
              toWords_length]
        dsimp only
        rw [← h6]; exact gives_takeN p
      · exact gives_sized p
    · dsimp only
      rw [readPayload_of hb h3, Option.bind_some, ite_eq_left rfl]
      congr 2; omega

/-- **The bytes hold these natural numbers**: lengths, codes and places. -/
def IsNats (ext : ℕ) (implied : Option ℕ) (l w : List ℕ) : Prop :=
  ∃ ws : List (BitVec (8 * 4)), ws.map BitVec.toNat = l ∧ IsInts false ext implied ws w

/-- Read them. -/
def readNats (ext : ℕ) (implied : Option ℕ) : Reader (List ℕ) := andThen (readInts 4 false implied) fun r =>
  check (if r.1 = ext then some (r.2.map BitVec.toNat) else none)

theorem gives_nats {ext : ℕ} {implied : Option ℕ} {l w : List ℕ} (h : IsNats ext implied l w) :
    Gives (readNats ext implied) w l := by
  obtain ⟨ws, rfl, h⟩ := h
  exact (gives_ints (by decide) h).last (gives_check (ite_eq_left rfl))

/-! ### Floating-point numbers -/

/-- The value of a scaled integer, as the bits of a number of `b` bytes: times a power of ten, and times the
nearest number to a negative power of ten. -/
def scaled (b scale : ℕ) (i : BitVec (8 * 8)) : BitVec (8 * b) :=
  let e := (Nat.sqrt (8 * scale + 1) - 1) / 2
  let f := scale - e * (e + 1) / 2
  let x := Float.ofInt i.toInt * Float.ofNat (10 ^ f) * Float.ofScientific 1 true e
  if b = 4 then BitVec.ofNat _ x.toFloat32.toBits.toNat else BitVec.ofNat _ x.toBits.toNat

/-- **The bytes hold these floating-point numbers**, given by their bits: as they are, with or without a length, or
as integers above the smallest one, with a scale. -/
def IsFloats (implied : Option ℕ) (l : List (BitVec (8 * b))) (w : List ℕ) : Prop :=
  ∃ explicit : Bool, Counted implied l.length explicit ∧
    ((∃ raw : Bool, w = headBytes (if raw then 0 else 4) l.length explicit ++
      if raw then l.flatMap (wordBytes .fixed) else sized (l.flatMap (wordBytes .fixed))) ∨
    ∃ (y : Layout) (scale : ℕ) (base : BitVec (8 * 8)) (os : List (BitVec (8 * 8))) (p : List ℕ),
      scale < 190 ∧ l = os.map (fun o => scaled b scale (base + o)) ∧ IsWords y os p ∧
        w = headBytes (16 + 4 * layoutCode y) l.length explicit ++
          (writeVarint p.length ++ ([scale] ++ (writeVarint (zigzag base).toNat ++ p))))

/-- Read them. -/
def readFloats (b : ℕ) (implied : Option ℕ) : Reader (List (BitVec (8 * b))) :=
  andThen (readHead implied) fun h =>
    if h.1 = 0 ∨ h.1 = 4 then
      andThen (if h.1 = 0 then takeN (h.2 * b) else readSized) fun p =>
        check ((untilEnd (readWord b .fixed) p.length p).bind fun l => if l.length = h.2 then some l else none)
    else if h.1 / 16 = 1 ∧ h.1 % 4 = 0 then
      andThen (check (layoutOf (h.1 / 4 % 4))) fun y => andThen readNum fun n => andThen byte fun s =>
        andThen readNum fun z => andThen (takeN n) fun p => check (if s < 190 ∧ z < 2 ^ (8 * 8) then
          (readWords 8 y p).bind fun os => if os.length = h.2 then
            some (os.map fun o => scaled b s (unzigzag (BitVec.ofNat _ z) + o)) else none else none)
    else fun _ => none

/-- **Floating-point numbers are read back.** -/
theorem gives_floats (hb : 0 < b) {implied : Option ℕ} {l : List (BitVec (8 * b))} {w : List ℕ}
    (h : IsFloats implied l w) : Gives (readFloats b implied) w l := by
  obtain ⟨explicit, h1, ⟨raw, rfl⟩ | ⟨y, scale, base, os, p, h2, h3, h4, rfl⟩⟩ := h
  · refine (gives_head (by split <;> decide) h1).andThen ?_
    dsimp only
    rw [ite_eq_left (by cases raw <;> simp)]
    refine Gives.last (a := l.flatMap (wordBytes .fixed)) ?_ (gives_check ?_)
    · cases raw
      · exact gives_sized _
      · have h6 : (l.flatMap (wordBytes .fixed)).length = l.length * b := flatMap_length (fun v =>
          lowFirst_length b _) l
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← h6]; exact gives_takeN _
    · rw [untilEnd_flatMap _ (fun a _ => gives_word .fixed a) (fun a _ => wordBytes_ne_nil hb .fixed a) _ le_rfl,
        Option.bind_some, ite_eq_left rfl]
  · have h5 := layoutCode_lt y
    have h6 : 0 < layoutCode y := by rcases y with (_ | _) | _ <;> decide
    refine (gives_head (by omega) h1).andThen ?_
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    refine Gives.first (gives_check (a := y) ?_) ((gives_num _).andThen ((gives_byte _).andThen
      ((gives_num _).andThen ((gives_takeN p).last (gives_check ?_)))))
    · rw [show (16 + 4 * layoutCode y) / 4 % 4 = layoutCode y by omega, layoutOf_code]
    · rw [ite_eq_left ⟨h2, (zigzag base).isLt⟩, readWords_of (by decide) h4, Option.bind_some,
        ite_eq_left (by rw [h3, List.length_map]), BitVec.ofNat_toNat, BitVec.setWidth_eq, unzigzag_zigzag, h3]

/-! ### Bits -/

/-- **The bytes hold these bits**, as they are or in runs; how many there are is known before. -/
def IsField (coded : Bool) (l : List Bool) (w : List ℕ) : Prop :=
  if coded then ∃ rs : List Run, (∀ r ∈ rs, r.Fits) ∧ HoldsBits l (rs.flatMap Run.bytes) ∧
    w = rs.flatMap Run.stored else HoldsBits l w

/-- Read runs until there are exactly `n` bytes.  The first number bounds the steps. -/
def readUpTo : ℕ → ℕ → Reader (List ℕ)
  | _, 0 => give []
  | 0, _ + 1 => fun _ => none
  | fuel + 1, n + 1 => andThen byte fun c =>
      if c < 128 then andThen byte fun x => if c + 3 ≤ n + 1 then
        andThen (readUpTo fuel (n + 1 - (c + 3))) fun l => give (List.replicate (c + 3) x ++ l) else fun _ => none
      else if c < 256 then andThen (takeN (256 - c)) fun a => if 256 - c ≤ n + 1 then
        andThen (readUpTo fuel (n + 1 - (256 - c))) fun l => give (a ++ l) else fun _ => none
      else fun _ => none

theorem gives_upTo (rs : List Run) (h : ∀ r ∈ rs, r.Fits) (fuel : ℕ) (hf : (rs.flatMap Run.bytes).length ≤ fuel) :
    Gives (readUpTo fuel (rs.flatMap Run.bytes).length) (rs.flatMap Run.stored) (rs.flatMap Run.bytes) := by
  induction rs generalizing fuel with
  | nil => cases fuel <;> exact gives_give _
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rw [List.flatMap_cons, List.length_append] at hf
    have h3 : 0 < r.bytes.length := by
      cases r with
      | same n b => obtain ⟨h3, -⟩ := h1; simp [Run.bytes]; omega
      | plain bs => exact h1.1
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have ih := ih h2 fuel (by omega)
    obtain ⟨n, hn⟩ : ∃ n, r.bytes.length + (rs.flatMap Run.bytes).length = n + 1 :=
      ⟨r.bytes.length + (rs.flatMap Run.bytes).length - 1, by omega⟩
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, hn, readUpTo]
    cases r with
    | same m b =>
      obtain ⟨h4, h5⟩ := h1
      simp only [Run.bytes, List.length_replicate] at hn
      refine Gives.andThen (w := [m - 3]) (gives_byte _) ?_
      rw [ite_eq_left (by omega)]
      refine Gives.andThen (w := [b]) (gives_byte _) ?_
      rw [ite_eq_left (by omega), show n + 1 - (m - 3 + 3) = (rs.flatMap Run.bytes).length by omega,
        Nat.sub_add_cancel h4]
      exact ih.last (gives_give _)
    | plain bs =>
      obtain ⟨h4, h5⟩ := h1
      simp only [Run.bytes] at hn
      refine Gives.andThen (w := [256 - bs.length]) (gives_byte _) ?_
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 256 - (256 - bs.length) = bs.length by omega]
      refine (gives_takeN bs).andThen ?_
      rw [ite_eq_left (by omega), show n + 1 - bs.length = (rs.flatMap Run.bytes).length by omega]
      exact ih.last (gives_give _)

theorem gives_same {α : Type*} {a a' : α} (h : a = a') : Gives (give a) [] a' := h ▸ gives_give a

/-- Read `n` bits. -/
def readField (coded : Bool) (n : ℕ) : Reader (List Bool) :=
  andThen (if coded then readUpTo ((n + 7) / 8) ((n + 7) / 8) else takeN ((n + 7) / 8)) fun bs =>
    give ((bs.flatMap (toBits 8)).take n)

/-- **Bits are read back.** -/
theorem gives_field {coded : Bool} {l : List Bool} {w : List ℕ} (h : IsField coded l w) :
    Gives (readField coded l.length) w l := by
  cases coded
  · obtain ⟨h1, h2⟩ := (h : HoldsBits l w)
    refine Gives.last (a := w) ?_ (gives_same h2)
    rw [← h1]; exact gives_takeN w
  · obtain ⟨rs, h1, ⟨h2, h3⟩, rfl⟩ := (h : ∃ rs : List Run, _)
    refine Gives.last (a := rs.flatMap Run.bytes) ?_ ?_
    · rw [← h2]; exact gives_upTo rs h1 _ le_rfl
    · exact gives_same h3

/-- **A stream of bits.** -/
def IsBools (implied : Option ℕ) (l : List Bool) (w : List ℕ) : Prop :=
  ∃ (coded explicit : Bool) (p : List ℕ), Counted implied l.length explicit ∧ IsField coded l p ∧
    w = headBytes (16 * coded.toNat) l.length explicit ++ p

/-- Read it. -/
def readBools (implied : Option ℕ) : Reader (List Bool) := andThen (readHead implied) fun h =>
  if h.1 = 0 then readField false h.2 else if h.1 = 16 then readField true h.2 else fun _ => none

theorem gives_bools {implied : Option ℕ} {l : List Bool} {w : List ℕ} (h : IsBools implied l w) :
    Gives (readBools implied) w l := by
  obtain ⟨coded, explicit, p, h1, h2, rfl⟩ := h
  refine (gives_head (by cases coded <;> decide) h1).andThen ?_
  cases coded <;> exact gives_field h2

/-! ### Strings -/

/-- A block of bytes; `front` says that common prefixes are left out. -/
def blobBytes (front : Bool) (p : List ℕ) : List ℕ := [4 + 16 * front.toNat] ++ sized p

/-- Read it. -/
def readBlob : Reader (Bool × List ℕ) := andThen byte fun c =>
  if c = 4 then andThen readSized fun p => give (false, p) else
    if c = 20 then andThen readSized fun p => give (true, p) else fun _ => none

theorem gives_blob (front : Bool) (p : List ℕ) : Gives readBlob (blobBytes front p) (front, p) := by
  refine (gives_byte _).andThen ?_
  cases front
  · rw [ite_eq_left (by decide)]
    exact Gives.last (f := fun p => give (false, p)) (gives_sized p) (gives_give _)
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    exact Gives.last (f := fun p => give (true, p)) (gives_sized p) (gives_give _)

/-- Put the prefixes back: each entry takes so many bytes from the one before. -/
def unfront : List ℕ → List (ℕ × List ℕ) → Option (List (List ℕ))
  | _, [] => some []
  | prev, (k, s) :: l => if k ≤ prev.length then (unfront (prev.take k ++ s) l).map ((prev.take k ++ s) :: ·)
      else none

/-- **The lengths and the block hold these entries.**  With `front` there are two lengths for each: of the prefix
that it shares with the entry before, and of the rest.  Without it, text may follow that belongs to no entry. -/
def IsEntries (front : Bool) (l : List (List ℕ)) (ns p : List ℕ) : Prop :=
  if front then ∃ (ks : List ℕ) (ss : List (List ℕ)), ks.length = ss.length ∧ unfront [] (ks.zip ss) = some l ∧
    ns = ks ++ ss.map List.length ∧ p = ss.flatten else ns = l.map List.length ∧
      ∃ more, isText more = true ∧ p = l.flatten ++ more

/-- Read them. -/
def readEntries (front : Bool) (ns p : List ℕ) : Option (List (List ℕ)) :=
  if front then if ns.length % 2 = 0 then (cutStrings (ns.drop (ns.length / 2)) p).bind fun ss =>
    unfront [] ((ns.take (ns.length / 2)).zip ss) else none
  else (split ns p).bind fun r => if isText r.2 = true then some r.1 else none

theorem readEntries_of {front : Bool} {l : List (List ℕ)} {ns p : List ℕ} (h : IsEntries front l ns p) :
    readEntries front ns p = some l := by
  cases front
  · obtain ⟨rfl, more, h, rfl⟩ := (h : _ ∧ ∃ more, _)
    rw [readEntries, ite_eq_right (by decide), split_flatten, Option.bind_some, ite_eq_left h]
  · obtain ⟨ks, ss, h1, h2, rfl, rfl⟩ := (h : ∃ ks : List ℕ, _)
    have h3 : (ks ++ ss.map List.length).length = 2 * ks.length := by
      rw [List.length_append, List.length_map]; omega
    rw [readEntries, ite_eq_left rfl, h3, ite_eq_left (Nat.mul_mod_right _ _), Nat.mul_div_cancel_left _
        (by decide),
      List.drop_left' rfl, List.take_left' rfl, cutStrings_flatten, Option.bind_some, h2]

/-- Every list of entries can be stored without its prefixes. -/
theorem exists_entries (l : List (List ℕ)) : ∃ ns p, IsEntries true l ns p := by
  refine ⟨_, _, List.replicate l.length 0, l, List.length_replicate, ?_, rfl, rfl⟩
  generalize ([] : List ℕ) = prev
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, unfront,
      ite_eq_left (Nat.zero_le _), List.take_zero, List.nil_append, ih]; rfl

/-- **The bytes hold these entries**: their lengths, the lengths and bytes of the symbols if there are any, and
their bytes.  `later` is the count that the lengths imply for the streams after them. -/
def IsDict (symbols : Bool) (ext : ℕ) (implied : Option ℕ) (later : ℕ → Option ℕ) (l : List (List ℕ))
    (w : List ℕ) : Prop :=
  ∃ (front : Bool) (ns p w₁ : List ℕ), IsNats ext implied ns w₁ ∧ IsEntries front l ns p ∧
    if symbols then ∃ (table : List (List ℕ)) (q w₂ : List ℕ), (table.length ≤ 255 ∧ ∀ a ∈ table, a.length ≤ 8) ∧
      IsNats 0 (later ns.length) (table.map List.length) w₂ ∧ expandSymbols table q = some p ∧
        w = w₁ ++ (w₂ ++ (blobBytes false table.flatten ++ blobBytes front q))
    else w = w₁ ++ blobBytes front p

/-- Read them. -/
def readDict (symbols : Bool) (ext : ℕ) (implied : Option ℕ) (later : ℕ → Option ℕ) : Reader (List (List ℕ)) :=
  andThen (readNats ext implied) fun ns => if symbols then
    andThen (readNats 0 (later ns.length)) fun ms => andThen readBlob fun t => andThen readBlob fun q =>
      check (if t.1 then none else (cutStrings ms t.2).bind fun table =>
        if table.length ≤ 255 ∧ ∀ a ∈ table, a.length ≤ 8 then
          (expandSymbols table q.2).bind fun p => readEntries q.1 ns p else none)
  else andThen readBlob fun p => check (readEntries p.1 ns p.2)

theorem gives_dict {symbols : Bool} {ext : ℕ} {implied : Option ℕ} {later : ℕ → Option ℕ} {l : List (List ℕ)}
    {w : List ℕ} (h : IsDict symbols ext implied later l w) : Gives (readDict symbols ext implied later) w l := by
  obtain ⟨front, ns, p, w₁, h1, h2, h3⟩ := h
  cases symbols
  · obtain rfl := (h3 : w = _)
    refine (gives_nats h1).andThen ?_
    rw [ite_eq_right (by decide)]
    exact Gives.last (f := fun p => check (readEntries p.1 ns p.2)) (gives_blob _ _) (gives_check
        (readEntries_of h2))
  · obtain ⟨table, q, w₂, h4, h5, h6, rfl⟩ := (h3 : ∃ table : List (List ℕ), _)
    refine (gives_nats h1).andThen ?_
    rw [ite_eq_left rfl]
    refine (gives_nats h5).andThen ((gives_blob _ _).andThen ((gives_blob _ _).last (gives_check ?_)))
    dsimp only
    rw [ite_eq_right (by decide), cutStrings_flatten, Option.bind_some, ite_eq_left h4, h6, Option.bind_some,
      readEntries_of h2]

/-- **The bytes hold these strings**, in one of four layouts: with or without a dictionary, and with or without
symbols.  The last two bits of the first byte name the layout. -/
def IsStrings (implied : Option ℕ) (l : List (List ℕ)) (w : List ℕ) : Prop :=
  ∃ symbols : Bool, IsDict symbols (2 * symbols.toNat) implied some l w ∨
    ∃ (codes : List ℕ) (dict : List (List ℕ)) (w₁ w₂ : List ℕ), IsNats (2 * symbols.toNat + 1) implied codes w₁ ∧
      IsDict symbols 0 (some codes.length) (fun _ => some codes.length) dict w₂ ∧
        lookupAll dict codes = some l ∧ w = w₁ ++ w₂

/-- Read them. -/
def readStrings (implied : Option ℕ) : Reader (List (List ℕ)) := fun w => match w with
  | [] => none
  | c :: _ => let symbols := c / 2 % 2 == 1
    if c % 2 = 0 then readDict symbols (2 * symbols.toNat) implied some w else
      andThen (readNats (2 * symbols.toNat + 1) implied) (fun codes =>
        andThen (readDict symbols 0 (some codes.length) fun _ => some codes.length) fun dict =>
          check (lookupAll dict codes)) w

theorem IsInts.first_byte {signed : Bool} {ext : ℕ} {implied : Option ℕ} {l : List (BitVec (8 * b))} {w : List ℕ}
    (h : IsInts signed ext implied l w) : ∃ c w', w = c :: w' ∧ c % 4 = ext := by
  obtain ⟨c, explicit, p, h1, -, -, rfl⟩ := h
  exact ⟨_, _, rfl, by cases explicit <;> simp <;> omega⟩

theorem gives_strings {implied : Option ℕ} {l : List (List ℕ)} {w : List ℕ} (h : IsStrings implied l w) :
    Gives (readStrings implied) w l := by
  intro m
  obtain ⟨symbols, h | ⟨codes, dict, w₁, w₂, h1, h2, h3, rfl⟩⟩ := h
  · have h0 := gives_dict h m
    obtain ⟨front, ns, p, w₁, ⟨ws, -, h1⟩, -, h2⟩ := h
    obtain ⟨c, w', rfl, h3⟩ := h1.first_byte
    obtain ⟨v, rfl⟩ : ∃ v, w = c :: v := by
      cases symbols
      · exact ⟨_, h2⟩
      · obtain ⟨table, q, w₂, -, -, -, h2⟩ := (h2 : ∃ table : List (List ℕ), _)
        exact ⟨_, h2⟩
    rw [List.cons_append] at h0 ⊢
    have h4 : (c / 2 % 2 == 1) = symbols := by cases symbols <;> simp at h3 ⊢ <;> omega
    simp only [readStrings]
    rw [h4, ite_eq_left (by cases symbols <;> simp at h3 <;> omega), h0]
  · have h0 : Gives (andThen (readNats (2 * symbols.toNat + 1) implied) fun codes =>
        andThen (readDict symbols 0 (some codes.length) fun _ => some codes.length) fun dict =>
          check (lookupAll dict codes)) (w₁ ++ w₂) l :=
      (gives_nats h1).andThen ((gives_dict h2).last (gives_check h3))
    replace h0 := h0 m
    obtain ⟨ws, -, h1⟩ := h1
    obtain ⟨c, w', rfl, h4⟩ := h1.first_byte
    rw [List.cons_append, List.cons_append] at h0 ⊢
    have h5 : (c / 2 % 2 == 1) = symbols := by cases symbols <;> simp at h4 ⊢ <;> omega
    simp only [readStrings]
    rw [h5, ite_eq_right (by cases symbols <;> simp at h4 <;> omega), h0]

/-! ### Vertices -/

/-- **The bytes hold these vertices** as codes along the Z-order curve, each as the difference from the one
before. -/
def IsMorton (implied : Option ℕ) (vs : List Vertex) (w : List ℕ) : Prop :=
  ∃ (y : Layout) (explicit : Bool) (shift : BitVec (8 * 4)) (p : List ℕ), Counted implied vs.length explicit ∧
    shift.toNat < 2 ^ 31 ∧ (∀ v ∈ vs, (v.1 + shift).toNat < 2 ^ 16 ∧ (v.2 + shift).toNat < 2 ^ 16) ∧
      IsWords y (delta 0 (vs.map (zCode 16 shift))) p ∧ w = headBytes (4 * layoutCode y) vs.length explicit ++
        (writeVarint p.length ++ (writeVarint shift.toNat ++ p))

/-- Read them. -/
def readMorton (implied : Option ℕ) : Reader (List Vertex) := andThen (readHead implied) fun h =>
  if h.1 < 16 ∧ h.1 % 4 = 0 then andThen (check (layoutOf (h.1 / 4))) fun y => andThen readNum fun n =>
    andThen readNum fun s => andThen (takeN n) fun p => check ((readWords 4 y p).bind fun ws =>
      if ws.length = h.2 ∧ s < 2 ^ 31 then some ((undelta 0 ws).map (ofZCode 16 (BitVec.ofNat _ s))) else none)
  else fun _ => none

theorem gives_morton {implied : Option ℕ} {vs : List Vertex} {w : List ℕ} (h : IsMorton implied vs w) :
    Gives (readMorton implied) w vs := by
  obtain ⟨y, explicit, shift, p, h1, h2, h3, h4, rfl⟩ := h
  have h5 := layoutCode_lt y
  have hm : (vs.map (zCode 16 shift)).map (ofZCode 16 shift) = vs := by
    rw [List.map_map]
    exact (List.map_congr_left fun v h => ofZCode_zCode le_rfl (h3 v h).1 (h3 v h).2).trans (List.map_id vs)
  refine (gives_head (by omega) h1).andThen ?_
  dsimp only
  rw [ite_eq_left (by omega)]
  refine Gives.first (gives_check (a := y) ?_) ((gives_num _).andThen ((gives_num _).andThen
    ((gives_takeN p).last (gives_check ?_))))
  · rw [Nat.mul_div_cancel_left _ (by decide), layoutOf_code]
  · rw [readWords_of (by decide) h4, Option.bind_some, ite_eq_left ⟨by rw [delta_length, List.length_map], h2⟩,
      undelta_delta, BitVec.ofNat_toNat, BitVec.setWidth_eq, hm]

/-- **The bytes hold these predicted vertices.**  `pieces` are the runs that the topology gives when there are so
many vertices; `axis` is the byte that tells what the heights mean, if there are any. -/
def IsVertices (implied : Option ℕ) (pieces : ℕ → Option (List Piece)) (axis : Option ℕ) (vs : List Place)
    (w : List ℕ) : Prop :=
  ∃ (h : Header) (explicit : Bool) (ps : List Piece) (p : List ℕ), Counted implied vs.length explicit ∧
    h.line < 3 ∧ (∀ a ∈ axis, a < 16) ∧ pieces vs.length = some ps ∧ IsPredicted h axis.isSome ps vs p ∧
      w = headBytes (2 * h.code + axis.isSome.toNat) vs.length explicit ++
        (writeVarint p.length ++ (axis.toList ++ p))

/-- Read them. -/
def readVertices (implied : Option ℕ) (pieces : ℕ → Option (List Piece)) : Reader (Option ℕ × List Place) :=
  andThen (readHead implied) fun h => andThen (check (Header.ofCode (h.1 / 2))) fun k =>
    andThen readNum fun n => andThen (if h.1 % 2 = 1 then andThen byte fun a =>
      check (if a < 16 then some (some a) else none) else give none) fun axis => andThen (takeN n) fun p =>
        check ((pieces h.2).bind fun ps => (readPredicted k axis.isSome ps p).bind fun vs =>
          if vs.length = h.2 then some (axis, vs) else none)

theorem Header.code_lt {h : Header} (hl : h.line < 3) : h.code < 64 := by
  obtain ⟨a, l, c, r, g⟩ := h
  dsimp only at hl
  interval_cases l <;> cases a <;> cases c <;> cases r <;> cases g <;> decide

theorem gives_vertices {implied : Option ℕ} {pieces : ℕ → Option (List Piece)} {axis : Option ℕ}
    {vs : List Place} {w : List ℕ} (h : IsVertices implied pieces axis vs w) :
    Gives (readVertices implied pieces) w (axis, vs) := by
  obtain ⟨h, explicit, ps, p, h1, h2, h3, h4, h5, rfl⟩ := h
  have h6 := Header.code_lt h2
  refine (gives_head (by cases axis <;> simp <;> omega) h1).andThen (Gives.first (gives_check (a := h) ?_)
    ((gives_num _).andThen (Gives.andThen (a := axis) ?_ ((gives_takeN p).last (gives_check ?_)))))
  · dsimp only
    rw [show (2 * h.code + axis.isSome.toNat) / 2 = h.code by cases axis <;> simp; omega, Header.ofCode_code h2]
  · cases axis with
    | none => rw [ite_eq_right (by simp)]; exact gives_give none
    | some a =>
      rw [ite_eq_left (by simp)]
      exact Gives.last (w := [a]) (gives_byte a) (gives_check (ite_eq_left (h3 a rfl)))
  · dsimp only
    rw [h4, Option.bind_some, readPredicted_of h5, Option.bind_some, ite_eq_left rfl]

end Geodesy.MapLibre.Two
