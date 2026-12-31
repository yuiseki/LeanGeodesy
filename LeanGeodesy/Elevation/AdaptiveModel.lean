import LeanGeodesy.Elevation.RangeCoder
import LeanGeodesy.Elevation.Residual

/-!
# The adaptive model of an elevation tile

Version 4 of the `hpxd` format writes the differences of a tile with the range coder of
`Elevation.RangeCoder`.  A number below `31` is a symbol of an alphabet of `32`; larger ones are the
symbol `31` followed by an Elias gamma code made of single bits.  How likely a symbol is, is counted
in one of `12` tables, chosen by the differences already known.

* `bump_pos`, `sum_bump_le`: **a table never has an empty symbol and its total never passes `2^16`**,
  which is what the range coder needs.
* `run_tokens`: the reader's machine turns the symbols and bits back into the numbers.
* `hpxdModel`: the whole is a model of the range coder.
* `read_of_write`, `write_injective`: **what is written for a tile determines all its numbers**, for
  every way to choose the table from what is known.
* `abs_sub_rebuild_le`: with a prediction from the neighbours already decoded, no height is off by
  more than `t` steps, however the prediction is made.
-/

namespace Geodesy.Elevation.Adaptive

open Finset

/-! ### Counting -/

/-- How often each of the 32 symbols is counted. -/
abbrev Table := Fin 32 → ℕ

/-- One count each at the start. -/
def start : Table := fun _ => 1

theorem sum_start : ∑ i, start i = 32 := by decide

/-- Count the symbol `s`: `24` more, and all are halved, rounded up, when the total passes `2^16`. -/
def bump (T : Table) (s : Fin 32) : Table :=
  let U := Function.update T s (T s + 24)
  if 65536 < ∑ i, U i then fun i => (U i + 1) / 2 else U

theorem sum_update (T : Table) (s : Fin 32) :
    ∑ i, Function.update T s (T s + 24) i = ∑ i, T i + 24 := by
  rw [Finset.sum_update_of_mem (mem_univ s), ← Finset.add_sum_erase _ _ (mem_univ s), sdiff_singleton_eq_erase]
  omega

/-- **No symbol becomes impossible.** -/
theorem bump_pos {T : Table} (h : ∀ i, 0 < T i) (s i : Fin 32) : 0 < bump T s i := by
  have hU : 0 < Function.update T s (T s + 24) i := by
    by_cases e : i = s
    · subst e; simp
    · rw [Function.update_of_ne e]; exact h i
  unfold bump
  split_ifs
  · show 0 < (Function.update T s (T s + 24) i + 1) / 2
    omega
  · exact hU

/-- **The total stays within `2^16`.** -/
theorem sum_bump_le {T : Table} (h : ∑ i, T i ≤ 65536) (s : Fin 32) : ∑ i, bump T s i ≤ 65536 := by
  unfold bump
  split_ifs with hc
  · have h1 : ∑ i, (Function.update T s (T s + 24) i + 1) / 2 ≤
        ∑ i, (Function.update T s (T s + 24) i + 1) := sum_le_sum fun i _ => Nat.div_le_self _ _
    have h2 : 2 * ∑ i, (Function.update T s (T s + 24) i + 1) / 2 ≤
        ∑ i, (Function.update T s (T s + 24) i + 1) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => Nat.mul_div_le _ _
    rw [sum_add_distrib, sum_update] at h2
    simp at h2
    show ∑ i, (Function.update T s (T s + 24) i + 1) / 2 ≤ 65536
    omega
  · omega

/-! ### Symbols and bits -/

/-- What the reader is in the middle of. -/
inductive Mode
  /-- A symbol comes next. -/
  | sym
  /-- `n` zeros of a gamma code have been read. -/
  | zeros (n : ℕ)
  /-- `r + 1` bits are missing, `v` is what has been read. -/
  | low (r v : ℕ)

/-- What the reader knows: the numbers read, the tables, and the middle of what it is. -/
structure State where
  /-- The numbers read so far. -/
  zs : List ℕ
  /-- The tables. -/
  tab : Fin 12 → Table
  /-- What comes next. -/
  mode : Mode

/-- At the start of a tile. -/
def init : State := ⟨[], fun _ => start, .sym⟩

variable (ctx : List ℕ → Fin 12)

/-- The tables after the symbol `s`. -/
def count (S : State) (s : ℕ) : Fin 12 → Table :=
  Function.update S.tab (ctx S.zs) (bump (S.tab (ctx S.zs)) (Fin.ofNat 32 s))

/-- One symbol or bit further. -/
def step (S : State) (s : ℕ) : State :=
  match S.mode with
  | .sym => if s < 31 then ⟨S.zs ++ [s], count ctx S s, .sym⟩ else ⟨S.zs, count ctx S s, .zeros 0⟩
  | .zeros n => if s = 0 then { S with mode := .zeros (n + 1) } else
      match n with
      | 0 => { S with zs := S.zs ++ [31], mode := .sym }
      | r + 1 => { S with mode := .low r 1 }
  | .low r v => match r with
      | 0 => { S with zs := S.zs ++ [2 * v + s + 30], mode := .sym }
      | r + 1 => { S with mode := .low r (2 * v + s) }

/-- The reader after the symbols and bits `h`. -/
def run (S : State) (h : List ℕ) : State := h.foldl (step ctx) S

theorem run_append (S : State) (h h' : List ℕ) : run ctx S (h ++ h') = run ctx (run ctx S h) h' :=
  List.foldl_append

/-- The `n` low bits of `v`, the highest first. -/
def lowBits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v / 2 ^ n % 2 :: lowBits n v

/-- The Elias gamma code: as many zeros as `v` has bits after the first, then `v` in binary. -/
def gamma (v : ℕ) : List ℕ := List.replicate (Nat.log 2 v) 0 ++ 1 :: lowBits (Nat.log 2 v) v

/-- What is written for the number `z`. -/
def tokens (z : ℕ) : List ℕ := if z < 31 then [z] else 31 :: gamma (z - 30)

theorem run_zeros (S : State) (n m : ℕ) (hS : S.mode = .zeros n) :
    run ctx S (List.replicate m 0) = { S with mode := .zeros (n + m) } := by
  induction m generalizing S n with
  | zero => cases S; simp only at hS; subst hS; rfl
  | succ m ih =>
    rw [List.replicate_succ]
    show run ctx (step ctx S 0) _ = _
    have h1 : step ctx S 0 = { S with mode := .zeros (n + 1) } := by simp [step, hS]
    rw [h1, ih _ (n + 1) rfl]
    simp only [State.mk.injEq, true_and, Mode.zeros.injEq]
    omega

theorem run_low (S : State) (r v u : ℕ) (hS : S.mode = .low r u) (hu : u = v / 2 ^ (r + 1)) :
    run ctx S (lowBits (r + 1) v) = { S with zs := S.zs ++ [v + 30], mode := .sym } := by
  induction r generalizing S u with
  | zero =>
    show step ctx S (v / 2 ^ 0 % 2) = _
    have : 2 * u + v / 2 ^ 0 % 2 = v := by rw [hu]; simp; omega
    simp [step, hS]
    simpa using this
  | succ r ih =>
    rw [lowBits]
    show run ctx (step ctx S (v / 2 ^ (r + 1) % 2)) _ = _
    have h1 : step ctx S (v / 2 ^ (r + 1) % 2) = { S with mode := .low r (2 * u + v / 2 ^ (r + 1) % 2) } := by
      simp [step, hS]
    rw [h1, ih _ _ rfl]
    rw [hu, pow_succ 2 (r + 1), ← Nat.div_div_eq_div_mul]
    omega

/-- The numbers after one more is read. -/
theorem run_token (S : State) (hS : S.mode = .sym) (z : ℕ) :
    (run ctx S (tokens z)).zs = S.zs ++ [z] ∧ (run ctx S (tokens z)).mode = .sym := by
  unfold tokens
  split_ifs with h
  · show (step ctx S z).zs = _ ∧ (step ctx S z).mode = _
    simp [step, hS, h]
  · show (run ctx (step ctx S 31) (gamma (z - 30))).zs = _ ∧ _
    have h1 : step ctx S 31 = ⟨S.zs, count ctx S 31, .zeros 0⟩ := by simp [step, hS]
    show _ ∧ (run ctx (step ctx S 31) (gamma (z - 30))).mode = _
    rw [h1, gamma, run_append, run_zeros ctx _ 0 _ rfl, zero_add]
    have hv : z - 30 ≠ 0 := by omega
    have hle := Nat.pow_log_le_self 2 hv
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (z - 30)
    generalize Nat.log 2 (z - 30) = n at hle hlt
    cases n with
    | zero =>
      have : z = 31 := by simp at hlt; omega
      subst this
      simp [run, step, lowBits]
    | succ r =>
      show (run ctx (step ctx _ 1) (lowBits (r + 1) (z - 30))).zs = _ ∧
        (run ctx (step ctx _ 1) (lowBits (r + 1) (z - 30))).mode = _
      have e : (1 : ℕ) = (z - 30) / 2 ^ (r + 1) := by
        symm
        rw [Nat.div_eq_iff (by positivity)]
        rw [pow_succ] at hlt
        omega
      rw [show step ctx (⟨S.zs, count ctx S 31, .zeros (r + 1)⟩ : State) 1 =
        ⟨S.zs, count ctx S 31, .low r 1⟩ by simp [step]]
      rw [run_low ctx _ r (z - 30) 1 rfl e]
      simp; omega

/-- **The reader finds the numbers again.** -/
theorem run_tokens (zs : List ℕ) (S : State) (hS : S.mode = .sym) :
    (run ctx S (zs.flatMap tokens)).zs = S.zs ++ zs ∧ (run ctx S (zs.flatMap tokens)).mode = .sym := by
  induction zs generalizing S with
  | nil => simp [run, hS]
  | cons z zs ih =>
    rw [List.flatMap_cons, run_append]
    obtain ⟨h1, h2⟩ := run_token ctx S hS z
    obtain ⟨h3, h4⟩ := ih _ h2
    exact ⟨by rw [h3, h1]; simp, h4⟩

/-! ### The model of the range coder -/

/-- All tables are fit for the range coder. -/
def Good (S : State) : Prop := ∀ c, (∀ i, 0 < S.tab c i) ∧ ∑ i, S.tab c i ≤ 65536

theorem good_init : Good init := fun _ => ⟨fun _ => Nat.one_pos, by show ∑ i, start i ≤ _; rw [sum_start]; norm_num⟩

theorem good_count {S : State} (h : Good S) (s : ℕ) :
    ∀ c, (∀ i, 0 < count ctx S s c i) ∧ ∑ i, count ctx S s c i ≤ 65536 := by
  intro c
  unfold count
  by_cases e : c = ctx S.zs
  · subst e
    rw [Function.update_self]
    exact ⟨bump_pos (h _).1 _, sum_bump_le (h _).2 _⟩
  · rw [Function.update_of_ne e]; exact h c

theorem good_step {S : State} (h : Good S) (s : ℕ) : Good (step ctx S s) := by
  unfold step
  split
  · split_ifs <;> exact good_count ctx h s
  · split_ifs
    · exact h
    · split <;> exact h
  · split <;> exact h

theorem good_run {S : State} (h : Good S) (l : List ℕ) : Good (run ctx S l) := by
  induction l generalizing S with
  | nil => exact h
  | cons s l ih => exact ih (good_step ctx h s)

/-- The parts of a table before the symbol `s`. -/
def below (T : Table) (s : ℕ) : ℕ := ∑ i : Fin 32, if (i : ℕ) < s then T i else 0

theorem below_add_le (T : Table) {s s' : ℕ} (hs : s < 32) (h : s < s') :
    below T s + T (Fin.ofNat 32 s) ≤ below T s' := by
  have e : ((Fin.ofNat 32 s : Fin 32) : ℕ) = s := by simp [Fin.ofNat, Nat.mod_eq_of_lt hs]
  have h1 : T (Fin.ofNat 32 s) = ∑ i : Fin 32, if i = Fin.ofNat 32 s then T i else 0 := by simp
  rw [h1, below, below, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = Fin.ofNat 32 s
  · subst hi; rw [e]; simp [h]
  · have : (i : ℕ) ≠ s := fun h' => hi (Fin.ext (by rw [e]; exact h'))
    split_ifs <;> omega

theorem below_top (T : Table) : below T 32 = ∑ i, T i := by
  unfold below; exact sum_congr rfl fun i _ => by simp [i.isLt]

/-- **The symbols and bits of a tile as a model of the range coder**: symbols by their tables, bits
one to one. -/
def hpxdModel : RangeCoder.Model ℕ where
  ok h s := match (run ctx init h).mode with
    | .sym => s < 32
    | _ => s < 2
  cum h s := match (run ctx init h).mode with
    | .sym => below ((run ctx init h).tab (ctx (run ctx init h).zs)) s
    | _ => s
  freq h s := match (run ctx init h).mode with
    | .sym => (run ctx init h).tab (ctx (run ctx init h).zs) (Fin.ofNat 32 s)
    | _ => 1
  tot h := match (run ctx init h).mode with
    | .sym => ∑ i, (run ctx init h).tab (ctx (run ctx init h).zs) i
    | _ => 2
  freq_pos h s _ := by
    have hg := good_run ctx good_init h
    split
    · exact (hg _).1 _
    · norm_num
  le_tot h s hk := by
    rcases hm : (run ctx init h).mode with _ | n | ⟨r, v⟩ <;> simp only [hm] at hk ⊢
    · rw [← below_top]; exact below_add_le _ hk hk
    all_goals omega
  tot_le h := by
    have hg := good_run ctx good_init h
    split
    · exact (hg _).2
    · norm_num
  disj h s s' hk hk' hne := by
    rcases hm : (run ctx init h).mode with _ | n | ⟨r, v⟩ <;> simp only [hm] at hk hk' ⊢
    · rcases lt_or_gt_of_ne hne with h | h
      · exact .inl (below_add_le _ hk h)
      · exact .inr (below_add_le _ hk' h)
    all_goals omega

/-! ### A whole tile -/

theorem lowBits_lt (n v : ℕ) : ∀ b ∈ lowBits n v, b < 2 := by
  induction n with
  | zero => simp [lowBits]
  | succ n ih =>
    intro b hb
    rw [lowBits, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Nat.mod_lt _ (by norm_num)
    · exact ih b hb

theorem ok_append {h l l' : List ℕ} (h1 : (hpxdModel ctx).Ok h l) (h2 : (hpxdModel ctx).Ok (h ++ l) l') :
    (hpxdModel ctx).Ok h (l ++ l') := by
  induction l generalizing h with
  | nil => simpa using h2
  | cons s l ih =>
    obtain ⟨a, b⟩ := h1
    exact ⟨a, ih b (by simpa using h2)⟩

theorem ok_of_lt_two {h l : List ℕ} (hl : ∀ b ∈ l, b < 2) : (hpxdModel ctx).Ok h l := by
  induction l generalizing h with
  | nil => trivial
  | cons s l ih =>
    refine ⟨?_, ih fun b hb => hl b (List.mem_cons_of_mem _ hb)⟩
    have := hl s List.mem_cons_self
    show (match (run ctx init h).mode with
      | .sym => s < 32
      | _ => s < 2)
    split <;> omega

theorem ok_token {h : List ℕ} (hm : (run ctx init h).mode = .sym) (z : ℕ) :
    (hpxdModel ctx).Ok h (tokens z) := by
  have key : ∀ s < 32, (hpxdModel ctx).ok h s := fun s hs => by
    show (match (run ctx init h).mode with
      | .sym => s < 32
      | _ => s < 2)
    rw [hm]; exact hs
  unfold tokens
  split_ifs with hz
  · exact ⟨key z (by omega), trivial⟩
  · refine ⟨key 31 (by norm_num), ok_of_lt_two ctx fun b hb => ?_⟩
    rw [gamma, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · rw [List.eq_of_mem_replicate hb]; norm_num
    · norm_num
    · exact lowBits_lt _ _ b hb

theorem ok_tokens (zs : List ℕ) {h : List ℕ} (hm : (run ctx init h).mode = .sym) :
    (hpxdModel ctx).Ok h (zs.flatMap tokens) := by
  induction zs generalizing h with
  | nil => trivial
  | cons z zs ih =>
    rw [List.flatMap_cons]
    refine ok_append ctx (ok_token ctx hm z) (ih ?_)
    rw [run_append]
    exact (run_token ctx _ hm z).2

/-- `out` is what is written for the numbers `zs` of a tile. -/
def Written (zs : List ℕ) (out : List ℕ) : Prop :=
  RangeCoder.Enc (hpxdModel ctx) [] (zs.flatMap tokens) 0 (2 ^ 32 - 1) out

/-- Every tile can be written. -/
theorem exists_written (zs : List ℕ) : ∃ out, Written ctx zs out :=
  RangeCoder.exists_enc _ _ _ (ok_tokens ctx zs rfl) RangeCoder.inv_start

/-- **The reader finds the symbols and bits, and from them the numbers.** -/
theorem read_of_write {zs out : List ℕ} (h : Written ctx zs out) :
    RangeCoder.Dec (hpxdModel ctx) [] (zs.flatMap tokens) 0 (2 ^ 32 - 1) out ∧
      (run ctx init (zs.flatMap tokens)).zs = zs :=
  ⟨RangeCoder.dec_of_enc _ RangeCoder.inv_start h, by simpa [init] using (run_tokens ctx zs init rfl).1⟩

/-- Two readings of the same bytes agree as far as the shorter one goes. -/
theorem dec_prefix {σ : Type*} (M : RangeCoder.Model σ) {h ss ss' : List σ} {low range : ℕ}
    {inp : List ℕ} (H : RangeCoder.Dec M h ss low range inp) (H' : RangeCoder.Dec M h ss' low range inp)
    (hl : ss.length ≤ ss'.length) : ss <+: ss' := by
  induction H generalizing ss' with
  | nil => exact List.nil_prefix
  | @cons h ss s low range l r out inp hk a b hs _ ih =>
    cases H' with
    | nil => simp at hl
    | @cons _ ss' s' _ _ l' r' out' _ hk' a' b' hs' H' =>
      have e : s = s' := by
        by_contra hne
        rcases M.disj h s s' hk hk' hne with h | h <;> omega
      subst e
      obtain ⟨rfl, rfl, rfl⟩ := RangeCoder.shift_unique hs hs'
      exact (List.prefix_cons_inj s).2 (ih H' (by simpa using hl))

/-- Every number takes at least one symbol. -/
theorem tokens_ne_nil (z : ℕ) : tokens z ≠ [] := by unfold tokens; split_ifs <;> simp

theorem flatMap_prefix {zs zs' : List ℕ} (hl : zs.length = zs'.length)
    (h : zs.flatMap tokens <+: zs'.flatMap tokens) : zs = zs' := by
  -- run the reader over both
  let c : List ℕ → Fin 12 := fun _ => 0
  obtain ⟨r, hr⟩ := h
  have key : ∀ (r : List ℕ) (S : State), S.zs <+: (run c S r).zs := by
    intro r
    induction r with
    | nil => exact fun S => List.prefix_rfl
    | cons s r ih =>
      intro S
      refine List.IsPrefix.trans ?_ (ih (step c S s))
      unfold step
      split
      · split_ifs
        · exact List.prefix_append _ _
        · exact List.prefix_rfl
      · split_ifs
        · exact List.prefix_rfl
        · split
          · exact List.prefix_append _ _
          · exact List.prefix_rfl
      · split
        · exact List.prefix_append _ _
        · exact List.prefix_rfl
  have h1 := (run_tokens c zs init rfl).1
  have h2 := (run_tokens c zs' init rfl).1
  have h3 := key r (run c init (zs.flatMap tokens))
  rw [← run_append, hr, h1, h2] at h3
  exact (by simpa [init] using h3 : zs <+: zs').eq_of_length hl

/-- **Nothing is lost**: tiles with as many heights that are written alike have the same numbers. -/
theorem write_injective {zs zs' out : List ℕ} (hl : zs.length = zs'.length)
    (h : Written ctx zs out) (h' : Written ctx zs' out) : zs = zs' := by
  have a := (read_of_write ctx h).1
  have b := (read_of_write ctx h').1
  rcases le_total (zs.flatMap tokens).length (zs'.flatMap tokens).length with e | e
  · exact flatMap_prefix hl (dec_prefix _ a b e)
  · exact (flatMap_prefix hl.symm (dec_prefix _ b a e)).symm

/-! ### Heights from the numbers -/

/-- The reader: each height is the prediction from the heights before it plus the stored step. -/
def rebuild (t : ℕ) (p : List ℤ → ℤ) (zs : List ℕ) : List ℤ :=
  zs.foldl (fun rr z => rr ++ [p rr + unzigzag z * (2 * t + 1)]) []

/-- The writer follows the reader: it predicts from the heights as they will be read. -/
noncomputable def numbers (t : ℕ) (p : List ℤ → ℤ) (rs : List ℤ) : List ℕ :=
  (rs.foldl (fun (S : List ℤ × List ℕ) r =>
    (S.1 ++ [decode t (p S.1) r], S.2 ++ [zigzag (quantum t (r - p S.1))])) ([], [])).2

theorem numbers_spec (t : ℕ) (p : List ℤ → ℤ) (rs : List ℤ) :
    List.Forall₂ (fun r k => |r - k| ≤ (t : ℤ)) rs (rebuild t p (numbers t p rs)) := by
  suffices H : ∀ rs : List ℤ, let S := rs.foldl (fun (S : List ℤ × List ℕ) r =>
      (S.1 ++ [decode t (p S.1) r], S.2 ++ [zigzag (quantum t (r - p S.1))])) ([], [])
      rebuild t p S.2 = S.1 ∧ List.Forall₂ (fun r k => |r - k| ≤ (t : ℤ)) rs S.1 by
    have := H rs
    rw [numbers, this.1]; exact this.2
  intro rs
  induction rs using List.reverseRecOn with
  | nil => exact ⟨rfl, .nil⟩
  | append_singleton rs r ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [rebuild, List.foldl_append]
      show (rebuild t p _) ++ [p (rebuild t p _) + _] = _
      rw [h1, unzigzag_zigzag]; rfl
    · exact List.rel_append h2 (.cons (abs_sub_decode_le t _ r) .nil)

/-- **No height of a tile is off by more than `t` steps**, however the neighbours predict. -/
theorem abs_sub_rebuild_le (t : ℕ) (p : List ℤ → ℤ) (rs : List ℤ) (i : ℕ) (hi : i < rs.length)
    (hi' : i < (rebuild t p (numbers t p rs)).length) :
    |rs[i] - (rebuild t p (numbers t p rs))[i]| ≤ t :=
  (List.forall₂_iff_get.1 (numbers_spec t p rs)).2 i hi hi'

theorem length_rebuild (t : ℕ) (p : List ℤ → ℤ) (rs : List ℤ) :
    (rebuild t p (numbers t p rs)).length = rs.length := (numbers_spec t p rs).length_eq.symm

end Geodesy.Elevation.Adaptive
