import Mathlib

/-!
# A range coder without carries

Symbols are written as a narrowing interval of 32-bit numbers `[low, low + range)`.  A symbol that
has `freq` of `tot` parts, after `cum` parts of others, takes that share of the interval.  When all
numbers of the interval have the same first byte, the byte is written and the rest is stretched by
`256`.  When they do not, but the interval has become shorter than `2^16`, it is cut off at the next
multiple of `2^16`, and then they do.  So no carry ever runs back into bytes already written.
(The coder is Dmitry Subbotin's; elevation tiles of the `hpxd` format use it with models that adapt.)

* `Shift`: the loop that writes bytes; `exists_shift`: it ends, `shift_unique`: in one way only.
* `Inv`: what holds between symbols: no overflow, and room for `2^16` parts.
* `enc_mem`: **the four bytes at the front of what is written from any moment on are a number of
  the interval of that moment.**
* `dec_of_enc`: a reader that follows the same steps finds every symbol.
* `dec_unique`: and it finds no others, so **what is written determines the symbols**.

The models may depend on all symbols before (`Model`), so they can adapt in any way that reader and
writer both can compute.
-/

namespace Geodesy.Elevation.RangeCoder

/-- The first four bytes as a number. -/
def head4 : List ℕ → ℕ
  | a :: b :: c :: d :: _ => a * 2 ^ 24 + b * 2 ^ 16 + c * 2 ^ 8 + d
  | _ => 0

/-- Four bytes of a number, the highest first. -/
def bytes4 (n : ℕ) : List ℕ := [n / 2 ^ 24 % 256, n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256]

theorem head4_bytes4 {n : ℕ} (h : n < 2 ^ 32) : head4 (bytes4 n) = n := by
  simp only [head4, bytes4]; omega

/-- Two 32-bit numbers have the same first byte exactly when their exclusive or is below `2^24`:
the test in programs. -/
theorem xor_lt_iff (a b : ℕ) : a ^^^ b < 2 ^ 24 ↔ a / 2 ^ 24 = b / 2 ^ 24 := by
  have h : (a ^^^ b) / 2 ^ 24 = a / 2 ^ 24 ^^^ b / 2 ^ 24 := by
    simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  rw [← Nat.div_eq_zero_iff_lt (by positivity), h, Nat.xor_eq_zero_iff]

/-- Whether the first byte is settled. -/
def Settled (low range : ℕ) : Prop := low / 2 ^ 24 = (low + range) % 2 ^ 32 / 2 ^ 24

/-- The interval cut off at the next multiple of `2^16`. -/
def cut (low : ℕ) : ℕ := (2 ^ 32 - low) % 2 ^ 16

/-- The loop between two symbols: `Shift low range out low' range'`. -/
inductive Shift : ℕ → ℕ → List ℕ → ℕ → ℕ → Prop
  | stop {low range : ℕ} : ¬Settled low range → 2 ^ 16 ≤ range → Shift low range [] low range
  | settled {low range l r : ℕ} {out : List ℕ} : Settled low range →
      Shift (low * 256 % 2 ^ 32) (range * 256) out l r →
      Shift low range (low / 2 ^ 24 :: out) l r
  | short {low range l r : ℕ} {out : List ℕ} : ¬Settled low range → range < 2 ^ 16 →
      Shift (low * 256 % 2 ^ 32) (cut low * 256) out l r →
      Shift low range (low / 2 ^ 24 :: out) l r

/-- What holds inside the loop. -/
def Pre (low range : ℕ) : Prop :=
  0 < range ∧ low + range ≤ 2 ^ 32 ∧ (low + range = 2 ^ 32 → 2 ^ 24 ≤ low)

/-- What holds between two symbols. -/
def Inv (low range : ℕ) : Prop := Pre low range ∧ 2 ^ 16 ≤ range

/-- The start: all numbers but the last. -/
theorem inv_start : Inv 0 (2 ^ 32 - 1) := by unfold Inv Pre; norm_num

/-- A settled byte: the whole interval lies under it. -/
theorem settled_spec {low range : ℕ} (h : Pre low range) (hs : Settled low range) :
    low + range < (low / 2 ^ 24 + 1) * 2 ^ 24 ∧ low * 256 % 2 ^ 32 = low * 256 - low / 2 ^ 24 * 2 ^ 32
      ∧ Pre (low * 256 % 2 ^ 32) (range * 256) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Settled at hs
  unfold Pre
  have : low + range ≠ 2 ^ 32 := fun e => by
    have := h3 e
    rw [e] at hs
    omega
  omega

/-- A cut interval: it lies under the byte too, and is part of the interval. -/
theorem short_spec {low range : ℕ} (h : Pre low range) (hs : ¬Settled low range)
    (hr : range < 2 ^ 16) :
    low + cut low = (low / 2 ^ 24 + 1) * 2 ^ 24 ∧ cut low ≤ range ∧
      low * 256 % 2 ^ 32 = low * 256 - low / 2 ^ 24 * 2 ^ 32 ∧
      Pre (low * 256 % 2 ^ 32) (cut low * 256) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Settled at hs
  unfold Pre cut
  rcases h2.lt_or_eq with h | h
  · rw [Nat.mod_eq_of_lt h] at hs
    omega
  · have := h3 h
    omega

/-- **The loop ends.** -/
theorem exists_shift {low range : ℕ} (h : Pre low range) :
    ∃ out l r, Shift low range out l r := by
  -- A cut interval ends at `2^32` and only grows.
  induction hn : (if low + range = 2 ^ 32 then 2 ^ 32 - range else 2 ^ 33 - range) using
    Nat.strong_induction_on generalizing low range with
  | _ n ih =>
    by_cases hs : Settled low range
    · obtain ⟨a, b, c⟩ := settled_spec h hs
      obtain ⟨out, l, r, H⟩ := ih _ (by
        obtain ⟨h1, h2, h3⟩ := h
        obtain ⟨c1, c2, c3⟩ := c
        have hne : low + range ≠ 2 ^ 32 := by omega
        rw [ite_eq_right hne] at hn
        split_ifs <;> omega) c rfl
      exact ⟨_, _, _, .settled hs H⟩
    · by_cases hr : 2 ^ 16 ≤ range
      · exact ⟨_, _, _, .stop hs hr⟩
      · obtain ⟨a, b, c, d⟩ := short_spec h hs (not_le.1 hr)
        obtain ⟨out, l, r, H⟩ := ih _ (by
          obtain ⟨h1, h2, h3⟩ := h
          have hc : 0 < cut low := by have := d.1; omega
          have he : low * 256 % 2 ^ 32 + cut low * 256 = 2 ^ 32 := by omega
          rw [ite_eq_left he]
          split_ifs at hn <;> omega) d rfl
        exact ⟨_, _, _, .short hs (not_le.1 hr) H⟩

/-- **In one way only**: it depends on the interval alone, which the reader knows too. -/
theorem shift_unique {low range l r l' r' : ℕ} {out out' : List ℕ} (h : Shift low range out l r)
    (h' : Shift low range out' l' r') : out = out' ∧ l = l' ∧ r = r' := by
  induction h generalizing out' l' r' with
  | stop a b =>
    cases h' with
    | stop => exact ⟨rfl, rfl, rfl⟩
    | settled c => exact absurd c a
    | short _ c => omega
  | settled a _ ih =>
    cases h' with
    | stop c => exact absurd a c
    | settled _ H => obtain ⟨rfl, h2⟩ := ih H; exact ⟨rfl, h2⟩
    | short c => exact absurd a c
  | short a b _ ih =>
    cases h' with
    | stop _ c => omega
    | settled c => exact absurd c a
    | short _ _ H => obtain ⟨rfl, h2⟩ := ih H; exact ⟨rfl, h2⟩

theorem inv_of_shift {low range l r : ℕ} {out : List ℕ} (h : Pre low range)
    (H : Shift low range out l r) : Inv l r := by
  induction H with
  | stop _ b => exact ⟨h, b⟩
  | settled a _ ih => exact ih (settled_spec h a).2.2
  | short a b _ ih => exact ih (short_spec h a b).2.2.2

/-- One more byte in front. -/
theorem head4_cons {b : ℕ} {l : List ℕ} (hl : 4 ≤ l.length) (hb : ∀ x ∈ l, x < 256) :
    head4 (b :: l) = b * 2 ^ 24 + head4 l / 256 := by
  match l, hl with
  | x :: y :: z :: w :: l, _ =>
    have hw := hb w (by simp)
    simp only [head4]
    omega

/-- The reader's step: drop the first byte, take in the next. -/
theorem head4_tail {b c : ℕ} {x y z : ℕ} {l : List ℕ} (hx : x < 256) (hy : y < 256) (hz : z < 256)
    (hc : c < 256) :
    head4 (x :: y :: z :: c :: l) = (head4 (b :: x :: y :: z :: c :: l) * 256 + c) % 2 ^ 32 := by
  simp only [head4]; omega

/-- **The number read stays in the interval** when bytes are written in front. -/
theorem mem_of_shift {low range l r : ℕ} {out rest : List ℕ} (h : Pre low range)
    (H : Shift low range out l r) (hl : 4 ≤ rest.length) (hb : ∀ x ∈ rest, x < 256)
    (hm : l ≤ head4 rest ∧ head4 rest < l + r) :
    (low ≤ head4 (out ++ rest) ∧ head4 (out ++ rest) < low + range) ∧
      ∀ x ∈ out ++ rest, x < 256 := by
  induction H with
  | stop _ _ => exact ⟨hm, hb⟩
  | @settled low range l r out a _ ih =>
    obtain ⟨s1, s2, s3⟩ := settled_spec h a
    obtain ⟨⟨i1, i2⟩, i3⟩ := ih s3 hm
    have hlen : 4 ≤ (out ++ rest).length := by rw [List.length_append]; omega
    rw [List.cons_append, head4_cons hlen i3]
    obtain ⟨h1, h2, -⟩ := h
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact i3 x hx
  | @short low range l r out a b _ ih =>
    obtain ⟨s1, s2, s3, s4⟩ := short_spec h a b
    obtain ⟨⟨i1, i2⟩, i3⟩ := ih s4 hm
    have hlen : 4 ≤ (out ++ rest).length := by rw [List.length_append]; omega
    rw [List.cons_append, head4_cons hlen i3]
    obtain ⟨h1, h2, -⟩ := h
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact i3 x hx

/-! ## Symbols -/

variable {σ : Type*}

/-- How many parts each symbol has, given the symbols before. -/
structure Model (σ : Type*) where
  /-- Which symbols can come next.  A stream may mix alphabets, such as numbers and single bits. -/
  ok : List σ → σ → Prop
  /-- The parts before those of a symbol. -/
  cum : List σ → σ → ℕ
  /-- The parts of a symbol. -/
  freq : List σ → σ → ℕ
  /-- All parts. -/
  tot : List σ → ℕ
  freq_pos : ∀ h s, ok h s → 0 < freq h s
  le_tot : ∀ h s, ok h s → cum h s + freq h s ≤ tot h
  tot_le : ∀ h, tot h ≤ 2 ^ 16
  /-- No part belongs to two symbols. -/
  disj : ∀ h s s', ok h s → ok h s' → s ≠ s' → cum h s + freq h s ≤ cum h s' ∨ cum h s' + freq h s' ≤ cum h s

variable (M : Model σ)

/-- Every symbol of the list may come where it comes. -/
def Model.Ok : List σ → List σ → Prop
  | _, [] => True
  | h, s :: ss => M.ok h s ∧ Model.Ok (h ++ [s]) ss

/-- What the writer writes for the symbols `ss` after the symbols `h`. -/
inductive Enc : List σ → List σ → ℕ → ℕ → List ℕ → Prop
  | nil {h : List σ} {low range : ℕ} : Enc h [] low range (bytes4 low)
  | cons {h ss : List σ} {s : σ} {low range l r : ℕ} {out rest : List ℕ} :
      M.ok h s → Shift (low + M.cum h s * (range / M.tot h)) (M.freq h s * (range / M.tot h)) out l r →
      Enc (h ++ [s]) ss l r rest → Enc h (s :: ss) low range (out ++ rest)

/-- What the reader finds in the bytes: at each symbol it looks for the one whose parts hold
`(number - low) / (range / tot)`. -/
inductive Dec : List σ → List σ → ℕ → ℕ → List ℕ → Prop
  | nil {h : List σ} {low range : ℕ} {inp : List ℕ} : Dec h [] low range inp
  | cons {h ss : List σ} {s : σ} {low range l r : ℕ} {out inp : List ℕ} :
      M.ok h s → M.cum h s ≤ (head4 inp - low) / (range / M.tot h) →
      (head4 inp - low) / (range / M.tot h) < M.cum h s + M.freq h s →
      Shift (low + M.cum h s * (range / M.tot h)) (M.freq h s * (range / M.tot h)) out l r →
      Dec (h ++ [s]) ss l r (inp.drop out.length) → Dec h (s :: ss) low range inp

/-- The share of a symbol is a valid interval inside the old one. -/
theorem share_spec {h : List σ} {s : σ} {low range : ℕ} (hk : M.ok h s) (hi : Inv low range) :
    0 < range / M.tot h ∧
      Pre (low + M.cum h s * (range / M.tot h)) (M.freq h s * (range / M.tot h)) ∧
      M.cum h s * (range / M.tot h) + M.freq h s * (range / M.tot h) ≤ range := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hi
  have ht : 0 < M.tot h := lt_of_lt_of_le (M.freq_pos h s hk) ((Nat.le_add_left _ _).trans (M.le_tot h s hk))
  have hq : 0 < range / M.tot h := Nat.div_pos ((M.tot_le h).trans h4) ht
  have hle : M.cum h s * (range / M.tot h) + M.freq h s * (range / M.tot h) ≤ range := by
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right _ (M.le_tot h s hk)).trans (Nat.mul_div_le range (M.tot h))
  have hf : 0 < M.freq h s * (range / M.tot h) := Nat.mul_pos (M.freq_pos h s hk) hq
  refine ⟨hq, ⟨hf, by omega, fun e => ?_⟩, hle⟩
  have := h3 (by omega)
  omega

/-- **The number at the front lies in the interval of the moment.** -/
theorem enc_mem {h ss : List σ} {low range : ℕ} {out : List ℕ} (hi : Inv low range)
    (H : Enc M h ss low range out) :
    (low ≤ head4 out ∧ head4 out < low + range) ∧ (∀ x ∈ out, x < 256) ∧ 4 ≤ out.length := by
  induction H with
  | @nil h low range =>
    obtain ⟨⟨h1, h2, -⟩, -⟩ := hi
    rw [head4_bytes4 (by omega)]
    refine ⟨by omega, fun x hx => ?_, by simp [bytes4]⟩
    simp only [bytes4, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | cons hk hs _ ih =>
    obtain ⟨-, h2, h3⟩ := share_spec M hk hi
    obtain ⟨i1, i2, i3⟩ := ih (inv_of_shift h2 hs)
    obtain ⟨⟨m1, m2⟩, m3⟩ := mem_of_shift h2 hs i3 i2 i1
    exact ⟨by omega, m3, by rw [List.length_append]; omega⟩

/-- **The reader finds every symbol.** -/
theorem dec_of_enc {h ss : List σ} {low range : ℕ} {out : List ℕ} (hi : Inv low range)
    (H : Enc M h ss low range out) : Dec M h ss low range out := by
  induction H with
  | nil => exact .nil
  | cons hk hs H ih =>
    obtain ⟨h1, h2, h3⟩ := share_spec M hk hi
    have hinv := inv_of_shift h2 hs
    obtain ⟨i1, i2, i3⟩ := enc_mem M hinv H
    obtain ⟨⟨m1, m2⟩, -⟩ := mem_of_shift h2 hs i3 i2 i1
    refine .cons hk ?_ ?_ hs ?_
    · rw [Nat.le_div_iff_mul_le h1]; omega
    · rw [Nat.div_lt_iff_lt_mul h1, Nat.add_mul]; omega
    · rw [List.drop_left]
      exact ih hinv

/-- **It finds no others.** -/
theorem dec_unique {h ss ss' : List σ} {low range : ℕ} {inp : List ℕ}
    (H : Dec M h ss low range inp) (H' : Dec M h ss' low range inp)
    (hl : ss.length = ss'.length) : ss = ss' := by
  induction H generalizing ss' with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | @cons h ss s low range l r out inp hk a b hs _ ih =>
    cases H' with
    | nil => simp at hl
    | @cons _ ss' s' _ _ l' r' out' _ hk' a' b' hs' H' =>
      have e : s = s' := by
        by_contra hne
        rcases M.disj h s s' hk hk' hne with h | h <;> omega
      subst e
      obtain ⟨rfl, rfl, rfl⟩ := shift_unique hs hs'
      rw [ih H' (by simpa using hl)]

/-- **Something is written for every list of symbols that may come.** -/
theorem exists_enc (ss : List σ) : ∀ (h : List σ) {low range : ℕ}, M.Ok h ss → Inv low range →
    ∃ out, Enc M h ss low range out := by
  induction ss with
  | nil => exact fun h _ _ _ _ => ⟨_, .nil⟩
  | cons s ss ih =>
    intro h low range ⟨hk, hks⟩ hi
    obtain ⟨-, h2, -⟩ := share_spec M (h := h) (s := s) hk hi
    obtain ⟨out, l, r, hs⟩ := exists_shift h2
    obtain ⟨rest, H⟩ := ih (h ++ [s]) hks (inv_of_shift h2 hs)
    exact ⟨_, .cons hk hs H⟩

/-- **Nothing is lost**: two lists of as many symbols that are written alike are the same. -/
theorem enc_injective {ss ss' : List σ} {out : List ℕ} (hl : ss.length = ss'.length)
    (H : Enc M [] ss 0 (2 ^ 32 - 1) out) (H' : Enc M [] ss' 0 (2 ^ 32 - 1) out) : ss = ss' :=
  dec_unique M (dec_of_enc M inv_start H) (dec_of_enc M inv_start H') hl

end Geodesy.Elevation.RangeCoder
