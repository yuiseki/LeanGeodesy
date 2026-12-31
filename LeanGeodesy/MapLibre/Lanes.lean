import LeanGeodesy.MapLibre.Blocks

/-!
# FastPFOR as version 2 of MapLibre Tile uses it

A block has 128 numbers here, of 32 or 64 bits.  They are dealt out to four or two lanes, each lane is packed on
its own, and the words of the lanes are woven together, so that a processor can work on all lanes at once.

* `lane_weave`, `weave_lane`: dealing out and weaving undo each other.
* `formTwo_good`: this form has all that is needed, so `readPacked_of` and `isPacked_exists` hold for it.
-/

namespace Geodesy.MapLibre

/-- The numbers of lane `j` out of `L`, in `m` rows. -/
def lane (L m : ℕ) (l : List ℕ) (j : ℕ) : List ℕ := (List.range m).map fun r => l.getD (r * L + j) 0

/-- The first numbers of all lanes, then the second ones, and so on. -/
def weave (L m : ℕ) (f : ℕ → List ℕ) : List ℕ := (List.range (m * L)).map fun i => (f (i % L)).getD (i / L) 0

theorem getD_map_range (n i : ℕ) (g : ℕ → ℕ) (h : i < n) : ((List.range n).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem map_getD_range (l : List ℕ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

theorem lane_weave {L m j : ℕ} {f : ℕ → List ℕ} (hj : j < L) (hf : (f j).length = m) :
    lane L m (weave L m f) j = f j := by
  rw [lane]
  conv_rhs => rw [← map_getD_range (f j), hf]
  refine List.map_congr_left fun r hr => ?_
  have hr := List.mem_range.1 hr
  have h1 : r * L + j < m * L := by nlinarith
  rw [weave, getD_map_range _ _ _ h1, Nat.mul_comm r L, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

theorem weave_lane {L m : ℕ} {l : List ℕ} (hL : 0 < L) (hl : l.length = m * L) : weave L m (lane L m l) = l := by
  rw [weave, ← hl]
  conv_rhs => rw [← map_getD_range l]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [lane, getD_map_range _ _ _ ((Nat.div_lt_iff_lt_mul hL).2 (hl ▸ hi)), Nat.div_add_mod']

theorem weave_congr {L m : ℕ} {f g : ℕ → List ℕ} (hL : 0 < L) (h : ∀ j < L, f j = g j) :
    weave L m f = weave L m g :=
  List.map_congr_left fun i _ => by rw [h _ (Nat.mod_lt _ hL)]

theorem weave_lt {L m B : ℕ} {f : ℕ → List ℕ} (hB : 0 < B) (h : ∀ j, ∀ a ∈ f j, a < B) :
    ∀ a ∈ weave L m f, a < B := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  rw [List.getD_eq_getElem?_getD]
  cases h1 : (f (i % L))[i / L]? with
  | none => exact hB
  | some b => exact h _ b (List.mem_of_getElem? h1)

theorem lane_lt {L m B : ℕ} {l : List ℕ} (hB : 0 < B) (h : ∀ a ∈ l, a < B) (j : ℕ) : ∀ a ∈ lane L m l j, a < B := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  rw [List.getD_eq_getElem?_getD]
  cases h1 : l[i * L + j]? with
  | none => exact hB
  | some b => exact h b (List.mem_of_getElem? h1)

/-! ### Words of 64 bits as two words -/

/-- Cut large words into `m` words of 32 bits each, the lowest first. -/
def cutWords (m : ℕ) (l : List ℕ) : List ℕ := l.flatMap (digitsOf (2 ^ 32) m)

/-- Join them. -/
def joinWords (m n : ℕ) (ws : List ℕ) : List ℕ :=
  match n with
  | 0 => []
  | n + 1 => ofDigitsOf (2 ^ 32) (ws.take m) :: joinWords m n (ws.drop m)

theorem joinWords_cutWords {m : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a < 2 ^ (32 * m)) :
    joinWords m l.length (cutWords m l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    have h3 := digitsOf_length (2 ^ 32) m a
    rw [List.length_cons, joinWords, cutWords, List.flatMap_cons, List.take_left' h3, List.drop_left' h3,
      ofDigitsOf_digitsOf (by rwa [← pow_mul]), ← cutWords, ih h2]

theorem cutWords_length (m : ℕ) (l : List ℕ) : (cutWords m l).length = l.length * m := by
  induction l with
  | nil => simp [cutWords]
  | cons a l ih => rw [cutWords, List.flatMap_cons, List.length_append, ← cutWords, ih, digitsOf_length,
      List.length_cons]; ring

theorem cutWords_lt (m : ℕ) (l : List ℕ) : ∀ w ∈ cutWords m l, w < 2 ^ 32 := fun w hw => by
  obtain ⟨a, -, hw⟩ := List.mem_flatMap.1 hw
  exact digitsOf_lt (by decide) _ _ w hw

/-! ### Groups of 128 -/

/-- Pack 128 numbers of `k` bits in lanes of words of `32 * m` bits. -/
def packLanes (m k : ℕ) (l : List ℕ) : List ℕ :=
  cutWords m (weave (4 / m) k fun j => digitsOf (2 ^ (32 * m)) k (ofDigitsOf (2 ^ k) (lane (4 / m) (32 * m) l j)))

/-- Unpack them. -/
def unpackLanes (m k : ℕ) (ws : List ℕ) : List ℕ :=
  let vs := joinWords m (k * (4 / m)) ws
  weave (4 / m) (32 * m) fun j => digitsOf (2 ^ k) (32 * m) (ofDigitsOf (2 ^ (32 * m)) (lane (4 / m) k vs j))

/-- The words are of 32 or 64 bits. -/
def Fine (m : ℕ) : Prop := m = 1 ∨ m = 2

theorem packLanes_length {m : ℕ} (hm : Fine m) (k : ℕ) (l : List ℕ) : (packLanes m k l).length = 4 * k := by
  rw [packLanes, cutWords_length, weave, List.length_map, List.length_range]
  rcases hm with rfl | rfl <;> omega

/-- **A group of 128 comes back from its lanes.** -/
theorem unpackLanes_packLanes {m : ℕ} (hm : Fine m) {k : ℕ} {l : List ℕ} (hl : l.length = 128)
    (h : ∀ a ∈ l, a < 2 ^ k) : unpackLanes m k (packLanes m k l) = l := by
  have hL : 0 < 4 / m := by rcases hm with rfl | rfl <;> decide
  have h1 : l.length = 32 * m * (4 / m) := by rcases hm with rfl | rfl <;> exact hl
  have h2 := weave_lt (L := 4 / m) (m := k) (Nat.two_pow_pos (32 * m))
    fun j => digitsOf_lt (Nat.two_pow_pos (32 * m)) k (ofDigitsOf (2 ^ k) (lane (4 / m) (32 * m) l j))
  have h3 := joinWords_cutWords h2
  have h0 : ∀ f, (weave (4 / m) k f).length = k * (4 / m) := fun f => by simp [weave]
  rw [h0] at h3
  rw [unpackLanes, packLanes]
  rw [h3]
  conv_rhs => rw [← weave_lane hL h1]
  refine weave_congr hL fun j hj => ?_
  rw [lane_weave (f := fun j => digitsOf (2 ^ (32 * m)) k (ofDigitsOf (2 ^ k) (lane (4 / m) (32 * m) l j))) hj
    (digitsOf_length _ _ _)]
  have h4 := lane_lt (L := 4 / m) (m := 32 * m) (Nat.two_pow_pos k) h j
  have h5 := ofDigitsOf_lt h4
  have h6 : (lane (4 / m) (32 * m) l j).length = 32 * m := by simp [lane]
  have h7 := digitsOf_ofDigitsOf h4
  rw [h6] at h5 h7
  rw [ofDigitsOf_digitsOf (h5.trans_eq (by rw [← pow_mul, ← pow_mul, Nat.mul_comm k])), h7]

/-- Pack any number of them: groups of 128 in lanes, and the rest one after the other. -/
def packGroups (m k : ℕ) (l : List ℕ) : List ℕ :=
  if _h : 128 ≤ l.length then packLanes m k (l.take 128) ++ packGroups m k (l.drop 128) else packBits k l
termination_by l.length
decreasing_by simp; omega

/-- Unpack `n` numbers. -/
def unpackGroups (m k n : ℕ) (ws : List ℕ) : List ℕ :=
  if _h : 128 ≤ n then unpackLanes m k (ws.take (4 * k)) ++ unpackGroups m k (n - 128) (ws.drop (4 * k))
  else unpackBits k n ws
termination_by n

theorem packGroups_length {m : ℕ} (hm : Fine m) (k : ℕ) (l : List ℕ) :
    (packGroups m k l).length = packedSize k l.length := by
  induction l using packGroups.induct with
  | case1 l h ih =>
    rw [packGroups, dite_eq_left h, List.length_append, ih, packLanes_length hm, List.length_drop, packedSize,
      packedSize]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    rw [hn, Nat.add_sub_cancel_left, Nat.add_mul]; omega
  | case2 l h => rw [packGroups, dite_eq_right h, packBits_length]

theorem packGroups_lt (m k : ℕ) (l : List ℕ) : ∀ w ∈ packGroups m k l, w < 2 ^ 32 := by
  induction l using packGroups.induct with
  | case1 l h ih =>
    rw [packGroups, dite_eq_left h]
    exact List.forall_mem_append.2 ⟨cutWords_lt _ _, ih⟩
  | case2 l h => rw [packGroups, dite_eq_right h]; exact packBits_lt _ _

theorem unpackGroups_packGroups {m : ℕ} (hm : Fine m) {k : ℕ} {l : List ℕ} (hk : ∀ a ∈ l, a < 2 ^ k) :
    unpackGroups m k l.length (packGroups m k l) = l := by
  induction l using packGroups.induct with
  | case1 l h ih =>
    have h1 := packLanes_length hm k (l.take 128)
    have h2 := ih fun a ha => hk a (List.mem_of_mem_drop ha)
    rw [List.length_drop] at h2
    rw [packGroups, dite_eq_left h, unpackGroups, dite_eq_left h, List.take_left' h1, List.drop_left' h1, h2,
      unpackLanes_packLanes hm (by simp; omega) fun a ha => hk a (List.mem_of_mem_take ha),
      List.take_append_drop]
  | case2 l h => rw [packGroups, dite_eq_right h, unpackGroups, dite_eq_right h, unpackBits_packBits hk]

/-- Version 2, for numbers of `32 * m` bits: blocks of 128 in lanes, and the lowest byte first. -/
def formTwo (m : ℕ) : Form where
  size := 128
  page := 512
  maps := m
  pack := packLanes m
  unpack := unpackLanes m
  packMore := packGroups m
  unpackMore := unpackGroups m
  order := id

/-- **Version 2 has all that is needed.** -/
theorem formTwo_good {m : ℕ} (hm : Fine m) : (formTwo m).Good where
  size_pos := by change 0 < 128; decide
  size_le := by change 128 ≤ 256; decide
  page_size := by change 512 * 128 = 65536; norm_num
  maps_pos := by change 0 < m; rcases hm with rfl | rfl <;> decide
  maps_le := by change m ≤ 2; rcases hm with rfl | rfl <;> decide
  pack_length k l _ _ := by
    change (packLanes m k l).length = 128 * k / 32
    rw [packLanes_length hm]; omega
  pack_lt _ _ := cutWords_lt _ _
  unpack_pack _ _ _ h h' := unpackLanes_packLanes hm h h'
  more_length k l _ := packGroups_length hm k l
  more_lt := packGroups_lt m
  unpack_more _ _ _ h := unpackGroups_packGroups hm h
  order_order _ := rfl
  order_length _ := rfl

end Geodesy.MapLibre
