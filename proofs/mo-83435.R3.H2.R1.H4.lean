-- Credit: @GusEllerm
-- Adapted and ported from OpenAI's openai/math repository (Apache License, Version 2.0):
--   https://github.com/openai/math (commit 0364b3e06d1c3b91010358658966a9ae79491f15)
--   lean/OAI/NumberTheory/Transcendence/Tensor/{Diagonal,Tropical,Robust}/*.lean
-- Copyright OpenAI. Licensed under the Apache License, Version 2.0:
--   https://www.apache.org/licenses/LICENSE-2.0
-- Distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
-- Modifications: flattened into a single OMA step proof, delinted (removed module/public/
-- attribute/local notation/syntax/set_option/docstrings; expanded diag_bound into explicit
-- BoundCore proof terms), ported to Lean v4.33.1, and bridged to the step target.

import OMAReductions.R_mo_83435_R3_H2_R1


section
namespace OAI.NumberTheory.Transcendence.Batcher

section Network

abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

private theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end Network

section Perm

variable {α : Type*}

theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end Perm

section Pulse

def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [if_pos (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega

end Pulse

section Correct

private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

private def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega

private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl

theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]

private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))

theorem sort_antitone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Antitone (sort b false x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b false x j ≤ a)
  have hmap := sort_map cut (cut_mono _) b false x
  obtain ⟨k, _, hbits⟩ := sort_bits b false (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hi.mpr (lt_of_le_of_lt hij hj)

end Correct

section Routing

def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

theorem partner_ne (j x : ℕ) : partner j x ≠ x := by
  intro heq
  have h := congrArg (fun y ↦ x ^^^ y) heq
  simp [partner] at h

theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

end Routing

section Layers

variable {α : Type*}

def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]

@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega

variable [LinearOrder α]

def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [if_pos (by have := Nat.two_pow_pos k; omega)]

private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    if_neg (by omega)]

theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

end Layers

theorem phaseDirection_eq (a i : ℕ) : phaseDirection a i = !(i.testBit a) := by
  simp [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not]

theorem lt_partner_iff (j i : ℕ) : i < partner j i ↔ i.testBit j = false := by
  have h : (partner j i).testBit j = !(i.testBit j) := by
    simp [partner]
  have h' (k : ℕ) (hk : j < k) : i.testBit k = (partner j i).testBit k := by
    simp [partner, hk.ne]
  constructor
  · intro hi
    by_contra! hj
    simp at hj
    exact hi.asymm (Nat.lt_of_testBit j (by simp [h, hj]) hj (fun k hk => (h' k hk).symm))
  · intro hj
    exact Nat.lt_of_testBit j hj (by simp [h, hj]) h'

variable {α : Type*} [LinearOrder α]

theorem comparatorLayer_eq (j a : ℕ) (x : ℕ → α) (i : ℕ) :
    comparatorLayer j (phaseDirection a) x i =
      if i.testBit j = i.testBit a then min (x i) (x (partner j i))
      else max (x i) (x (partner j i)) := by
  unfold comparatorLayer
  simp only [phaseDirection_eq, lt_partner_iff, lower, upper]
  cases i.testBit j <;> cases i.testBit a <;> simp [min_comm, max_comm]

structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ

variable {b : ℕ}

def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩

def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)

def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b

def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i

theorem advance_firstBlock (l : Layer b) (x : ℕ → α) :
    advance (firstBlock b x) l =
      firstBlock b (comparatorLayer l.j (phaseDirection l.a) x) := by
  funext i
  simp [advance, firstBlock, Layer.minSel, comparatorLayer_eq, xorBit]

def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)

@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]

theorem strides_fold (a k : ℕ) (h : k ≤ b) (x : ℕ → α) :
    (strides b a k h).foldl advance (firstBlock b x) =
      firstBlock b (runStrides k (phaseDirection a) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [strides, List.foldl_cons, advance_firstBlock, ih]
    rfl

def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h

theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

theorem phases_fold (a : ℕ) (h : a ≤ b) (x : ℕ → α) :
    (phases b a h).foldl advance (firstBlock b x) = firstBlock b (runPhases a x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.foldl_append, ih, strides_fold]
    rfl

def layers (b : ℕ) : List (Layer b) := phases b b le_rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _

theorem layers_fold (x : Wires b α) :
    (layers b).foldl advance x = sort b true x := by
  let y (i : ℕ) := if h : i < 2 ^ b then x ⟨i,h⟩ else x 0
  have hx : x = firstBlock b y := by funext i; simp [firstBlock,y,i.isLt]
  rw [hx, layers, phases_fold]
  have hb (z : ℕ → α) : block b 0 z = firstBlock b z := by
    funext i; simp [block,firstBlock]
  simpa [hb] using block_runPhases b 0 y

def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x

@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]

@[simp] theorem logbook_last (x : Wires b α) :
    logbook x (Fin.last _) = sort b true x := by simp [logbook, layers_fold]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

theorem eq_logbook_iff (x : Wires b α) (w : Fin ((layers b).length + 1) → Wires b α) :
    w = logbook x ↔ w 0 = x ∧
      ∀ i : Fin (layers b).length, w i.succ = advance (w i.castSucc) ((layers b).get i) := by
  constructor
  · rintro rfl
    exact ⟨logbook_first x, logbook_succ x⟩
  · rintro ⟨h₀,h⟩
    funext j
    induction j using Fin.induction with
    | zero => simp [h₀]
    | succ i ih => rw [h,logbook_succ,ih]

end OAI.NumberTheory.Transcendence.Batcher
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}

abbrev Pos (b : ℕ) := Fin (2 ^ b)

abbrev Block (h : ℕ) (α : Type) := Pos h → α

abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c

theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)

theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))

def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)

def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm

theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩

theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]

def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [if_pos hj]; exact Bit.const _
  · simp only [if_neg hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _

abbrev Dir (s : Scale) := Option (Fin s.L)

def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)

theorem look_none (p : s.pid) : look p none = p := rfl

abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p

def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)

theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)

theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h

theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)

structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))

namespace Net

def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)

variable (N : Net (s.L+h) α)

abbrev Trace := Fin (N.depth+1) → Block h α

abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)

def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))

def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)

theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]

theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)

def last (v : N.Trace) : Block h α := v (Fin.last _)

theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl

def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1

variable {c : Codec α}

theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)

def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))

theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))

end Net

def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i

section
variable [LinearOrder α]

private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x

theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _

theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..

theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq

theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))

theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp

def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i

theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]

theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))

end

def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

namespace Shift

open Classical

private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false

private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)

private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]

private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']

private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]

private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm

private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]

end Shift

open Shift

open Classical in
def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl

theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl

theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)

private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩

theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf

theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
deriving BEq, DecidableEq, Repr, Inhabited

def dom (a b : G) : Bool :=
  decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < 10 ^ 5000 ∧ a.t < 10 ^ 5000 ∧ a.c ≤ 10 ^ 5000 ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < 10 ^ 5000 ∧ a.c ≤ 10 ^ 5000 ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ 10 ^ 5000 ∨
          a.t = b.t ∧ a.c < b.c))))

noncomputable section

variable (s : Scale)

def evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  ⟨Classical.choose (⟨fun g => g.c * s.T^g.t * s.B g.b * s.N^g.n, fun _ => rfl⟩ :
    ∃ f : G → ℕ, ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n),
   Classical.choose_spec (⟨fun g => g.c * s.T^g.t * s.B g.b * s.N^g.n, fun _ => rfl⟩ :
    ∃ f : G → ℕ, ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n)⟩

def v (g : G) : ℕ := (evalBundle s).val g

theorem v_eq (g : G) : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  (evalBundle s).property g

private theorem jump {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j) :
    x * z^i < y * z^j := by
  have hz : 0 < z := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy

private theorem jumpB {x y i j : ℕ} (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  convert jump h hy hij using 1 <;> rw [← s.B_mul, Nat.one_mul]

private theorem auxT {t c : ℕ} (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t < s.B 1 := by
  have h := jump (hc.trans_lt s.horizon_lt_T) (Nat.zero_lt_one) (ht.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.T_small

private theorem auxN {t c b : ℕ} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N := by
  have h := jumpB s (auxT s ht hc) (Nat.zero_lt_one) (hb.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.B_far_lt_N

theorem lt_of_dom (a b : G) (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq, ← horizon_eq] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · rw [hac, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hbt

theorem v_lit (c : ℕ) : c = v s ⟨0,0,0,c⟩ := by simp [v_eq, s.B_zero]
theorem v_T : s.T = v s ⟨0,0,1,1⟩ := by simp [v_eq, s.B_zero]
theorem v_B (b : ℕ) : s.B b = v s ⟨0,b,0,1⟩ := by simp [v_eq]
theorem v_N : s.N = v s ⟨1,0,0,1⟩ := by simp [v_eq, s.B_zero]

def G.mul (a b : G) : G :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩

theorem v_mul (a b : G) : v s (a.mul b) = v s a * v s b := by
  simp only [v_eq, G.mul, s.B_add, Nat.pow_add]
  ac_rfl

def G.pow (a : G) (k : ℕ) : G :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩

theorem v_pow (a : G) (k : ℕ) : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]

def G.coef (a : G) (c : ℕ) : G :=
  ⟨a.n,a.b,a.t,c⟩

theorem v_add (a : G) (p q : ℕ) :
    v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]

def R (up : Bool) (x y : ℕ) : Prop :=
  cond up (x ≤ y) (y ≤ x)

theorem R_of_eq (up : Bool) (x y : ℕ) (h : x = y) : R up x y := by
  cases up
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_eq h

theorem R_trans (up : Bool) (x y z : ℕ) (h : R up x y) (h' : R up y z) : R up x z := by
  cases up
  · exact Nat.le_trans h' h
  · exact Nat.le_trans h h'

theorem R_mul (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) := by
  rw [v_mul]
  cases up <;> exact Nat.mul_le_mul h h'

theorem R_pow (up : Bool) (x k : ℕ) (a : G)
    (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) := by
  rw [v_pow]
  cases up <;> exact Nat.pow_le_pow_left h _

theorem R_add (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (v s (a.coef p))) (h' : R up y (v s (a.coef q))) :
    R up (x+y) (v s (a.coef (p+q))) := by
  rw [v_add]
  cases up <;> exact Nat.add_le_add h h'

theorem v_zero (a : G) : 0 = v s (a.coef 0) := by simp [v_eq,G.coef]

theorem R_two (up : Bool) (x y : ℕ) (h : R up x y) : R up (2^x) (2^y) := by
  cases up <;> exact Nat.pow_le_pow_right (by decide) h

theorem L_mul (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (2^(v s (a.coef p)))) (h' : R up y (2^(v s (a.coef q)))) :
    R up (x*y) (2^(v s (a.coef (p+q)))) := by
  rw [v_add, Nat.pow_add]
  cases up <;> exact Nat.mul_le_mul h h'

theorem L_pow (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos (by decide)
  cases up
  · exact Nat.le_trans (Nat.pow_le_pow_right pos h') (Nat.pow_le_pow_left h _)
  · exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos h')

theorem L_add (x y p : ℕ) (h : x ≤ 2^p) (h' : y ≤ 2^p) : x+y ≤ 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h h'

theorem L_N : s.N = 2^(v s ⟨0,1000000,0,1⟩) := by
  rw [← v_B]
  rfl

theorem L_B (b : ℕ) : s.B b = 2^(v s ⟨0,0,1,b⟩) := by
  simp [v_eq,s.B_zero]; exact s.B_eq b

theorem L_T : s.T ≤ 2^(v s ⟨0,0,1,1⟩) := by
  rw [← v_T]
  exact Nat.le_of_lt Nat.lt_two_pow_self

theorem L_T_lo : 2^(v s ⟨0,0,0,0⟩) ≤ s.T := by
  rw [← v_lit, Nat.pow_zero]
  exact s.T_pos

theorem L_lit_lo (x z : ℕ)
    (h : decide (2^z ≤ x) = true) : 2^(v s ⟨0,0,0,z⟩) ≤ x := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem L_lit_hi (x z : ℕ)
    (h : decide (x ≤ 2^z) = true) : x ≤ 2^(v s ⟨0,0,0,z⟩) := by
  rw [← v_lit]
  exact of_decide_eq_true h

theorem L_lit_hi' (x : ℕ) : x ≤ 2^(v s ⟨0,0,0,x⟩) := by
  rw [← v_lit]
  exact Nat.lt_two_pow_self.le

theorem le_of_zeros (a b : G) :
    v s (a.coef 0) ≤ v s (b.coef 0) := by rw [← v_zero, ← v_zero]


theorem v_lit_k (x c : ℕ) (h : decide (x = c) = true) : x = v s ⟨0,0,0,c⟩ := (of_decide_eq_true h) ▸ v_lit s c
theorem v_B_k (i b : ℕ) (h : decide (i = b) = true) : s.B i = v s ⟨0,b,0,1⟩ := (of_decide_eq_true h) ▸ v_B s b
theorem L_B_k (i b : ℕ) (h : decide (i = b) = true) : s.B i = 2^(v s ⟨0,0,1,b⟩) := (of_decide_eq_true h) ▸ L_B s b
theorem R_mul_k (up : Bool) (x y : ℕ) (a b c : G) (hc : decide (a.mul b = c) = true)
    (h : R up x (v s a)) (h' : R up y (v s b)) : R up (x*y) (v s c) :=
  (of_decide_eq_true hc) ▸ R_mul s up x y a b h h'
theorem R_pow_k (up : Bool) (x k : ℕ) (a c : G) (hc : decide (a.pow k = c) = true)
    (h : R up x (v s a)) : R up (x^k) (v s c) :=
  (of_decide_eq_true hc) ▸ R_pow s up x k a h
theorem R_add_k2 (up : Bool) (x y : ℕ) (a b c : G) (p q : ℕ)
    (ha : decide (a.coef p = a) = true) (hb : decide (a.coef q = b) = true)
    (hc : decide (a.coef (p+q) = c) = true)
    (h : R up x (v s a)) (h' : R up y (v s b)) : R up (x+y) (v s c) := by
  have h1 : R up x (v s (a.coef p)) := (of_decide_eq_true ha).symm ▸ h
  have h2 : R up y (v s (a.coef q)) := (of_decide_eq_true hb).symm ▸ h'
  exact (of_decide_eq_true hc) ▸ R_add s up x y a p q h1 h2
theorem L_mul_k2 (up : Bool) (x y : ℕ) (a b c : G) (p q : ℕ)
    (ha : decide (a.coef p = a) = true) (hb : decide (a.coef q = b) = true)
    (hc : decide (a.coef (p+q) = c) = true)
    (h : R up x (2^(v s a))) (h' : R up y (2^(v s b))) : R up (x*y) (2^(v s c)) := by
  have h1 : R up x (2^(v s (a.coef p))) := (of_decide_eq_true ha).symm ▸ h
  have h2 : R up y (2^(v s (a.coef q))) := (of_decide_eq_true hb).symm ▸ h'
  exact (of_decide_eq_true hc) ▸ L_mul s up x y a p q h1 h2
theorem L_pow_k (up : Bool) (x y : ℕ) (a b c : G) (hc : decide (a.mul b = c) = true)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) : R up (x^y) (2^(v s c)) :=
  (of_decide_eq_true hc) ▸ L_pow s up x y a b h h'
theorem le_of_zeros_k (a b : G) (ha : decide (a.c = 0) = true) (hb : decide (b.c = 0) = true) :
    v s a ≤ v s b := by
  have h1 : a = a.coef 0 := by cases a; simp [G.coef]; exact of_decide_eq_true ha
  have h2 : b = b.coef 0 := by cases b; simp [G.coef]; exact of_decide_eq_true hb
  rw [h1, h2]; exact le_of_zeros s a b

theorem v_B_eq (i b : ℕ) (h : i = b) : s.B i = v s ⟨0,b,0,1⟩ := h ▸ v_B s b
theorem L_B_eq (i b : ℕ) (h : i = b) : s.B i = 2^(v s ⟨0,0,1,b⟩) := h ▸ L_B s b
theorem two_lt {a b : ℕ} : a < b → 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide)

end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host


open Codec
variable (s : Scale)

def span := s.B (10^610)

def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

abbrev Amt := Signed (span s)
abbrev amtCodec : Codec (Amt s) := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _

theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide

def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d

theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := if_neg h

def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h

theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))

end Letter

instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom

theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]

theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]

namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩

private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm

private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := if_neg hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]

private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := if_pos hi
    omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm

private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm

private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩

theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := if_neg hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩

end Running

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]

theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl

theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl

theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩

end
end Cargo

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (1 + span s) 1 { n := 0, b := (10 ^ 610), t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 (span s) { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 610), t := 0, c := 3 } { n := 0, b := (10 ^ 611), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 611)) (BoundCore.v s { n := 0, b := (10 ^ 611), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 611) (10 ^ 611) (by decide +kernel))))))

theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact (Nat.le_trans (BoundCore.R_add_k2 s true (3 * (s.B (10 ^ 611) + (3 * ((2 + 3) * 3 + s.L) + 5))) 5 { n := 0, b := (10 ^ 611), t := 0, c := 6 } { n := 0, b := (10 ^ 611), t := 0, c := 1 } { n := 0, b := (10 ^ 611), t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true 3 (s.B (10 ^ 611) + (3 * ((2 + 3) * 3 + s.L) + 5)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 611), t := 0, c := 2 } { n := 0, b := (10 ^ 611), t := 0, c := 6 } (by decide +kernel) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 611)) (3 * ((2 + 3) * 3 + s.L) + 5) { n := 0, b := (10 ^ 611), t := 0, c := 1 } { n := 0, b := (10 ^ 611), t := 0, c := 1 } { n := 0, b := (10 ^ 611), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 611)) (BoundCore.v s { n := 0, b := (10 ^ 611), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 611) (10 ^ 611) (by decide +kernel))) (BoundCore.R_trans true (3 * ((2 + 3) * 3 + s.L) + 5) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 7 }) (BoundCore.v s { n := 0, b := (10 ^ 611), t := 0, c := 1 }) (BoundCore.R_add_k2 s true (3 * ((2 + 3) * 3 + s.L)) 5 { n := 0, b := 1000000, t := 0, c := 6 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true 3 ((2 + 3) * 3 + s.L) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 6 } (by decide +kernel) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (BoundCore.R_add_k2 s true ((2 + 3) * 3) s.L { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true ((2 + 3) * 3) (BoundCore.v s { n := 0, b := 0, t := 0, c := 15 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (2 + 3) 3 { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 15 } (by decide +kernel) (BoundCore.R_add_k2 s true 2 3 { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 5 } 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel)))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 15 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit_k s 5 5 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 7 } { n := 0, b := (10 ^ 611), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 611), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit_k s 5 5 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 611), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 611), t := 0, c := 7 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel))))))

theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (7 * span s) 37 { n := 0, b := (10 ^ 610), t := 0, c := 7 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 8 } 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true 7 (span s) { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 7 } (by decide +kernel) (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit_k s 7 7 (by decide +kernel))) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))) (BoundCore.R_trans true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit_k s 37 37 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 610), t := 0, c := 8 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel))))))

theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 612) + s.B (10 ^ 612)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 2 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 612)) (s.B (10 ^ 612)) { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel))) (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 612), t := 0, c := 3 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel))))))

namespace Cargo

theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (7 * accBits s) 37 { n := 0, b := (10 ^ 610), t := 0, c := 14 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 15 } 14 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true 7 (accBits s) { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := (10 ^ 610), t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 14 } (by decide +kernel) (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit_k s 7 7 (by decide +kernel))) (BoundCore.R_add_k2 s true (b s) (span s) { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))))) (BoundCore.R_trans true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit_k s 37 37 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 610), t := 0, c := 15 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel))))))

theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 613) + s.B (10 ^ 613)) 1 { n := 0, b := (10 ^ 613), t := 0, c := 2 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 613)) (s.B (10 ^ 613)) { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel))) (BoundCore.R_of_eq true (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 613), t := 0, c := 3 } { n := 0, b := (10 ^ 614), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 614)) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 614) (10 ^ 614) (by decide +kernel))))))

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) := by
  have h1 : ((sortNet s).traceCodec (letterCodec s)).Fast w (s.B (peak-gap/25)) :=
    ((sortNet s).fast_trace (fast_letter s w)).mono (by rw [pow_ch]; simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_mul_k s true ((sortNet s).depth + 1) (s.B (10 ^ 1000 - 10 ^ 900 / 20) * (s.B (10 ^ 613) + 1) + 1) { n := 0, b := 2000000, t := 0, c := 5 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613 + 2000000)), t := 0, c := 15 } (by decide +kernel) (BoundCore.R_add_k2 s true (sortNet s).depth 1 { n := 0, b := 2000000, t := 0, c := 4 } { n := 0, b := 2000000, t := 0, c := 1 } { n := 0, b := 2000000, t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (sortNet s).depth (b s ^ 2) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 4 }) (sort_depth s) (BoundCore.R_pow_k s true (b s) 2 { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 2000000, t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 2000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * (s.B (10 ^ 613) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (s.B (10 ^ 613) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 613)) 1 { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613 + 2000000)), t := 0, c := 15 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 25) (10 ^ 1000 - 10 ^ 900 / 25) (by decide +kernel))))))
  have h2 : (blockCodec (ch s) (accCodec s)).Fast w (s.B (peak-gap/25)) :=
    (fast_pi_fin _ (fast_acc s w)).mono (by rw [pow_ch]; simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (s.B (10 ^ 613) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 613)) 1 { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 2 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 25) (10 ^ 1000 - 10 ^ 900 / 25) (by decide +kernel))))))
  have h3 : ((shiftNet s).traceCodec (bundleCodec s)).Fast w (s.B (peak-gap/25)) :=
    ((shiftNet s).fast_trace (fast_bundle s w)).mono (by rw [pow_ch]; simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_mul_k s true ((shiftNet s).depth + 1) (s.B (10 ^ 1000 - 10 ^ 900 / 20) * (s.B (10 ^ 614) + 1) + 1) { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 9 } (by decide +kernel) (BoundCore.R_add_k2 s true (shiftNet s).depth 1 { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (shiftNet s).depth (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (sh_depth s) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * (s.B (10 ^ 614) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (s.B (10 ^ 614) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (10 ^ 614), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 614)) 1 { n := 0, b := (10 ^ 614), t := 0, c := 1 } { n := 0, b := (10 ^ 614), t := 0, c := 1 } { n := 0, b := (10 ^ 614), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 614)) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 614) (10 ^ 614) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 614), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 9 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 25) (10 ^ 1000 - 10 ^ 900 / 25) (by decide +kernel))))))
  exact (h1.prod (h2.prod h3)).mono (by simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 25) + (s.B (10 ^ 1000 - 10 ^ 900 / 25) + s.B (10 ^ 1000 - 10 ^ 900 / 25) + 1)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 4 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (s.B (10 ^ 1000 - 10 ^ 900 / 25) + s.B (10 ^ 1000 - 10 ^ 900 / 25) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 3 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 4 } 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 25) (10 ^ 1000 - 10 ^ 900 / 25) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 25) + s.B (10 ^ 1000 - 10 ^ 900 / 25)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 2 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (s.B (10 ^ 1000 - 10 ^ 900 / 25)) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 25) (10 ^ 1000 - 10 ^ 900 / 25) (by decide +kernel))) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 25)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 25) (10 ^ 1000 - 10 ^ 900 / 25) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 25), t := 0, c := 5 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 30), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 30)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 30), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 30) (10 ^ 1000 - 10 ^ 900 / 30) (by decide +kernel))))))

end Cargo
end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl

theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)

theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff

namespace Cargo

theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (((addrCodec s).len + 3) * (1 + 1 + 3) + ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 26 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 27 } 26 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (((addrCodec s).len + 3) * (1 + 1 + 3)) ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1) { n := 0, b := (10 ^ 612), t := 0, c := 10 } { n := 0, b := (10 ^ 612), t := 0, c := 16 } { n := 0, b := (10 ^ 612), t := 0, c := 26 } 10 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true ((addrCodec s).len + 3) (1 + 1 + 3) { n := 0, b := (10 ^ 612), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 612), t := 0, c := 10 } (by decide +kernel) (BoundCore.R_add_k2 s true (addrCodec s).len 3 { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (addrCodec s).len (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (1 + 1) 3 { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 5 } 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 1 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel)))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))))) (BoundCore.R_add_k2 s true ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 15 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 16 } 15 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true ((addrCodec s).len * (1 + 1 + 2)) (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) { n := 0, b := (10 ^ 612), t := 0, c := 4 } { n := 0, b := (10 ^ 612), t := 0, c := 11 } { n := 0, b := (10 ^ 612), t := 0, c := 15 } 4 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (addrCodec s).len (1 + 1 + 2) { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (10 ^ 612), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_trans true (addrCodec s).len (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel)))) (BoundCore.R_add_k2 s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 4 } 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 1 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_add_k2 s true (((amtCodec s).len + 3) * (1 + 1 + 3)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 10 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 11 } 10 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true ((amtCodec s).len + 3) (1 + 1 + 3) { n := 0, b := (10 ^ 612), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 612), t := 0, c := 10 } (by decide +kernel) (BoundCore.R_add_k2 s true (amtCodec s).len 3 { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (amtCodec s).len (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (fast_amt s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (1 + 1) 3 { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 5 } 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 1 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel)))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 612), t := 0, c := 27 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel))))))
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable {p : σ → s.pid}

open Classical

theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true ((s.L + ch s) * (1 + 2) + ((addrCodec s).len * (1 + 1 + 2) + 1)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 6 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true ((s.L + ch s) * (1 + 2)) ((addrCodec s).len * (1 + 1 + 2) + 1) { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 5 } { n := 0, b := (10 ^ 612), t := 0, c := 6 } 1 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true ((s.L + ch s) * (1 + 2)) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_mul_k s true (s.L + ch s) (1 + 2) { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 6 } (by decide +kernel) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true 1 2 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 6 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true ((addrCodec s).len * (1 + 1 + 2)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 4 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (addrCodec s).len (1 + 1 + 2) { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (10 ^ 612), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_trans true (addrCodec s).len (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (fast_addr s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel)))) (BoundCore.R_add_k2 s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 4 } 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 1 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 612), t := 0, c := 7 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel))))))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10 ^ 615) + 0 + 1 + 1) + 2) + 2) + (s.B (10 ^ 615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1)) 1 { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 89 } { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 1 } { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 90 } 89 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10 ^ 615) + 0 + 1 + 1) + 2) + 2)) (s.B (10 ^ 615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 88 } { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 1 } { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 89 } 88 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true ((accBits s).succ + 2) (1 + (accBits s + 1 + 2) * (1 + (s.B (10 ^ 615) + 0 + 1 + 1) + 2) + 2) { n := 0, b := (10 ^ 610), t := 0, c := 4 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 22 } { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 88 } (by decide +kernel) (BoundCore.R_add_k2 s true (accBits s).succ 2 { n := 0, b := (10 ^ 610), t := 0, c := 3 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (accBits s) 1 { n := 0, b := (10 ^ 610), t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (b s) (span s) { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (1 + (accBits s + 1 + 2) * (1 + (s.B (10 ^ 615) + 0 + 1 + 1) + 2)) 2 { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 21 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 1 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 22 } 21 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 ((accBits s + 1 + 2) * (1 + (s.B (10 ^ 615) + 0 + 1 + 1) + 2)) { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 1 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 20 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 21 } 1 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (accBits s + 1 + 2) (1 + (s.B (10 ^ 615) + 0 + 1 + 1) + 2) { n := 0, b := (10 ^ 610), t := 0, c := 4 } { n := 0, b := (10 ^ 615), t := 0, c := 5 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 20 } (by decide +kernel) (BoundCore.R_add_k2 s true (accBits s + 1) 2 { n := 0, b := (10 ^ 610), t := 0, c := 3 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (accBits s) 1 { n := 0, b := (10 ^ 610), t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (b s) (span s) { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (1 + (s.B (10 ^ 615) + 0 + 1 + 1)) 2 { n := 0, b := (10 ^ 615), t := 0, c := 4 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 (s.B (10 ^ 615) + 0 + 1 + 1) { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 3 } { n := 0, b := (10 ^ 615), t := 0, c := 4 } 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true (s.B (10 ^ 615) + 0 + 1) 1 { n := 0, b := (10 ^ 615), t := 0, c := 2 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 615) + 0) 1 { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 615)) 0 { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 0 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 615), t := 0, c := 0 } (by decide +kernel) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (100001 * 10 ^ 610), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true (s.B (10 ^ 615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 1 }) (BoundCore.R_add_k2 s true (s.B (10 ^ 615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1)) 1 { n := 0, b := (10 ^ 615), t := 0, c := 2 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 615)) ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel))) (BoundCore.R_trans true ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 19 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_add_k2 s true ((accBits s + 3) * (1 + (1 + 1) + 3)) 1 { n := 0, b := (10 ^ 610), t := 0, c := 18 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 19 } 18 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (accBits s + 3) (1 + (1 + 1) + 3) { n := 0, b := (10 ^ 610), t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := (10 ^ 610), t := 0, c := 18 } (by decide +kernel) (BoundCore.R_add_k2 s true (accBits s) 3 { n := 0, b := (10 ^ 610), t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (b s) (span s) { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (1 + (1 + 1)) 3 { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 6 } 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 (1 + 1) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_add_k2 s true 1 1 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 610), t := 0, c := 19 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 615), t := 0, c := 3 } { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (100002 * 10 ^ 610), t := 0, c := 90 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel))))))

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  have hsort' : Test w S (s.B (10^1015)) _ := hsort.mono (by
    unfold Net.testCost; rw [pow_ch]; simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + (sortNet s).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10 ^ 615) + 3) + 2) + 1) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 29 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 30 } 29 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1)) ((sortNet s).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10 ^ 615) + 3) + 2) + 1) + 1)) { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 28 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 29 } 1 28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1)) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 5 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 1 }) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) ((letterCodec s).len * (1 + 1 + 2) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 5 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 5 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true ((letterCodec s).len * (1 + 1 + 2)) 1 { n := 0, b := (10 ^ 613), t := 0, c := 4 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (letterCodec s).len (1 + 1 + 2) { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (10 ^ 613), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_trans true (letterCodec s).len (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (fast_letter s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel)))) (BoundCore.R_add_k2 s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 4 } 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 1 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 613), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 613)), t := 0, c := 5 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (sortNet s).depth (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10 ^ 615) + 3) + 2) + 1) + 1) { n := 0, b := 2000000, t := 0, c := 4 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613)), t := 0, c := 7 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 28 } (by decide +kernel) (BoundCore.R_trans true (sortNet s).depth (b s ^ 2) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 4 }) (sort_depth s) (BoundCore.R_pow_k s true (b s) 2 { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 2000000, t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10 ^ 615) + 3) + 2) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613)), t := 0, c := 6 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613)), t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) ((letterCodec s).len * (1 + (4 * 1 + s.B (10 ^ 615) + 3) + 2) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (101 * 10 ^ 613), t := 0, c := 6 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613)), t := 0, c := 6 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true ((letterCodec s).len * (1 + (4 * 1 + s.B (10 ^ 615) + 3) + 2)) 1 { n := 0, b := (101 * 10 ^ 613), t := 0, c := 5 } { n := 0, b := (101 * 10 ^ 613), t := 0, c := 1 } { n := 0, b := (101 * 10 ^ 613), t := 0, c := 6 } 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (letterCodec s).len (1 + (4 * 1 + s.B (10 ^ 615) + 3) + 2) { n := 0, b := (10 ^ 613), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 5 } { n := 0, b := (101 * 10 ^ 613), t := 0, c := 5 } (by decide +kernel) (BoundCore.R_trans true (letterCodec s).len (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (fast_letter s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 613)) (BoundCore.v s { n := 0, b := (10 ^ 613), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 613) (10 ^ 613) (by decide +kernel)))) (BoundCore.R_add_k2 s true (1 + (4 * 1 + s.B (10 ^ 615) + 3)) 2 { n := 0, b := (10 ^ 615), t := 0, c := 4 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 (4 * 1 + s.B (10 ^ 615) + 3) { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 3 } { n := 0, b := (10 ^ 615), t := 0, c := 4 } 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true (4 * 1 + s.B (10 ^ 615)) 3 { n := 0, b := (10 ^ 615), t := 0, c := 2 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (4 * 1) (s.B (10 ^ 615)) { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (4 * 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_mul_k s true 4 1 { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } (by decide +kernel) (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit_k s 4 4 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (101 * 10 ^ 613), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (101 * 10 ^ 613), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613)), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (101 * 10 ^ 613 + 2000000)), t := 0, c := 30 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1015)) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1015) (10 ^ 1015) (by decide +kernel))))))
  have hshift' : Test w S (s.B (10^1015)) _ := hshift.mono (by
    unfold Net.testCost; rw [pow_ch]; simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + (shiftNet s).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 27 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 28 } 27 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1)) ((shiftNet s).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1)) { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 26 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 27 } 1 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1)) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 5 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 1 }) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) ((bundleCodec s).len * (1 + 1 + 2) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (10 ^ 614), t := 0, c := 5 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 5 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true ((bundleCodec s).len * (1 + 1 + 2)) 1 { n := 0, b := (10 ^ 614), t := 0, c := 4 } { n := 0, b := (10 ^ 614), t := 0, c := 1 } { n := 0, b := (10 ^ 614), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (bundleCodec s).len (1 + 1 + 2) { n := 0, b := (10 ^ 614), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (10 ^ 614), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_trans true (bundleCodec s).len (s.B (10 ^ 614)) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (fast_bundle s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 614)) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 614) (10 ^ 614) (by decide +kernel)))) (BoundCore.R_add_k2 s true (1 + 1) 2 { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 4 } 2 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 1 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 614), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614)), t := 0, c := 5 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (shiftNet s).depth (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 13 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 26 } (by decide +kernel) (BoundCore.R_trans true (shiftNet s).depth (b s) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (sh_depth s) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 12 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 13 } 12 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (10 ^ 614 + 1000000), t := 0, c := 12 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 12 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2)) 1 { n := 0, b := (10 ^ 614 + 1000000), t := 0, c := 11 } { n := 0, b := (10 ^ 614 + 1000000), t := 0, c := 1 } { n := 0, b := (10 ^ 614 + 1000000), t := 0, c := 12 } 11 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (bundleCodec s).len (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) { n := 0, b := (10 ^ 614), t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 11 } { n := 0, b := (10 ^ 614 + 1000000), t := 0, c := 11 } (by decide +kernel) (BoundCore.R_trans true (bundleCodec s).len (s.B (10 ^ 614)) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (fast_bundle s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 614)) (BoundCore.v s { n := 0, b := (10 ^ 614), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 614) (10 ^ 614) (by decide +kernel)))) (BoundCore.R_add_k2 s true (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1)) 2 { n := 0, b := 1000000, t := 0, c := 10 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 11 } 10 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 1 ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 9 } { n := 0, b := 1000000, t := 0, c := 10 } 1 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true ((s.L + ch s) * (1 + 2) + 1 + 1) 1 { n := 0, b := 1000000, t := 0, c := 8 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 9 } 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true ((s.L + ch s) * (1 + 2) + 1) 1 { n := 0, b := 1000000, t := 0, c := 7 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 8 } 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true ((s.L + ch s) * (1 + 2)) 1 { n := 0, b := 1000000, t := 0, c := 6 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.L + ch s) (1 + 2) { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 6 } (by decide +kernel) (BoundCore.R_add_k2 s true s.L (ch s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (ch s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 20) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.R_of_eq true (peak - gap / 20) (10 ^ 1000 - 10 ^ 900 / 20) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 20))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 20) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 20) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 20) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true 1 2 { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 614 + 1000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 614 + 1000000), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 1000000)), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 614 + 2000000)), t := 0, c := 28 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1015)) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1015) (10 ^ 1015) (by decide +kernel))))))
  have hstep' : Test w S (s.B (10^1015)) _ := (test_all_fin hstep).mono (by rw [pow_ch]; simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (s.B (10 ^ 620) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 620)), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 620)) 1 { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 20) + (10 ^ 620)), t := 0, c := 2 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1015)) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1015) (10 ^ 1015) (by decide +kernel))))))
  exact (hsort'.and (hshift'.and hstep')).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1015) + (s.B (10 ^ 1015) + s.B (10 ^ 1015) + 1)) 1 { n := 0, b := (10 ^ 1015), t := 0, c := 4 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } { n := 0, b := (10 ^ 1015), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1015)) (s.B (10 ^ 1015) + s.B (10 ^ 1015) + 1) { n := 0, b := (10 ^ 1015), t := 0, c := 1 } { n := 0, b := (10 ^ 1015), t := 0, c := 3 } { n := 0, b := (10 ^ 1015), t := 0, c := 4 } 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1015)) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1015) (10 ^ 1015) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1015) + s.B (10 ^ 1015)) 1 { n := 0, b := (10 ^ 1015), t := 0, c := 2 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } { n := 0, b := (10 ^ 1015), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1015)) (s.B (10 ^ 1015)) { n := 0, b := (10 ^ 1015), t := 0, c := 1 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } { n := 0, b := (10 ^ 1015), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1015)) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1015) (10 ^ 1015) (by decide +kernel))) (BoundCore.R_of_eq true (s.B (10 ^ 1015)) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1015) (10 ^ 1015) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1015), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1015), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1015), t := 0, c := 5 } { n := 0, b := (10 ^ 1020), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1020)) (BoundCore.v s { n := 0, b := (10 ^ 1020), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1020) (10 ^ 1020) (by decide +kernel))))))

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host


open Codec

variable (s : Scale)

abbrev Weight := Signed 0

theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega

abbrev arity := s.B (10^600)
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)

structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s

def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)

abbrev Data := Option s.Header × Payload s

abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

abbrev testBudget := s.B (10^700)

abbrev arityGate := s.B 30000

abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance : Finite (Packet s) := (packetCodec s).finite_dom
instance : LinearOrder (Packet s) := (packetCodec s).order

theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (span s + (7 * 0 + 37 + (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1) + 1) + 1)) 1 { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 9 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 10 } 9 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (span s) (7 * 0 + 37 + (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1) + 1) + 1) { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 8 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 9 } 1 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (span s) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true (7 * 0 + 37 + (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1) + 1)) 1 { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 7 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 8 } 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (7 * 0 + 37) (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1) + 1) { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 6 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 7 } 1 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (7 * 0 + 37) (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 }) (BoundCore.R_add_k2 s true (7 * 0) 37 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := 0, t := 0, c := 37 } 0 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true 7 0 { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } (by decide +kernel) (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit_k s 7 7 (by decide +kernel))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel)))) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit_k s 37 37 (by decide +kernel)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1)) 1 { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 5 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 6 } 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (3 * (s.B (10 ^ 612) + 1)) (arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1)) { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 4 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 5 } 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (3 * (s.B (10 ^ 612) + 1)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 6 }) (BoundCore.v s { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 }) (BoundCore.R_mul_k s true 3 (s.B (10 ^ 612) + 1) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 612), t := 0, c := 2 } { n := 0, b := (10 ^ 612), t := 0, c := 6 } (by decide +kernel) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 612)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 612), t := 0, c := 6 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (arity s) (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1) { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 4 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 611) + s.B (10 ^ 612) + 1) 1 { n := 0, b := (10 ^ 612), t := 0, c := 3 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 611) + s.B (10 ^ 612)) 1 { n := 0, b := (10 ^ 612), t := 0, c := 2 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 611)) (s.B (10 ^ 612)) { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 611)) (BoundCore.v s { n := 0, b := (10 ^ 611), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 611)) (BoundCore.v s { n := 0, b := (10 ^ 611), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 611) (10 ^ 611) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 611), t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 612)) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 612) (10 ^ 612) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 612), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 612), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 12 + 1) * 10 ^ 600), t := 0, c := 10 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel))))))

theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 615) + testBudget s * (arityGate s + 1)) 1 { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 3 } { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 1 } { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 615)) (testBudget s * (arityGate s + 1)) { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 1 } { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 2 } { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (testBudget s) (arityGate s + 1) { n := 0, b := (10 ^ 700), t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 2 } { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 700)) (BoundCore.v s { n := 0, b := (10 ^ 700), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 700) (10 ^ 700) (by decide +kernel))) (BoundCore.R_add_k2 s true (arityGate s) 1 { n := 0, b := 30000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B_k s 30000 30000 (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 700 + 30000), t := 0, c := 4 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel))))))

theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (3 * s.B (10 ^ 9) + 1 + s.B (10 ^ 615)) 1 { n := 0, b := (10 ^ 615), t := 0, c := 2 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (3 * s.B (10 ^ 9) + 1) (s.B (10 ^ 615)) { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (3 * s.B (10 ^ 9) + 1) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 4 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_add_k2 s true (3 * s.B (10 ^ 9)) 1 { n := 0, b := 1000000000, t := 0, c := 3 } { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true 3 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 3 } (by decide +kernel) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 9) 1000000000 (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 4 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 615)) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 615) (10 ^ 615) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 615), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 615), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 615), t := 0, c := 3 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel))))))

def requests := JointPairs.count (dataCodec s) (testBudget s)

theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  exact (Nat.le_trans (BoundCore.R_pow_k s true ((dataCodec s).len + testBudget s) 2 { n := 0, b := (10 ^ 700), t := 0, c := 2 } { n := 0, b := (2 * 10 ^ 700), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true (dataCodec s).len (testBudget s) { n := 0, b := (10 ^ 700), t := 0, c := 1 } { n := 0, b := (10 ^ 700), t := 0, c := 1 } { n := 0, b := (10 ^ 700), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (dataCodec s).len (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 700), t := 0, c := 1 }) (BoundCore.R_trans true (dataCodec s).len (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 700), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 700)) (BoundCore.v s { n := 0, b := (10 ^ 700), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 700) (10 ^ 700) (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * 10 ^ 700), t := 0, c := 4 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel)))))

theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact (Nat.le_trans (BoundCore.R_trans true (requests s) (s.B (10 ^ 710)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 710) })) (requests_le s) (BoundCore.R_of_eq true (s.B (10 ^ 710)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 710) })) (BoundCore.L_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 710) } { n := 0, b := 1, t := 0, c := 1 } (by decide +kernel)))) (BoundCore.L_pow_k s false 2 (s.B 1) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (by decide +kernel) (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B_k s 1 1 (by decide +kernel))))))
  exact (Nat.le_trans (BoundCore.R_add_k2 s true (Nat.clog 2 (requests s)) (arityGate s + arityGate s) { n := 0, b := 30000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 2 } { n := 0, b := 30000, t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (Nat.clog 2 (requests s)) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.R_trans true (Nat.clog 2 (requests s)) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) h (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B_k s 1 1 (by decide +kernel)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true (arityGate s) (arityGate s) { n := 0, b := 30000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B_k s 30000 30000 (by decide +kernel))) (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B_k s 30000 30000 (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 30000, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel)))))

def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

abbrev Plan := Seat s → Packet s

abbrev Plans := s.pid → Plan s

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) (s.B (10 ^ 710) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 710)) 1 { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 4 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 15), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 15)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 15), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 15) (10 ^ 1000 - 10 ^ 900 / 15) (by decide +kernel))))))

variable {s}

def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i

def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true

def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)

def queue (v : Plans s) := flatten s _ (ordinary ∘ v)

def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)

structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0

def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val

theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)

def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩

def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩

abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true ((s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) * (arity s + (3 + requests s))) 1 { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 6 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) (arity s + (3 + requests s)) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 6 } (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (arity s) (3 + requests s) { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (arity s) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true 3 (requests s) { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_trans true (requests s) (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (requests_le s) (BoundCore.R_of_eq true (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 7 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 20)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 20), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 20) (10 ^ 1000 - 10 ^ 900 / 20) (by decide +kernel)))))))

def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d

theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)

def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2

def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)

theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    change _ = ∑ r : s.pid × Seat s × Fin (requests s), if q = req x i v r then (1 : ℤ) else 0
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp [post, charge, postAt_apply, oneAmt, req, -Fintype.sum_option]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs with h <;> simp [h]

theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.L_mul_k2 s true s.N ((s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) * requests s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_trans true ((s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) * requests s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_mul_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) (requests s) { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 3 * (10 ^ 900 / 30)) } { n := 0, b := 0, t := 1, c := (10 ^ 710) } { n := 0, b := 0, t := 1, c := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710)) } (10 ^ 1000 - 3 * (10 ^ 900 / 30)) (10 ^ 710) (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 3 * (10 ^ 900 / 30)) })) (BoundCore.L_add (s.B (10 ^ 1000 - 10 ^ 900 / 10)) 1 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) }) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) })) (BoundCore.L_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) })) (BoundCore.L_lit_hi s 1 0 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) } (by decide +kernel)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) }).add 1) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 3 * (10 ^ 900 / 30)) }) (BoundCore.R_add_k2 s true (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) }) 1 { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 3 * (10 ^ 900 / 30)) } (10 ^ 1000 - 10 ^ 900 / 10) 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.le_refl (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 1, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true (requests s) (s.B (10 ^ 710)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 710) })) (requests_le s) (BoundCore.R_of_eq true (s.B (10 ^ 710)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 710) })) (BoundCore.L_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710)) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.L_pow_k s false 2 (span s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel) (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))))))

theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, if_neg hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega

theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _

end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl

theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff

theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩

variable {h : σ → s.Header} {u : σ → Plan s}

theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)

theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _

theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))

theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) + 1) (2 * (0 + 6)) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 12 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 24 } (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_mul_k s true 2 (0 + 6) { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := 0, t := 0, c := 12 } (by decide +kernel) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (BoundCore.R_add_k2 s true 0 6 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := 0, t := 0, c := 6 } 0 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v_lit_k s 6 6 (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 24 } { n := 0, b := (10 ^ 1020), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1020)) (BoundCore.v s { n := 0, b := (10 ^ 1020), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1020) (10 ^ 1020) (by decide +kernel))))))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host


open Codec

variable (s : Scale)

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm

theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => if_pos (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩

end

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) := by
  have hq : ((queueNet s).traceCodec (packetCodec s)).Fast w (s.B (peak-gap/35)) :=
    ((queueNet s).fast_trace (fast_packet s w)).mono (by rw [pow_qh]; simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_mul_k s true ((queueNet s).depth + 1) (s.B (10 ^ 1000 - 10 ^ 900 / 10) * (s.B (10 ^ 710) + 1) + 1) { n := 0, b := 2000000, t := 0, c := 5 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 + 1999999)), t := 0, c := 15 } (by decide +kernel) (BoundCore.R_add_k2 s true (queueNet s).depth 1 { n := 0, b := 2000000, t := 0, c := 4 } { n := 0, b := 2000000, t := 0, c := 1 } { n := 0, b := 2000000, t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (queueNet s).depth ((s.L + qh s) ^ 2) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 4 }) (queue_depth s) (BoundCore.R_pow_k s true (s.L + qh s) 2 { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 2000000, t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true s.L (qh s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (qh s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 10) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 10) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 10) (10 ^ 1000 - 10 ^ 900 / 10) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 10) }) (BoundCore.R_of_eq true (peak - gap / 10) (10 ^ 1000 - 10 ^ 900 / 10) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 10))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 10) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 10) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 2000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * (s.B (10 ^ 710) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (s.B (10 ^ 710) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 710)) 1 { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 + 1999999)), t := 0, c := 15 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 35)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 35) (10 ^ 1000 - 10 ^ 900 / 35) (by decide +kernel))))))
  exact ((fast_plan s w).prod (hq.prod (Cargo.fast_cert s w))).mono (by simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 15) + (s.B (10 ^ 1000 - 10 ^ 900 / 35) + s.B (10 ^ 1000 - 10 ^ 900 / 30) + 1)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 4 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 5 } 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 15)) (s.B (10 ^ 1000 - 10 ^ 900 / 35) + s.B (10 ^ 1000 - 10 ^ 900 / 30) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 3 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 4 } 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 15)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 15), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 15)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 15), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 15) (10 ^ 1000 - 10 ^ 900 / 15) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 15), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 35) + s.B (10 ^ 1000 - 10 ^ 900 / 30)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 2 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 35)) (s.B (10 ^ 1000 - 10 ^ 900 / 30)) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 35)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 35) (10 ^ 1000 - 10 ^ 900 / 35) (by decide +kernel))) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 30)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 30), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 30)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 30), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 30) (10 ^ 1000 - 10 ^ 900 / 30) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 30), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 35), t := 0, c := 5 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 40)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 40) (10 ^ 1000 - 10 ^ 900 / 40) (by decide +kernel))))))

theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 9) + (s.L + 1) * (s.B (10 ^ 1000 - 10 ^ 900 / 40) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 5 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 6 } 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 9)) ((s.L + 1) * (s.B (10 ^ 1000 - 10 ^ 900 / 40) + 1)) { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 4 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 5 } 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 9) 1000000000 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (s.L + 1) (s.B (10 ^ 1000 - 10 ^ 900 / 40) + 1) { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true s.L 1 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 40)) 1 { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 40)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 40) (10 ^ 1000 - 10 ^ 900 / 40) (by decide +kernel))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 10 ^ 900 / 40) + 1000000), t := 0, c := 6 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 50), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1000 - 10 ^ 900 / 50)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 50), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 50) (10 ^ 1000 - 10 ^ 900 / 50) (by decide +kernel))))))

theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact (Nat.lt_of_le_of_lt (BoundCore.R_mul_k s true 2 (stateCodec s).len { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 } { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (BoundCore.R_trans true (stateCodec s).len (s.B (peak - gap / 40)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 }) (fast_state s 0).len_le (BoundCore.R_of_eq true (s.B (peak - gap / 40)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 1 }) (BoundCore.v_B_eq s (peak - gap / 40) (10 ^ 1000 - 10 ^ 900 / 40) (Eq.trans (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 40)) (of_decide_eq_true (by decide +kernel))))))) (Nat.lt_of_lt_of_le (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 40), t := 0, c := 2 } { n := 0, b := (10 ^ 1000), t := 0, c := 1 } (by decide +kernel)) (BoundCore.R_of_eq false (s.B peak) (BoundCore.v s { n := 0, b := (10 ^ 1000), t := 0, c := 1 }) (BoundCore.v_B_eq s peak (10 ^ 1000) (Eq.trans peak_eq (of_decide_eq_true (by decide +kernel)))))))

theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  have hs' : Test w (siteCodec s).src (s.B (10^1025)) _ := hs.mono (by
    unfold Net.testCost; rw [pow_qh]
    simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 47 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 48 } 47 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1) (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 46 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 47 } 46 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 45 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 46 } 45 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) ((sorter (s.L + qh s) (Packet s)).depth * (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1)) { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 44 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 45 } 1 44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 }) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) ((packetCodec s).len * (0 + 0 + 2) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_add_k2 s true ((packetCodec s).len * (0 + 0 + 2)) 1 { n := 0, b := (10 ^ 710), t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (packetCodec s).len (0 + 0 + 2) { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true (packetCodec s).len (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (fast_packet s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel)))) (BoundCore.R_add_k2 s true (0 + 0) 2 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 0 0 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (sorter (s.L + qh s) (Packet s)).depth (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) { n := 0, b := 2000000, t := 0, c := 4 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 - 1)), t := 0, c := 11 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 44 } (by decide +kernel) (BoundCore.R_trans true (sorter (s.L + qh s) (Packet s)).depth ((s.L + qh s) ^ 2) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 4 }) (sorter_depth (s.L + qh s) (Packet s)) (BoundCore.R_pow_k s true (s.L + qh s) 2 { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 2000000, t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true s.L (qh s) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_trans true (qh s) (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_mul_k s true (peak - gap / 10) s.T { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 10) } { n := 0, b := 0, t := 1, c := 1 } { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) } (by decide +kernel) (BoundCore.R_trans true (peak - gap / 10) (10 ^ 1000 - 10 ^ 900 / 10) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 10) }) (BoundCore.R_of_eq true (peak - gap / 10) (10 ^ 1000 - 10 ^ 900 / 10) (congr (congrArg HSub.hSub peak_eq) (congrFun' (congrArg HDiv.hDiv gap_eq) 10))) (BoundCore.R_of_eq true (10 ^ 1000 - 10 ^ 900 / 10) (BoundCore.v s { n := 0, b := 0, t := 0, c := (10 ^ 1000 - 10 ^ 900 / 10) }) (BoundCore.v_lit_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel)))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1)) 1 { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 - 1)), t := 0, c := 10 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 - 1)), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 - 1)), t := 0, c := 11 } 10 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 710), t := 0, c := 10 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 - 1)), t := 0, c := 10 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_add_k2 s true ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2)) 1 { n := 0, b := (2 * 10 ^ 710), t := 0, c := 9 } { n := 0, b := (2 * 10 ^ 710), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 710), t := 0, c := 10 } 9 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (packetCodec s).len (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 9 } { n := 0, b := (2 * 10 ^ 710), t := 0, c := 9 } (by decide +kernel) (BoundCore.R_trans true (packetCodec s).len (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (fast_packet s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel)))) (BoundCore.R_add_k2 s true (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3)) 2 { n := 0, b := (10 ^ 710), t := 0, c := 8 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 9 } 8 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 0 (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) { n := 0, b := (10 ^ 710), t := 0, c := 0 } { n := 0, b := (10 ^ 710), t := 0, c := 8 } { n := 0, b := (10 ^ 710), t := 0, c := 8 } 0 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 710), t := 0, c := 0 } (by decide +kernel) (by decide +kernel))) (BoundCore.R_add_k2 s true (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1)) 3 { n := 0, b := (10 ^ 710), t := 0, c := 7 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 8 } 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (4 * 0) (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) { n := 0, b := (10 ^ 710), t := 0, c := 0 } { n := 0, b := (10 ^ 710), t := 0, c := 7 } { n := 0, b := (10 ^ 710), t := 0, c := 7 } 0 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (4 * 0) (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 0 }) (BoundCore.R_mul_k s true 4 0 { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } (by decide +kernel) (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit_k s 4 4 (by decide +kernel))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel)))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 710), t := 0, c := 0 } (by decide +kernel) (by decide +kernel))) (BoundCore.R_add_k2 s true (((packetCodec s).len + 3) * (0 + 0 + 3)) 1 { n := 0, b := (10 ^ 710), t := 0, c := 6 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true ((packetCodec s).len + 3) (0 + 0 + 3) { n := 0, b := (10 ^ 710), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 710), t := 0, c := 6 } (by decide +kernel) (BoundCore.R_add_k2 s true (packetCodec s).len 3 { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (packetCodec s).len (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (fast_packet s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (0 + 0) 3 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 3 } 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 0 0 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel)))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * 10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 - 1)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 - 1)), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 }) (BoundCore.R_mul_k s true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) ((packetCodec s).len * (0 + 0 + 2) + 1) { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 } (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 10), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (BoundCore.R_add_k2 s true ((packetCodec s).len * (0 + 0 + 2)) 1 { n := 0, b := (10 ^ 710), t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true (packetCodec s).len (0 + 0 + 2) { n := 0, b := (10 ^ 710), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 710), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true (packetCodec s).len (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (fast_packet s w).len_le (BoundCore.R_of_eq true (s.B (10 ^ 710)) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 710) (10 ^ 710) (by decide +kernel)))) (BoundCore.R_add_k2 s true (0 + 0) 2 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true 0 0 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 0 } 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 710), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 710), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (10 ^ 710 - 1)), t := 0, c := 3 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000 - 3 * (10 ^ 900 / 30)) + (2 * 10 ^ 710 + 1999999)), t := 0, c := 48 } { n := 0, b := (10 ^ 1025), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1025)) (BoundCore.v s { n := 0, b := (10 ^ 1025), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1025) (10 ^ 1025) (by decide +kernel))))))
  exact (hs'.and hc).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1025) + s.B (10 ^ 1020)) 1 { n := 0, b := (10 ^ 1025), t := 0, c := 2 } { n := 0, b := (10 ^ 1025), t := 0, c := 1 } { n := 0, b := (10 ^ 1025), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1025)) (s.B (10 ^ 1020)) { n := 0, b := (10 ^ 1025), t := 0, c := 1 } { n := 0, b := (10 ^ 1025), t := 0, c := 1 } { n := 0, b := (10 ^ 1025), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1025)) (BoundCore.v s { n := 0, b := (10 ^ 1025), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1025) (10 ^ 1025) (by decide +kernel))) (BoundCore.R_trans true (s.B (10 ^ 1020)) (BoundCore.v s { n := 0, b := (10 ^ 1020), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1025), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 1020)) (BoundCore.v s { n := 0, b := (10 ^ 1020), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1020) (10 ^ 1020) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1020), t := 0, c := 1 } { n := 0, b := (10 ^ 1025), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1025), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1025), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1025), t := 0, c := 3 } { n := 0, b := (10 ^ 1030), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1030)) (BoundCore.v s { n := 0, b := (10 ^ 1030), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1030) (10 ^ 1030) (by decide +kernel))))))

theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.B (10 ^ 1030) + s.B (10 ^ 1020) + 0) 1 { n := 0, b := (10 ^ 1030), t := 0, c := 2 } { n := 0, b := (10 ^ 1030), t := 0, c := 1 } { n := 0, b := (10 ^ 1030), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1030) + s.B (10 ^ 1020)) 0 { n := 0, b := (10 ^ 1030), t := 0, c := 2 } { n := 0, b := (10 ^ 1030), t := 0, c := 0 } { n := 0, b := (10 ^ 1030), t := 0, c := 2 } 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1030)) (s.B (10 ^ 1020)) { n := 0, b := (10 ^ 1030), t := 0, c := 1 } { n := 0, b := (10 ^ 1030), t := 0, c := 1 } { n := 0, b := (10 ^ 1030), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 1030)) (BoundCore.v s { n := 0, b := (10 ^ 1030), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1030) (10 ^ 1030) (by decide +kernel))) (BoundCore.R_trans true (s.B (10 ^ 1020)) (BoundCore.v s { n := 0, b := (10 ^ 1020), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1030), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 1020)) (BoundCore.v s { n := 0, b := (10 ^ 1020), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1020) (10 ^ 1020) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1020), t := 0, c := 1 } { n := 0, b := (10 ^ 1030), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 1030), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 1030), t := 0, c := 0 } (by decide +kernel) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1030), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1030), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1030), t := 0, c := 3 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1100)) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1100) (10 ^ 1100) (by decide +kernel))))))

end

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dif_pos (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dif_neg, dif_neg]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

def hot (s : Scale) : s.Cables := fun _ _ => true

theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, if_neg (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)

theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  if_pos rfl

theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, if_neg e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩

theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _

theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) + (0 + (s.B (10 ^ 1000 - 10 ^ 900 / 50) + s.B (10 ^ 1100) + s.invocCodec.len * (0 + 2) + 2))) 1 { n := 0, b := (10 ^ 1100), t := 0, c := 5 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 6 } 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1)) (0 + (s.B (10 ^ 1000 - 10 ^ 900 / 50) + s.B (10 ^ 1100) + s.invocCodec.len * (0 + 2) + 2)) { n := 0, b := (10 ^ 1100), t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 4 } { n := 0, b := (10 ^ 1100), t := 0, c := 5 } 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1)) (BoundCore.v s { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 1 }) (BoundCore.R_add_k2 s true (s.cablesCodec.len * (0 + 2)) (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 2 } { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true s.cablesCodec.len (0 + 2) { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true s.cablesCodec.len (s.L * s.n) (BoundCore.v s { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 1 }) (Eq.le (Scale.cables_len s)) (BoundCore.R_mul_k s true s.L s.n { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := (10 ^ 1000), t := 0, c := 1 } { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 1 } (by decide +kernel) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel))) (BoundCore.R_of_eq true (s.B peak) (BoundCore.v s { n := 0, b := (10 ^ 1000), t := 0, c := 1 }) (BoundCore.v_B_eq s peak (10 ^ 1000) (Eq.trans peak_eq (of_decide_eq_true (by decide +kernel))))))) (BoundCore.R_add_k2 s true 0 2 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 7 }) (BoundCore.v s { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 1 }) (BoundCore.R_add_k2 s true (s.pinCodec.len * (0 + 2) + 0 + 0) 1 { n := 0, b := 1000000, t := 0, c := 6 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 7 } 6 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.pinCodec.len * (0 + 2) + 0) 0 { n := 0, b := 1000000, t := 0, c := 6 } { n := 0, b := 1000000, t := 0, c := 0 } { n := 0, b := 1000000, t := 0, c := 6 } 6 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.pinCodec.len * (0 + 2)) 0 { n := 0, b := 1000000, t := 0, c := 6 } { n := 0, b := 1000000, t := 0, c := 0 } { n := 0, b := 1000000, t := 0, c := 6 } 6 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true s.pinCodec.len (0 + 2) { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 6 } (by decide +kernel) (BoundCore.R_trans true s.pinCodec.len (2 * s.L + 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (Scale.pin_len s) (BoundCore.R_add_k2 s true (2 * s.L) 1 { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true 2 s.L { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_add_k2 s true 0 2 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 1000000, t := 0, c := 0 } (by decide +kernel) (by decide +kernel)))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 1000000, t := 0, c := 0 } (by decide +kernel) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 7 } { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000) + 1000000), t := 0, c := 3 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true 0 (s.B (10 ^ 1000 - 10 ^ 900 / 50) + s.B (10 ^ 1100) + s.invocCodec.len * (0 + 2) + 2) { n := 0, b := (10 ^ 1100), t := 0, c := 0 } { n := 0, b := (10 ^ 1100), t := 0, c := 4 } { n := 0, b := (10 ^ 1100), t := 0, c := 4 } 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 1100), t := 0, c := 0 } (by decide +kernel) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 50) + s.B (10 ^ 1100) + s.invocCodec.len * (0 + 2)) 2 { n := 0, b := (10 ^ 1100), t := 0, c := 3 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 50) + s.B (10 ^ 1100)) (s.invocCodec.len * (0 + 2)) { n := 0, b := (10 ^ 1100), t := 0, c := 2 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 1000 - 10 ^ 900 / 50)) (s.B (10 ^ 1100)) { n := 0, b := (10 ^ 1100), t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 50)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 50), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 50)) (BoundCore.v s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 50), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1000 - 10 ^ 900 / 50) (10 ^ 1000 - 10 ^ 900 / 50) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1000 - 10 ^ 900 / 50), t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 1100)) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1100) (10 ^ 1100) (by decide +kernel)))) (BoundCore.R_trans true (s.invocCodec.len * (0 + 2)) (BoundCore.v s { n := 0, b := ((10 ^ 1000) + 1000000000), t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 1 }) (BoundCore.R_mul_k s true s.invocCodec.len (0 + 2) { n := 0, b := ((10 ^ 1000) + 1000000000), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 1000) + 1000000000), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true s.invocCodec.len (s.B (peak + 10 ^ 9)) (BoundCore.v s { n := 0, b := ((10 ^ 1000) + 1000000000), t := 0, c := 1 }) (Scale.fast_invocCodec (w := 0) s).len_le (BoundCore.R_of_eq true (s.B (peak + 10 ^ 9)) (BoundCore.v s { n := 0, b := ((10 ^ 1000) + 1000000000), t := 0, c := 1 }) (BoundCore.v_B_eq s (peak + 10 ^ 9) ((10 ^ 1000) + 1000000000) (Eq.trans (congrFun' (congrArg HAdd.hAdd peak_eq) (10 ^ 9)) (of_decide_eq_true (by decide +kernel)))))) (BoundCore.R_add_k2 s true 0 2 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 1000) + 1000000000), t := 0, c := 2 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 1100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 1100), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 1100), t := 0, c := 6 } { n := 0, b := (10 ^ 1200), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 1200)) (BoundCore.v s { n := 0, b := (10 ^ 1200), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 1200) (10 ^ 1200) (by decide +kernel))))))

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))

theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h

theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm

private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)

theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
variable {flavor : Flavor} [Working flavor]


open Codec

variable {s : Scale}

structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))))))) c)

theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))))))⟩)

theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg (fun h => hb ⟨_, h.symm⟩)

theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (10^610)) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        exact (Nat.le_trans (BoundCore.R_add_k2 s true (S.data.coord.len * arity s) (arity s) { n := 0, b := (2 * 10 ^ 600), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 600), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 600), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_mul_k s true S.data.coord.len (arity s) { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 600), t := 0, c := 1 } (by decide +kernel) (BoundCore.R_trans true S.data.coord.len (arity s) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) S.data.coord_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel)))) (BoundCore.R_trans true (arity s) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * 10 ^ 600), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 600), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * 10 ^ 600), t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))))))
    · exact ((r.dst_easy j).patch _).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))))))
  · exact (r.amount_easy j).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))))))

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))))))⟩

def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def base (s : Scale) : s.pid := fun _ => false

def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by simp only [peak_eq, gap_eq] at *; exact (Nat.le_trans (BoundCore.L_mul_k2 s true s.N (s.B (10 ^ 1000 - 10 ^ 900 / 10)) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_trans true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (10 ^ 1000 - 10 ^ 900 / 10)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) })) (BoundCore.L_B_k s (10 ^ 1000 - 10 ^ 900 / 10) (10 ^ 1000 - 10 ^ 900 / 10) (by decide +kernel))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 1000 - 10 ^ 900 / 10) } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.L_pow_k s false 2 (span s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel) (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))))))⟩

def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by exact (Nat.le_trans (BoundCore.R_trans true (s.D + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (BoundCore.L_add s.D 1 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.L_pow_k s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 2 } (by decide +kernel) (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel)))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.L_lit_hi s 1 0 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 1000000, t := 0, c := 2 } (by decide +kernel)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (BoundCore.R_add_k2 s true (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) 1 { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.L_pow_k s false 2 (span s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel) (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (10^620)) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel)))))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by exact (Nat.le_trans (BoundCore.R_mul_k s true (span s + 2) (arity s + 3) { n := 0, b := (10 ^ 610), t := 0, c := 2 } { n := 0, b := (10 ^ 600), t := 0, c := 2 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 600), t := 0, c := 4 } (by decide +kernel) (BoundCore.R_add_k2 s true (span s) 2 { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } (by decide +kernel))))) (BoundCore.R_add_k2 s true (arity s) 3 { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 600), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit_k s 3 3 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 600), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 600), t := 0, c := 4 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel)))))))

theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (10^620)) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel))))))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel))))))⟩

theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (10^630)) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      exact (Nat.le_trans (BoundCore.R_add_k2 s true (s.pidCodec.len * (0 + 2) + s.B (10 ^ 620) + 0) 1 { n := 0, b := (10 ^ 620), t := 0, c := 2 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 3 } 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.pidCodec.len * (0 + 2) + s.B (10 ^ 620)) 0 { n := 0, b := (10 ^ 620), t := 0, c := 2 } { n := 0, b := (10 ^ 620), t := 0, c := 0 } { n := 0, b := (10 ^ 620), t := 0, c := 2 } 2 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.pidCodec.len * (0 + 2)) (s.B (10 ^ 620)) { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.pidCodec.len * (0 + 2)) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.R_mul_k s true s.pidCodec.len (0 + 2) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true s.pidCodec.len s.L (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (Eq.le (Scale.pid_len s)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B_k s 1000000 1000000 (by decide +kernel)))) (BoundCore.R_add_k2 s true 0 2 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel)))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 620), t := 0, c := 0 } (by decide +kernel) (by decide +kernel)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 620), t := 0, c := 3 } { n := 0, b := (10 ^ 630), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 630)) (BoundCore.v s { n := 0, b := (10 ^ 630), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 630) (10 ^ 630) (by decide +kernel))))))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add_k2 s true 0 (s.B (10 ^ 610)) { n := 0, b := (10 ^ 610), t := 0, c := 0 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 610), t := 0, c := 1 } 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 610), t := 0, c := 0 } (by decide +kernel) (by decide +kernel))) (BoundCore.R_of_eq true (s.B (10 ^ 610)) (BoundCore.v s { n := 0, b := (10 ^ 610), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 610) (10 ^ 610) (by decide +kernel)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 610), t := 0, c := 1 } { n := 0, b := (10 ^ 630), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 630)) (BoundCore.v s { n := 0, b := (10 ^ 630), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 630) (10 ^ 630) (by decide +kernel))))))

theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    exact (Nat.le_trans (BoundCore.R_add_k2 s true ((dataCodec s).len * (0 + 2) + (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2)) + 1)) 1 { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 7 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 8 } 7 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true ((dataCodec s).len * (0 + 2)) (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2)) + 1) { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 6 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 7 } 1 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true ((dataCodec s).len * (0 + 2)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_mul_k s true (dataCodec s).len (0 + 2) { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 620), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true (dataCodec s).len (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel)))) (BoundCore.R_add_k2 s true 0 2 { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 620), t := 0, c := 2 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2))) 1 { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 5 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 6 } 5 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2)) (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2)) { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 4 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 5 } 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2)) (BoundCore.v s { n := 0, b := (2 * 10 ^ 620), t := 0, c := 4 }) (BoundCore.v s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_add_k2 s true 0 (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2) { n := 0, b := (2 * 10 ^ 620), t := 0, c := 0 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 4 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 4 } 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (2 * 10 ^ 620), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 0 } (by decide +kernel) (by decide +kernel))) (BoundCore.R_add_k2 s true (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2)) 2 { n := 0, b := (2 * 10 ^ 620), t := 0, c := 3 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (arity s) ((dataCodec s).len * (s.B (10 ^ 620) + 2)) { n := 0, b := (2 * 10 ^ 620), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 2 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (arity s) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := (10 ^ 600), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 600) (10 ^ 600) (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 600), t := 0, c := 1 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (dataCodec s).len (s.B (10 ^ 620) + 2) { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 2 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true (dataCodec s).len (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel)))) (BoundCore.R_add_k2 s true (s.B (10 ^ 620)) 2 { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 620), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 620), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (2 * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (2 * 10 ^ 620), t := 0, c := 1 } (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * 10 ^ 620), t := 0, c := 4 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_add_k2 s true 0 (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2) { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 0 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 4 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 4 } 0 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit_k s 0 0 (by decide +kernel))) (BoundCore.le_of_zeros_k s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 0 } (by decide +kernel) (by decide +kernel))) (BoundCore.R_add_k2 s true (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2)) 2 { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 3 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 4 } 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_add_k2 s true (s.B (10 ^ 9)) ((dataCodec s).len * (s.B (10 ^ 630) + 2)) { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 2 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 3 } 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 9) 1000000000 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } (by decide +kernel)))) (BoundCore.R_mul_k s true (dataCodec s).len (s.B (10 ^ 630) + 2) { n := 0, b := (10 ^ 620), t := 0, c := 1 } { n := 0, b := (10 ^ 630), t := 0, c := 2 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 2 } (by decide +kernel) (BoundCore.R_trans true (dataCodec s).len (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B (10 ^ 620)) (BoundCore.v s { n := 0, b := (10 ^ 620), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 620) (10 ^ 620) (by decide +kernel)))) (BoundCore.R_add_k2 s true (s.B (10 ^ 630)) 2 { n := 0, b := (10 ^ 630), t := 0, c := 1 } { n := 0, b := (10 ^ 630), t := 0, c := 1 } { n := 0, b := (10 ^ 630), t := 0, c := 2 } 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (BoundCore.R_of_eq true (s.B (10 ^ 630)) (BoundCore.v s { n := 0, b := (10 ^ 630), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 630) (10 ^ 630) (by decide +kernel))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 630), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 630), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit_k s 2 2 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit_k s 1 1 (by decide +kernel))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 1 } (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 10 + 1) * 10 ^ 620), t := 0, c := 8 } { n := 0, b := (10 ^ 700), t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 700)) (BoundCore.v s { n := 0, b := (10 ^ 700), t := 0, c := 1 }) (BoundCore.v_B_k s (10 ^ 700) (10 ^ 700) (by decide +kernel))))))

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by exact (Nat.le_trans (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit_k s 4 4 (by decide +kernel))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 30000, t := 0, c := 1 } (by decide +kernel))) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B_k s 30000 30000 (by decide +kernel)))))
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact if_pos a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (if_neg h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]

end Session
end Sim

theorem stepFlavor : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

theorem assemblyStep :
    HostDiagonal := stepFlavor

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule

abbrev Signal := ℕ × ℕ

namespace Network

variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state

abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule

def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

open Classical in
def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub (d) (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr

theorem left_inj : Function.Injective (left (V := V) (W := W)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp [left, onDart]

theorem right_inj : Function.Injective (right (V := V) (W := W)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp [right, onDart]

structure Joint (A : Network V) (B : Network W) (l : List (Dart V))
    (p : Dart V) (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  first : A.Good (l ++ p::r)
  second : B.Good (q::t)

namespace Joint

open Classical

variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t) : List (Dart (V ⊕ W)) :=
  l.map left ++ t.map right ++ r.map left

def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left (A.graph.flip (v,i))
  | (.inr w, i) => if (w,i) = q then left p else right (B.graph.flip (w,i))

theorem swap_left (d : Dart V) :
    J.swap (left d) = if d = p then right q else left (A.graph.flip d) := rfl

theorem swap_right (d : Dart W) :
    J.swap (right d) = if d = q then left p else right (B.graph.flip d) := rfl

theorem darts {P : Dart (V ⊕ W) → Prop}
    (h₁ : ∀ d, P (left d)) (h₂ : ∀ d, P (right d)) : ∀ d, P d
  | (.inl v,i) => h₁ (v,i)
  | (.inr w,i) => h₂ (w,i)

def graft : Network (V ⊕ W) where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    apply darts
    · intro d
      by_cases h : d = p
      · simp [h, swap_left, swap_right]
      have h' : A.graph.flip d ≠ p := by
        rw [← J.first.stub p (by simp)]
        exact fun e => h (A.graph.involutive.injective e)
      simp [swap_left, h, h']
    · intro d
      by_cases h : d = q
      · simp [h, swap_right, swap_left]
      have h' : B.graph.flip d ≠ q := by
        rw [← J.second.stub q (by simp)]
        exact fun e => h (B.graph.involutive.injective e)
      simp [swap_right, h, h']⟩

theorem flip_left (d : Dart V) :
    J.graft.graph.flip (left d) = if d = p then right q else left (A.graph.flip d) := rfl
theorem flip_right (d : Dart W) :
    J.graft.graph.flip (right d) = if d = q then left p else right (B.graph.flip d) := rfl

theorem left_mem (d : Dart V) :
    left d ∈ J.legs ↔ d ∈ l ++ p::r ∧ d ≠ p := by
  have ne (e : Dart W) : right e ≠ left d := by simp [right,left,onDart]
  by_cases h : d = p
  · subst d
    obtain ⟨-, hr, hlr⟩ := List.nodup_append.mp J.first.nodup
    have hl : p ∉ l := fun he => hlr p he p List.mem_cons_self rfl
    simp [legs, left_inj.eq_iff, ne, hl, (List.nodup_cons.mp hr).1]
  simp [legs, left_inj.eq_iff, ne, h]

theorem right_mem (d : Dart W) :
    right d ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have ne (e : Dart V) : left e ≠ right d := by simp [right,left,onDart]
  by_cases h : d = q
  · subst d
    simp [legs, right_inj.eq_iff, ne, (List.nodup_cons.mp J.second.nodup).1]
  simp [legs, right_inj.eq_iff, ne, h]

theorem matches_iff {α : Type} (m : Dart (V ⊕ W) → α) {op : α → α}
    (hi : Function.Involutive op) :
    (∀ d, d ∉ J.legs → m (J.graft.graph.flip d) = op (m d)) ↔
      (∀ d, d ∉ l ++ p::r → m (left (A.graph.flip d)) = op (m (left d))) ∧
      (∀ d, d ∉ q::t → m (right (B.graph.flip d)) = op (m (right d))) ∧
      m (left p) = op (m (right q)) := by
  constructor
  · intro h
    refine ⟨fun d hd => ?_, fun d hd => ?_, ?_⟩
    · have ne : d ≠ p := by rintro rfl; simp at hd
      simpa [J.flip_left, ne] using h (left d) (fun he => hd ((J.left_mem _).mp he).1)
    · have ne : d ≠ q := by rintro rfl; simp at hd
      simpa [J.flip_right, ne] using h (right d) (fun he => hd ((J.right_mem _).mp he).1)
    · simpa [J.flip_right] using h (right q) (by simp [J.right_mem])
  · rintro ⟨hL,hR,h⟩
    apply darts
    · intro d hd
      rw [J.flip_left]
      split
      · subst d; rw [h, hi]
      · rename_i ne
        exact hL d (fun he => hd ((J.left_mem _).mpr ⟨he,ne⟩))
    · intro d hd
      rw [J.flip_right]
      split
      · subst d; exact h
      · rename_i ne
        exact hR d (fun he => hd ((J.right_mem _).mpr ⟨he,ne⟩))

theorem preconn : J.graft.graph.Preconn := by
  have h (x : V ⊕ W) : J.graft.graph.Reach (.inl p.1) x := by
    cases x with
    | inl v =>
      apply (J.first.preconn p.1 v).map
      intro d
      by_cases hd : d = p
      · subst d; rw [J.first.stub p (by simp)]; exact Relation.ReflTransGen.refl
      simpa only [J.flip_left, if_neg hd] using J.graft.graph.reach_flip (left d)
    | inr w =>
      have hp := J.graft.graph.reach_flip (left p)
      rw [J.flip_left, if_pos rfl] at hp
      refine hp.trans ((J.second.preconn q.1 w).map Sum.inr fun d => ?_)
      by_cases hd : d = q
      · subst d; rw [J.second.stub q (by simp)]; exact Relation.ReflTransGen.refl
      simpa only [J.flip_right, if_neg hd] using J.graft.graph.reach_flip (right d)
  exact fun x y => (h x).symm.trans (h y)

private theorem area_subst (a b c : List Map.Plane) {x y : Map.Plane} (hx : x = -y)
    (hc : (y::c).sum = 0) :
    Map.area (a ++ x::b) + Map.area (y::c) = Map.area (a ++ c ++ b) := by
  rw [List.sum_cons] at hc
  have e : c.sum = x := hx.symm ▸ eq_neg_of_add_eq_zero_right hc
  rw [Map.area_cons_closed _ _ hc, Map.area_append, Map.area_cons, List.append_assoc,
    Map.area_append, Map.area_append, List.sum_cons, List.sum_append, e]
  ac_rfl

theorem disk [Finite V] [Finite W] : J.graft.graph.Disk J.legs := by
  intro u hu
  obtain ⟨hL,hR,h⟩ := (J.matches_iff u neg_neg).mp hu.neg
  have hL' : A.graph.Flow (l ++ p::r) (u ∘ left) := ⟨fun v => hu.sum (.inl v), hL⟩
  have hR' : B.graph.Flow (q::t) (u ∘ right) := ⟨fun w => hu.sum (.inr w), hR⟩
  have eq : Map.totalArea u = Map.totalArea (u ∘ left) + Map.totalArea (u ∘ right) := by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite W
    rw [Map.totalArea_eq, Map.totalArea_eq, Map.totalArea_eq, Fintype.sum_sum_type]
    rfl
  rw [eq, J.first.disk _ hL', J.second.disk _ hR']
  simp only [List.map_append, List.map_cons, List.map_map, legs]
  exact area_subst _ _ _ h <| hR'.boundary_sum J.second.nodup J.second.stub

theorem good [Finite V] [Finite W] : J.graft.Good J.legs where
  stub := by
    apply darts
    · intro d hd
      obtain ⟨h,ne⟩ := (J.left_mem d).mp hd
      rw [J.flip_left, if_neg ne, J.first.stub d h]
    · intro d hd
      obtain ⟨h,ne⟩ := (J.right_mem d).mp hd
      rw [J.flip_right, if_neg ne, J.second.stub d h]
  disk := J.disk
  preconn := J.preconn
  nodup := by
    obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp J.first.nodup
    simp only [legs, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨hl.map left_inj, (List.nodup_cons.mp J.second.nodup).2.map right_inj, ?_⟩,
      (List.nodup_cons.mp hr).2.map left_inj, ?_⟩
    · rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; simp [left,right,onDart]
    · rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ ⟨b,hb,rfl⟩
      · exact fun e => hd a ha b (by simp [hb]) (left_inj e)
      · simp [left,right,onDart]

theorem small {w : ℕ} (ha : ∀ v, (A.rule v).Small w) (hb : ∀ v, (B.rule v).Small w) :
    ∀ v, (J.graft.rule v).Small w
  | .inl v => ha v
  | .inr v => hb v

def split : J.graft.States ≃ A.States × B.States :=
  Equiv.sumPiEquivProdPi _

theorem msg_left (s) : J.graft.msg s ∘ left = A.msg (J.split s).1 := rfl

theorem msg_right (s) : J.graft.msg s ∘ right = B.msg (J.split s).2 := rfl

theorem weight_eq [Finite V] [Finite W] (s) :
    J.graft.weight s = A.weight (J.split s).1 * B.weight (J.split s).2 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  simp only [weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rfl

theorem legal_iff (s) {x y : List Signal} (hx : x.length = l.length)
    (hy : y.length = t.length) (z : List Signal) :
    J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ p::r) (J.split s).1
        (x ++ (B.msg (J.split s).2 q).swap :: z) ∧
      B.Legal (q::t) (J.split s).2 (B.msg (J.split s).2 q :: y) := by
  have m := J.matches_iff (J.graft.msg s) Prod.swap_swap
  constructor
  · rintro ⟨hf,hb⟩
    obtain ⟨hL,hR,h⟩ := m.mp hf
    simp only [legs, List.map_append, List.map_map, msg_left, msg_right] at hb
    obtain ⟨hxy,rfl⟩ := List.append_inj hb (by simp [hx,hy])
    obtain ⟨rfl,rfl⟩ := List.append_inj hxy (by simp [hx])
    refine ⟨⟨hL, ?_⟩, ⟨hR, rfl⟩⟩
    rw [List.map_append, List.map_cons,
      show A.msg (J.split s).1 p = (B.msg (J.split s).2 q).swap from h]
  · rintro ⟨⟨hL,hb⟩,⟨hR,hb'⟩⟩
    rw [List.map_append, List.map_cons] at hb
    obtain ⟨rfl,hpz⟩ := List.append_inj hb (by simp [hx])
    obtain ⟨h,rfl⟩ := List.cons.inj hpz
    obtain ⟨_,rfl⟩ := List.cons.inj hb'
    exact ⟨m.mpr ⟨hL,hR,h⟩, by simp [legs, msg_left, msg_right]⟩

theorem eval_graft [Finite V] [Finite W] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label)
    (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length)
    (z : List Signal) :
    J.graft.eval J.legs (x ++ y ++ z) =
      ∑ i, A.eval (l ++ p::r) (x ++ (label i).swap :: z) *
        B.eval (q::t) (label i :: y) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum]
  simp only [← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_equiv J.split
  intro s
  obtain ⟨i,hi⟩ := hb (J.split s).2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [hi, J.legal_iff s hx hy z, J.weight_eq]
    rw [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  · intro j _ hj
    rw [if_neg (show ¬ B.Legal (q::t) (J.split s).2 (label j :: y) from ?_), mul_zero]
    intro h
    exact hj (inj ((List.cons.inj h.boundary).1.symm.trans hi.symm))

end Joint

variable (A : Network V)

def rename (e : V ≃ W) : Network W :=
  ⟨A.graph.rename e, A.rule ∘ e.symm⟩

theorem good_rename (e : V ≃ W) {l} (h : A.Good l) :
    (A.rename e).Good (l.map (onDart e)) where
  nodup := h.nodup.map (e.prodCongr (Equiv.refl Port)).injective
  stub d hd := by
    obtain ⟨d,hmem,rfl⟩ := List.mem_map.mp hd
    exact (A.graph.rename_flip_apply e d).trans (congrArg _ (h.stub d hmem))
  disk := h.disk.rename e
  preconn := h.preconn.rename e

theorem eval_rename [Finite V] [Finite W] (e : V ≃ W) (l) (x) :
    (A.rename e).eval (l.map (onDart e)) x = A.eval l x := by
  classical
  let B := A.rename e
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl Port)
  let σ : A.States ≃ B.States := Equiv.piCongrLeft' _ e
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  change B.eval (l.map f) x = _
  simp only [eval, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_equiv σ
  intro s
  have eq (d : Dart V) : B.msg (σ s) (f d) = A.msg s d := by
    change A.msg s (f.symm (f d)) = _
    rw [f.symm_apply_apply]
  have boundary : (l.map f).map (B.msg (σ s)) = l.map (A.msg s) := by
    rw [List.map_map, show B.msg (σ s) ∘ f = A.msg s from funext eq]
  have flip (d) : B.graph.flip (f d) = f (A.graph.flip d) := A.graph.rename_flip_apply e d
  apply if_congr
  · constructor
    · intro h
      refine ⟨fun d hd => ?_, boundary.trans h.boundary⟩
      obtain ⟨d,rfl⟩ := f.surjective d
      rw [flip, eq, eq]
      exact h.flip d fun h' => hd (List.mem_map_of_mem h')
    · intro h
      refine ⟨fun d hd => ?_, boundary.symm.trans h.boundary⟩
      simpa only [flip, eq] using h.flip (f d) (by simp [hd])
  · simp only [weight, finprod_eq_prod_of_fintype]
    exact (e.symm.prod_comp _).symm
  · rfl

theorem eval_ofFn {s : ℕ} (legs : Fin s → Dart V) (x) :
    A.eval (List.ofFn legs) (List.ofFn x) = A.graph.partition A.rule legs x := by
  classical
  apply finsum_congr
  intro u
  apply if_congr _ rfl rfl
  have eq : (List.ofFn legs).map (A.msg u) = List.ofFn x ↔ ∀ i, A.msg u (legs i) = x i := by
    rw [List.map_ofFn, List.ofFn_inj, funext_iff]
    rfl
  exact ⟨fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mp h.boundary⟩,
    fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mpr h.leg⟩⟩

theorem to_piece [Finite V] {s w : ℕ} {l} (h : A.Good l) (hl : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  let e := Finite.equivFin V
  have h' := A.good_rename e h
  have hs : (l.map (onDart e)).length = s := by simpa using hl
  cases hs
  rw [← List.ofFn_get (l.map (onDart e))] at h'
  refine ⟨⟨_, hn, _, (A.rename e).rule, _, List.nodup_ofFn.mp h'.nodup,
    fun i => h'.stub _ (List.mem_ofFn.mpr ⟨i,rfl⟩), h'.preconn, h'.disk, z⟩,
    rfl, fun v => hw _, fun x => ?_⟩
  exact ((A.rename e).eval_ofFn _ _).symm.trans <| by rw [List.ofFn_get, A.eval_rename]

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

abbrev Msg (w : ℕ) := Label w × Label w

abbrev Bdy (w s : ℕ) := Fin s → Msg w

variable {w s : ℕ}

def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
def diag (i : Label w) : Signal := (i,i)

theorem send_inj : Function.Injective (@send w) := by
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp [send, Fin.ext_iff]

theorem diag_inj : Function.Injective (@diag w) := fun _ _ e => Fin.ext (congrArg Prod.fst e)

@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl

def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w

theorem Fits.mono {d} {x : Signal} (h : Fits d x) (hd : d ≤ w) : Fits w x :=
  let e := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  ⟨h.1.trans_le e, h.2.trans_le e⟩

theorem fits_diag (i : Label w) : Fits w (diag i) := ⟨i.isLt, i.isLt⟩
theorem fits_send (a : Msg w) : Fits w (send a) := ⟨a.1.isLt, a.2.isLt⟩

namespace Node

def port (p : Port) : Dart Unit := ((),p)

def legs (k : ℕ) : List (Dart Unit) := (List.ofFn port).take k

@[simp] theorem mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · rintro h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    simp only [legs, List.getElem_take, List.getElem_ofFn, port, Prod.mk.injEq,
      true_and] at e
    subst p
    simp [legs] at hi
    exact hi.1
  · intro h
    have hl : p.val < (legs k).length := by simp [legs, h, p.isLt]
    exact List.mem_iff_getElem.mpr ⟨p.val,hl,by simp only [legs, List.getElem_take, List.getElem_ofFn, Fin.eta]⟩

variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)

def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }

theorem good {k : ℕ} (hk : k ≤ 4) : (box f g).Good (legs k) where
  preconn := by rintro ⟨⟩ ⟨⟩; exact Map.reach_refl _ _
  stub _ _ := rfl
  nodup := (List.nodup_ofFn.mpr (fun _ _ e => congrArg Prod.snd e :
    Function.Injective port)).sublist (List.take_sublist _ _)
  disk := by
    intro u hu
    rw [Map.totalArea, finsum_unique]
    suffices ∀ i, k ≤ i → i ≤ 4 →
        Map.area ((legs i).map u) = Map.area ((legs k).map u) from this 4 hk le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i hi ih =>
      intro hi'
      let p : Port := ⟨i,hi'⟩
      have hz := hu.zero (port p) (by simpa [p] using hi) rfl
      have e : legs (i+1) = legs i ++ [port p] := by
        rw [legs, List.take_add_one,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi'),
          List.getElem_ofFn]
        rfl
      rw [e, List.map_append, List.map_singleton, hz, Map.area_concat_zero]
      exact ih (by omega)

theorem small {b : ℕ} (hc : Nat.card α ≤ 2^b) (hf : ∀ a, ∀ x ∈ f a, Fits b x)
    (hg : ∀ a, |g a| ≤ 1) (v) : ((box f g).rule v).Small b := by
  have fit (a : α) (p : Port) : Fits b ((f a)[p.val]?.getD (0,0)) := by
    by_cases h : p.val < (f a).length
    · rw [List.getElem?_eq_getElem h]; exact hf a _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega)]
      exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  exact ⟨hc, fun a p => (fit a p).1, fun a p => (fit a p).2, hg⟩

theorem eval {k : ℕ} (hk : k ≤ 4) (hl : ∀ a, (f a).length = k)
    (hf : Function.Injective f) (a : α) :
    (box f g).eval (legs k) (f a) = g a := by
  let A := box f g
  have eq (s : A.States) : (legs k).map (A.msg s) = f (s ()) := by
    apply List.ext_getElem
    · rw [List.length_map, hl (s ()), legs, List.length_take, List.length_ofFn, min_eq_left hk]
    · intro i h h'
      simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
      change (f (s ()))[i]?.getD _ = _
      rw [List.getElem?_eq_getElem h']
      rfl
  let s : A.States := fun _ => a
  have legally : A.Legal (legs k) s (f a) := by
    refine ⟨?_, eq s⟩
    rintro ⟨⟨⟩,p⟩ hp
    have h : (f a).length ≤ p.val := by
      rw [hl]
      exact not_lt.mp (fun e => hp ((mem_legs p).mpr e))
    change (f a)[p.val]?.getD (0,0) = ((f a)[p.val]?.getD (0,0)).swap
    rw [List.getElem?_eq_none h]
    rfl
  change A.eval (legs k) (f a) = _
  rw [Network.eval, finsum_eq_single _ s]
  · rw [if_pos legally, Network.weight, finprod_unique]
    rfl
  · intro t ht
    exact if_neg (fun h => ht (funext fun | () => hf ((eq t).symm.trans h.boundary)))

end Node

variable {d : ℕ}

def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i

namespace Decoder
open Node
open Network (left right)

theorem leaf (k : Fin s) (g : Msg w → Label d → ℤ) (hg : ∀ a i, |g a i| ≤ 1) :
    Decoder [k] (fun x i => g (x k) i) := by
  let f (p : Msg w × Label d) := [diag p.2, send p.1]
  have inj : Function.Injective f := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [f,diag_inj.eq_iff,send_inj.eq_iff]
    exact fun h h' => ⟨h',h⟩
  refine ⟨Unit, inferInstance, box f (Function.uncurry g), port 0, [port 1],
    good _ _ (by decide : 2 ≤ 4), small _ _ ?_ ?_ (fun _ => hg _ _),
    (fun a => ⟨(a ()).2,rfl⟩), rfl, by simp, fun x i => ?_⟩
  · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl
    · exact (fits_diag _).mono (by omega)
    · exact (fits_send _).mono (by omega)
  · exact eval _ _ (by decide : 2 ≤ 4) (fun _ => rfl) inj (x k,i)

variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}

theorem fork (hL : Decoder l L) (hR : Decoder r R)
    (g : Label d → Label d → Label d → ℤ)
    (hg : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l ++ r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := hL
  obtain ⟨W, _, B, q, u, hb, sb, mb, hu, hn', hR⟩ := hR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]
  have inj : Function.Injective f := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp [f,diag_inj.eq_iff]
  let C := box f (fun a => g a.2.1 a.2.2 a.1)
  let J : C.Joint B [port 0, port 1] (port 2) [] q u :=
    ⟨good _ _ (by decide : 3 ≤ 4), hb⟩
  let r' := u.map (right (V := Unit)) ++ []
  let I : J.graft.Joint A [left (port 0)] (left (port 1)) r' p t := ⟨J.good,ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ (fun _ => hg _ _ _)
    · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro a b hb
      simp [f] at hb
      rcases hb with rfl|rfl|rfl <;> exact (fits_diag _).mono (by omega)
  have legsEq : I.legs = left (left (port 0)) :: (t.map right ++ r'.map left) := by
    simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, left (left (port 0)), t.map right ++ r'.map left,
    legsEq ▸ I.good, I.small (J.small sc sb) sa, ?_, by simp [r',ht,hu], ?_, ?_⟩
  · intro a
    exact ⟨(a (.inl (.inl ()))).1,rfl⟩
  · simp [Nat.card_sum]
    omega
  intro x k
  rw [← legsEq, List.map_append]
  change I.graft.eval I.legs ([diag k] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  change J.graft.eval J.legs ([diag k, diag i] ++ r.map _) = _
  rw [← List.append_nil ([_,_] ++ _), J.eval_graft diag diag_inj mb rfl (by simp [hu])]
  apply Finset.sum_congr rfl
  intro j _
  rw [hR, diag_swap]
  congr 1
  exact eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl) inj (k,i,j)

theorem finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ)
    (hg : ∀ i, |g i| ≤ 1) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small (3*d + 2*w)) ∧
      ∀ x : Bdy w s, t.eval (encode x) = ∑ i, g i * L x i := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ht, hn, hL⟩ := h
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_id] at ht hn hL
  let f (i : Label d) := [diag i]
  let C := box f g
  let J : C.Joint A [] (port 0) [] p t := ⟨good _ _ (by decide : 1 ≤ 4), ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ hg
    · rw [Nat.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro i b hb
      simp [f] at hb; subst b
      exact (fits_diag _).mono (by omega)
  have len : J.legs.length = s := by simp [Network.Joint.legs, ht]
  have size : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum]; omega
  obtain ⟨u, hu, su, he⟩ := J.graft.to_piece J.good len (J.small sc sa) size z
  refine ⟨u,hu,su,fun x => ?_⟩
  rw [he, ← List.nil_append (List.ofFn _), ← List.append_nil ([] ++ _),
    J.eval_graft diag diag_inj ma rfl (by simp [ht])]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, diag_swap]
  congr 1
  exact eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
    (fun _ _ e => diag_inj (List.cons.inj e).1) i

end Decoder

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

lemma splice_append (l r : List (Fin s)) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice (l ++ r) (splice l x y) z := by
  funext i
  by_cases h : i ∈ l <;> simp [splice,h]

lemma splice_comm {l r : List (Fin s)} (h : l.Disjoint r) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice r y (splice l x z) := by
  funext i
  by_cases hi : i ∈ l
  · simp [splice,hi,show i ∉ r from h hi]
  · simp [splice,hi]

def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}

theorem Thin.leaf (k : Fin s) (h : Spanned τ d [k]) : Thin τ d [k] := by
  obtain ⟨rep,h⟩ := h
  choose g hg he using fun a => h (fun _ => a)
  refine ⟨rep, _, Decoder.leaf k g hg, fun x z => ?_⟩
  rw [show splice [k] x z = splice [k] (fun _ => x k) z by
    funext i
    by_cases hi : i = k <;> simp [splice,hi]]
  exact he _ _

theorem Thin.fork {l r} (hL : Thin τ d l) (hR : Thin τ d r)
    (hd : l.Disjoint r) (h : Spanned τ d (l ++ r)) : Thin τ d (l ++ r) := by
  obtain ⟨a,L,dL,eL⟩ := hL
  obtain ⟨b,R,dR,eR⟩ := hR
  obtain ⟨rep,h⟩ := h
  choose g hg eg using fun i j => h (splice l (a i) (b j))
  refine ⟨rep, _, dL.fork dR g hg, fun x z => ?_⟩
  have e : splice (l ++ r) x z = splice l x (splice r x z) := by
    rw [splice_append, show splice l x x = x by funext; simp [splice]]
  simp only [Finset.mul_sum]
  rw [e, eL]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [splice_comm hd, eR]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← splice_comm hd, splice_append, eg]
  simp only [Finset.sum_mul, mul_assoc]

theorem exists_digits (n : ℕ) (x : ℤ) (hx : |x| ≤ 2^n) :
    ∃ g : Fin (n+1) → ℤ, (∀ i, |g i| ≤ 1) ∧ x = ∑ i, 2^i.val * g i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, fun _ => by simpa using hx, by simp⟩
  | succ n ih =>
    rw [pow_succ, abs_le] at hx
    obtain ⟨g,hg,eq⟩ := ih (x/2) (by rw [abs_le]; omega)
    refine ⟨Fin.cons (x % 2) g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, abs_le]; omega
      | succ j => simpa using hg j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ,
        Fin.cons_succ, pow_succ', mul_assoc, ← Finset.mul_sum, ← eq]
      omega

def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b

theorem Piece.small.mono {t : Piece s} {b c : ℕ} (h : t.small b) (hle : b ≤ c) : t.small c :=
  fun v => (h v).mono hle

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)

theorem Thin.expand (h : Thin τ d (List.ofFn id)) (e : ℤ)
    (n : ℕ) (hb : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small (3*d + 2*w)) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,eq⟩ := h
  choose g hg eg using fun i => exists_digits n (τ (a i)) (hb _)
  choose t ht st et using fun k =>
    hM.finish (fun i => g i k) (fun i => hg i k) (e + k.val)
  refine ⟨t,st,ht,fun x => ?_⟩
  have decomp : τ x = ∑ k : Fin (n+1), 2^k.val * (t k).eval (encode x) := by
    have eq' := eq x x
    have sp (y : Bdy w s) : splice (List.ofFn id) y x = y := by
      funext; simp [splice]
    simp only [sp, eg, Finset.sum_mul] at eq'
    rw [eq', Finset.sum_comm]
    simp only [et, Finset.mul_sum, mul_assoc]
  rw [decomp]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    Piece.term, ht, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast, mul_assoc]

theorem spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Bdy w s)
    (hI : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ℤ,
      (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (a i) z) * c i) :
    Spanned τ d l := by
  classical
  obtain ⟨f⟩ : Nonempty (I ↪ Label d) := Function.Embedding.nonempty_of_card_le (by
    simpa [Label] using hI)
  refine ⟨Function.extend f a (fun _ => default), fun x => ?_⟩
  obtain ⟨c,hc,ec⟩ := h x
  refine ⟨Function.extend f c 0, fun j => ?_, fun z => ?_⟩
  · by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [f.injective.extend_apply]; exact hc i
    · rw [Function.extend_apply' _ _ _ hj]
      simp
  · rw [ec]
    refine Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) (fun i => ?_)
    · rw [Function.extend_apply' c _ _ hj]
      simp
    · rw [f.injective.extend_apply, f.injective.extend_apply]

theorem card_bdy : Fintype.card (Bdy w s) = 2^(2*w*s) := by
  simp only [Bdy, Msg, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]

theorem thin_wide (τ : Bdy w s → ℤ) (hs : 0 < s) :
    Thin τ (2*w*s) (List.ofFn id) := by
  classical
  have span (l) : Spanned τ (2*w*s) l :=
    spanned_of_small_family id card_bdy.le fun x =>
      ⟨fun y => if y = x then 1 else 0, fun y => by by_cases h : y=x <;> simp [h],
       fun z => by simp⟩
  suffices ∀ l : List (Fin s), l.Nodup → 0 < l.length → Thin τ (2*w*s) l from
    this _ (List.nodup_ofFn.mpr Function.injective_id) (by simpa)
  intro l
  induction l with
  | nil => simp
  | cons k l ih =>
    intro h _
    have hk := Thin.leaf k (span [k])
    by_cases hl : l = []
    · subst l; exact hk
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    exact hk.fork (ih hd (List.length_pos_iff.mpr hl))
      (fun _ hx => (List.mem_singleton.mp hx).symm ▸ hn) (span _)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end

section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

private theorem dissociated_size {A : Type} [AddCommGroup A] [Fintype A]
    (u : Finset A) (hu : AddDissociated (u : Set A)) :
    2^u.card ≤ Fintype.card A := by
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun t => ∑ x ∈ t.val, x)
    (fun t s e => Subtype.ext (hu (Finset.mem_powerset.mp t.property)
      (Finset.mem_powerset.mp s.property) e))

theorem signed_family {X T : Type} [Fintype X] [Fintype T]
    (φ : X → T → ℤ) {b d : ℕ}
    (hb : ∀ x t, |φ x t| ≤ 2^b)
    (hT : (b+d+2) * Fintype.card T ≤ 2^d) :
    ∃ (I : Type) (_ : Fintype I) (rep : I → X),
      Fintype.card I ≤ 2^d ∧
      ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
        ∀ t, φ x t = ∑ i, φ (rep i) t * c i := by
  classical
  let m := 2^(b+d+2)
  have : NeZero m := ⟨(Nat.two_pow_pos _).ne'⟩
  let f (x) (t) : ZMod m := φ x t
  obtain ⟨s,hs,hc,h⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated
      (s := Finset.univ.image f) (d := 2^d) fun u _ hu => by
        have h := dissociated_size u hu
        rw [Fintype.card_fun, ZMod.card] at h
        change 2^u.card ≤ (2^(b+d+2)) ^ Fintype.card T at h
        rw [← pow_mul,
          pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at h
        exact h.trans hT
  choose rep _ e using fun i : s => Finset.mem_image.mp (hs i.property)
  have hc' : Fintype.card s ≤ 2^d := by simpa
  refine ⟨s, inferInstance, rep, hc', fun x => ?_⟩
  obtain ⟨c,hsign,eq⟩ := Finset.mem_addSpan.mp <| h (Finset.mem_image_of_mem f (Finset.mem_univ x))
  have hsign' (i : s) : |c i| ≤ 1 := by rcases hsign i with h|h|h <;> simp [h]
  refine ⟨fun i => c i, hsign', fun t => ?_⟩
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := m)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
    change f x t = ∑ i : s, f (rep i) t * c i
    rw [← eq, ← s.sum_attach, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, zsmul_eq_mul, e, mul_comm]
  · have hsum : ∑ i : s, |φ (rep i) t * c i| ≤ 2^d * (2:ℤ)^b := by
      refine (Finset.sum_le_sum (g := fun _ => (2:ℤ)^b) (fun i _ => ?_)).trans ?_
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hsign' i)).trans (hb ..)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
    refine (abs_sub ..).trans_lt <| (add_le_add (hb x t)
      ((Finset.abs_sum_le_sum_abs ..).trans hsum)).trans_lt ?_
    simp only [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    nlinarith only [show 0 < (2:ℤ)^b by positivity, one_le_pow₀ (n := d) (show 1 ≤ (2:ℤ) by decide)]

variable {w s : ℕ}

theorem spanned_of_decomp {τ : Bdy w s → ℤ} {b d : ℕ}
    {l : List (Fin s)} {T : Type} [Fintype T] (piece : T → Bdy w s → ℤ)
    (sum : ∀ x, τ x = ∑ t, piece t x)
    (bound : ∀ t x, |piece t x| ≤ 2^b)
    (rect : ∀ t x y, piece t (splice l x y) * piece t (splice l y x) =
      piece t x * piece t y)
    (hT : (b+d+2) * Fintype.card T ≤ 2^d) :
    Spanned τ d l := by
  classical
  let p (t) := if h : ∃ x, piece t x ≠ 0 then h.choose else default
  let φ x t := piece t (splice l x (p t))
  obtain ⟨I,_,rep,hI,h⟩ := signed_family φ (fun _ _ => bound ..) hT
  refine spanned_of_small_family rep hI fun x => ?_
  obtain ⟨c,hc,eq⟩ := h x
  refine ⟨c,hc,fun z => ?_⟩
  simp only [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hz : ∃ a, piece t a ≠ 0
  · have hp : piece t (p t) ≠ 0 := by simpa only [p, dif_pos hz] using hz.choose_spec
    have factor (y) :
        piece t (splice l y z) * piece t (p t) =
          φ y t * piece t (splice l (p t) z) := by
      rw [← rect]
      unfold φ
      congr 2 <;> funext <;> simp +contextual [splice]
    apply mul_right_cancel₀ hp
    rw [factor, eq, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_right_comm _ (c i) _, ← factor, mul_right_comm]
  · push Not at hz
    simp [hz]

def Noncrossing (chord : ℕ → ℕ → Prop) : Prop :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

def Allowed (chord : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, chord i j → (¬ (a < i ∧ i < b ∧ b < j)) ∧ (¬ (i < a ∧ a < j ∧ j < b))

variable {chord : ℕ → ℕ → Prop} {a b : ℕ}

theorem Allowed.split (h : Allowed chord a b) (hplan : Noncrossing chord) (hab : a+1 < b) :
    ∃ m, a < m ∧ m < b ∧ Allowed chord a m ∧ Allowed chord m b := by
  classical
  let P (m) := m = a+1 ∨ chord a m
  let m := Nat.findGreatest P (b-1)
  have ham : a < m := Nat.le_findGreatest (by omega) (show P (a+1) from .inl rfl)
  have hmb : m < b := by
    have : m ≤ b-1 := Nat.findGreatest_le _
    omega
  have hm : P m := Nat.findGreatest_spec (by omega) (show P (a+1) from .inl rfl)
  have hl : Allowed chord a m := by
    intro i j hij
    rcases hm with e|e
    · omega
    · exact ⟨fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z e hij,
             fun ⟨x,y,z⟩ => hplan _ _ _ _ x y z hij e⟩
  refine ⟨m,ham,hmb,hl,fun i j hij => ?_⟩
  have hab' := h i j hij
  have hl' := hl i j hij
  refine ⟨by omega, fun hc => ?_⟩
  have : i = a := by omega
  subst i
  exact Nat.not_le_of_gt hc.2.1 (Nat.le_findGreatest (by omega) (show P j from .inr hij))

def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a

theorem mem_interval (i : Fin s) : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  rw [interval, List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    simp only [List.getElem_take, List.getElem_ofFn, id_eq]
    simp only [List.length_take,List.length_ofFn] at h
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨i.val-a, by rw [List.length_take,List.length_ofFn]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_ofFn, id_eq]
    exact Fin.ext (by dsimp; omega)

theorem interval_append {m : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    interval s a b = interval s a m ++ interval s m b := by
  have t : (interval s a b).take (m-a) = interval s a m := by
    simp only [interval, List.drop_take, List.take_take, min_eq_left (show m-a ≤ b-a by omega)]
  have d : (interval s a b).drop (m-a) = interval s m b := by
    simp only [interval, List.drop_drop, Nat.add_sub_of_le ham]
  rw [← t, ← d, List.take_append_drop]

theorem thin_noncrossing {τ : Bdy w s → ℤ} {d N : ℕ}
    (hplan : Noncrossing chord) (hs : 0 < s) (hsN : s ≤ N)
    (hc : ∀ i j, chord i j → j < N)
    (hspan : ∀ a b, Allowed chord a b → Spanned τ d (interval s a b)) :
    Thin τ d (List.ofFn id) := by
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      Thin τ d (interval s a b) by
    have hall : Allowed chord 0 N := fun i j hij => by have := hc i j hij; omega
    have he : interval s 0 N = List.ofFn id := by
      rw [interval, List.drop_zero, List.take_of_length_le (by simpa)]
    rw [← he]
    exact this N 0 N hs (by omega) (by omega) hall
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hab hlen h
    by_cases hspl : a+1 < b
    · obtain ⟨m,ham,hmb,hL,hR⟩ := h.split hplan hspl
      have h₁ := ih a m ha ham (by omega) hL
      rw [interval_append ham.le hmb.le]
      by_cases hm : m < s
      · refine h₁.fork (ih m b hm hmb (by omega) hR) ?_ ?_
        · intro i h₁ h₂
          rw [mem_interval] at h₁ h₂
          omega
        · rw [← interval_append ham.le hmb.le]
          exact hspan a b h
      · have : interval s m b = [] := by
          apply List.length_eq_zero_iff.mp
          rw [interval, List.length_drop, List.length_take, List.length_ofFn]
          omega
        rwa [this, List.append_nil]
    · have hone : (interval s a b).length = 1 := by
        rw [interval, List.length_drop, List.length_take, List.length_ofFn]
        omega
      obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp hone
      rw [hk]
      apply Thin.leaf
      rw [← hk]
      exact hspan a b h

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

abbrev Slice := ℕ → Bool

structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix S x y : mix S (mix S x y) (mix S y x) = x

instance (X : Space) : Fintype X.el := X.finite

def Space.prod (X Y : Space) : Space where
  el := X.el × Y.el
  mix S x y := (X.mix S x.1 y.1, Y.mix S x.2 y.2)
  mix_mix _ _ _ := by simp [Space.mix_mix]

def Space.atom (α : Type) [Fintype α] (i : ℕ) : Space where
  el := α
  mix S x y := if S i then x else y
  mix_mix _ _ _ := by split <;> rfl

def Space.family {V : Type} (pos : V → ℕ) (α : V → Type) [Fintype (∀ v, α v)] : Space where
  el := ∀ v, α v
  mix S x y v := if S (pos v) then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl

variable {X Y : Space} {α β : Type}

def Preserves (p : X.el → Y.el) : Prop :=
  ∀ S x y, p (X.mix S x y) = Y.mix S (p x) (p y)

def Local (i : ℕ) (f : X.el → α) : Prop :=
  ∀ S x y, f (X.mix S x y) = if S i then f x else f y

def SeparableAt (S : Slice) (g : X.el → ℤ) : Prop :=
  ∀ x y, g (X.mix S x y) * g (X.mix S y x) = g x * g y

def Separable (g : X.el → ℤ) : Prop := ∀ S, SeparableAt S g

lemma Local.post {i : ℕ} {f : X.el → α} (hf : Local i f) (p : α → β) :
    Local i (fun x => p (f x)) := fun S x y => by beta_reduce; rw [hf]; split <;> rfl

lemma Local.pull {i : ℕ} {f : Y.el → α} (hf : Local i f)
    {p : X.el → Y.el} (hp : Preserves p) :
    Local i (fun x => f (p x)) := fun S x y => by beta_reduce; rw [hp, hf]

lemma Local.pair {i : ℕ} {f : X.el → α} {g : X.el → β}
    (hf : Local i f) (hg : Local i g) :
    Local i (fun x => (f x, g x)) := fun S x y => by beta_reduce; rw [hf,hg]; split <;> rfl

lemma Local.separable {i : ℕ} {g : X.el → ℤ} (h : Local i g) : Separable g :=
  fun S x y => by rw [h,h]; split; exact rfl; exact mul_comm ..

lemma Separable.mul {g t : X.el → ℤ} (h : Separable g) (k : Separable t) :
    Separable (fun x => g x * t x) :=
  fun S x y => by rw [mul_mul_mul_comm,h,k,mul_mul_mul_comm]

lemma Separable.pull {g : Y.el → ℤ} (hg : Separable g)
    {p : X.el → Y.el} (hp : Preserves p) :
    Separable (fun x => g (p x)) := fun S x y => by beta_reduce; rw [hp,hp,hg]

structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N

lemma Edge.ext {N : ℕ} {e f : Edge N} (h1 : e.src = f.src) (h2 : e.tgt = f.tgt) : e = f := by
  cases e; cases f; simp only [Edge.mk.injEq]; exact ⟨h1, h2⟩

lemma Edge.ext_iff {N : ℕ} {e f : Edge N} : e = f ↔ e.src = f.src ∧ e.tgt = f.tgt :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => Edge.ext h1 h2⟩

variable {N : ℕ}

def Edge.code (e : Edge N) : Fin N × Fin N :=
  (⟨_, e.le.trans_lt e.lt⟩, ⟨_,e.lt⟩)

theorem Edge.inj : Function.Injective (@Edge.code N) := by
  intro e f h
  simpa [Edge.code, Edge.ext_iff] using h

instance : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj

theorem card_edge : Fintype.card (Edge N) ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ (@Edge.inj N)

def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

variable {e : Edge N}

def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x

def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

lemma Strand.combine (s t : Strand X e) :
    ∃ u : Strand X e, u.d = s.d + t.d ∧ ∀ x, u.Ok x ↔ s.Ok x ∧ t.Ok x :=
  ⟨⟨_, _, _, (s.la.pair t.la).post (pack ..), (s.lb.pair t.lb).post (pack ..)⟩,
   rfl, fun x => by simp [Ok]⟩

lemma Strand.split (s : Strand X e) {k : ℕ} (hk : k ≤ s.d) :
    ∃ (a b : X.el → Label k) (t : Strand X e),
      Local e.src a ∧ Local e.tgt b ∧ s.d = t.d + k ∧
      ∀ x, s.Ok x ↔ t.Ok x ∧ a x = b x := by
  let f : Label s.d ≃ Label (s.d - k) × Label k :=
    Fintype.equivOfCardEq (by simp [Label, ← pow_add, hk])
  refine ⟨_, _, ⟨_, _, _, s.la.post (fun i => (f i).1), s.lb.post (fun i => (f i).1)⟩,
    s.la.post (fun i => (f i).2), s.lb.post (fun i => (f i).2),
    (Nat.sub_add_cancel hk).symm, fun x => ?_⟩
  exact f.injective.eq_iff.symm.trans Prod.ext_iff

structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d

def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x

def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e

def pull {p : Y.el → X.el} (hp : Preserves p) : Web N Y :=
  ⟨fun e => ⟨_, _, _, (W.strand e).la.pull hp, (W.strand e).lb.pull hp⟩⟩

theorem ok_pull {p : Y.el → X.el} (hp : Preserves p) (y) :
    (W.pull hp).Ok y ↔ W.Ok (p y) := Iff.rfl

theorem cost_pull {p : Y.el → X.el} (hp : Preserves p) (f) :
    (W.pull hp).cost f = W.cost f := rfl

theorem zero : ∃ W : Web N X, (∀ x, W.Ok x) ∧ ∀ f, W.cost f = 0 := by
  let W : Web N X := ⟨fun _ =>
    ⟨0, fun _ => default, fun _ => default, fun _ _ _ => (ite_self ..).symm, fun _ _ _ => (ite_self ..).symm⟩⟩
  exact ⟨W, fun _ _ => rfl, fun _ => by simp [W,cost,d]⟩

private theorem change_strand (t : Strand X e) :
    ∃ V : Web N X, V.strand e = t ∧ ∀ p, p ≠ e → V.strand p = W.strand p := by
  classical
  exact ⟨⟨Function.update W.strand e t⟩, Function.update_self e t W.strand, fun _ hp => Function.update_of_ne hp ..⟩

private theorem change_effect {V : Web N X}
    (rest : ∀ p, p ≠ e → V.strand p = W.strand p)
    {k : ℕ} (hd : (V.strand e).d = (W.strand e).d + k)
    {P : X.el → Prop}
    (hok : ∀ x, (V.strand e).Ok x ↔ (W.strand e).Ok x ∧ P x) :
    (∀ x, V.Ok x ↔ W.Ok x ∧ P x) ∧ (∀ f, V.cost f = W.cost f + k * f e) := by
  classical
  constructor
  · intro x
    constructor
    · intro h
      have z := (hok x).mp (h e)
      refine ⟨fun p => ?_, z.2⟩
      by_cases hp : p = e
      · subst p; exact z.1
      · rw [← rest p hp]; exact h p
    · rintro ⟨h,hx⟩ p
      by_cases hp : p = e
      · subst p; exact (hok x).mpr ⟨h e,hx⟩
      · rw [rest p hp]; exact h p
  · intro f
    have eq (p) : V.d p = W.d p + if p = e then k else 0 := by
      unfold d
      by_cases hp : p = e
      · subst p; simpa
      · simp [rest p hp,hp]
    simp [cost, eq, add_mul, Finset.sum_add_distrib]

theorem add (t : Strand X e) :
    ∃ V : Web N X, (∀ x, V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      (∀ f, V.cost f = W.cost f + t.d * f e) := by
  obtain ⟨u,hd,hok⟩ := (W.strand e).combine t
  obtain ⟨V,rfl,rest⟩ := W.change_strand u
  exact ⟨V, W.change_effect rest hd hok⟩

theorem split {k : ℕ} (hd : k ≤ W.d e) :
    ∃ (a b : X.el → Label k) (V : Web N X),
      Local e.src a ∧ Local e.tgt b ∧
      (∀ p, p ≠ e → V.d p = W.d p) ∧
      (∀ x, W.Ok x ↔ V.Ok x ∧ a x = b x) ∧
      (∀ f, W.cost f = V.cost f + k * f e) := by
  obtain ⟨a,b,t,ha,hb,h,hok⟩ := (W.strand e).split hd
  obtain ⟨V,rfl,rest⟩ := W.change_strand t
  exact ⟨a,b,V,ha,hb,fun p hp => congrArg Strand.d (rest p hp),
    V.change_effect (fun p hp => (rest p hp).symm) h hok⟩

abbrev Tag (S : Slice) :=
  (p : {e : Edge N // e.cuts S}) → Label (W.d p)

variable (S : Slice)

open Classical in
theorem card_tag :
    Fintype.card (W.Tag S) =
    2 ^ ∑ e, (if Edge.cuts S e then W.d e else 0) := by
  rw [Fintype.card_pi]
  simp only [Label, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun e he => if_neg (fun h => he ⟨⟨_,h⟩,rfl⟩)) (fun e => (if_pos e.property).symm)

def tag (x : X.el) : W.Tag S :=
  fun p => (W.strand p).a x

variable {S}

theorem rect {t : W.Tag S} {x y}
    (hx : W.Ok x ∧ W.tag S x = t) (hy : W.Ok y ∧ W.tag S y = t) :
    W.Ok (X.mix S x y) ∧ W.tag S (X.mix S x y) = t := by
  constructor
  · intro e
    unfold Strand.Ok
    rw [(W.strand e).la, (W.strand e).lb, ← hx.1 e, ← hy.1 e]
    by_cases h : S e.src = S e.tgt
    · rw [h]
    · have ht : e.cuts S := by simpa [Edge.cuts]
      have eq : (W.strand e).a x = (W.strand e).a y :=
        congrFun (hx.2.trans hy.2.symm) ⟨e,ht⟩
      simp [eq]
  · funext p
    rw [tag, (W.strand p).la]
    split
    · exact congrFun hx.2 p
    · exact congrFun hy.2 p

def Fat (k a b : ℕ) : Prop :=
  ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

end Web

def inc (i : ℕ) (e : Edge N) : ℕ :=
  (if i = e.src then 1 else 0) + (if i = e.tgt then 1 else 0)

def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)

def potential (e : Edge N) : ℕ :=
  (e.tgt - e.src) * (N - (e.tgt - e.src))

lemma thin_cut_bound (W : Web N X) {k a b : ℕ} (h : Allowed (W.Fat k) a b) :
    ∑ e, (if Edge.cuts (band a b) e then W.d e else 0)
    ≤ W.cost (inc a) + W.cost (inc b) + (N*N)*k := by
  suffices ∀ e, (if Edge.cuts (band a b) e then W.d e else 0)
      ≤ W.d e * inc a e + W.d e * inc b e + k by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, Finset.card_univ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_edge) _
  intro e
  split
  next hcut =>
    by_cases hd : k ≤ W.d e
    · have hall := h _ _ ⟨e,rfl,rfl,hd⟩
      have he := e.le
      have touch : a = e.src ∨ a = e.tgt ∨ b = e.src ∨ b = e.tgt := by
        have : ¬((a ≤ e.src ∧ e.src < b) ↔ (a ≤ e.tgt ∧ e.tgt < b)) := by
          intro eq
          simp [Edge.cuts, band, eq] at hcut
        omega
      have hi : 1 ≤ inc a e + inc b e := by
        rcases touch with t|t|t|t <;> unfold inc <;> rw [if_pos t] <;> omega
      rw [← mul_add]
      exact (Nat.le_mul_of_pos_right _ hi).trans (Nat.le_add_right ..)
    · omega
  next => exact Nat.zero_le _

lemma potential_le (e : Edge N) : potential e ≤ N*N :=
  Nat.mul_le_mul ((Nat.sub_le ..).trans e.lt.le) (Nat.sub_le ..)

lemma energy_le (W : Web N X) {d : ℕ} (h : ∀ i, W.cost (inc i) ≤ d) :
    W.cost potential ≤ (N*N)*(d*(N*N)) := by
  suffices ∀ e, W.d e * potential e ≤ d * (N*N) by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    exact Nat.mul_le_mul_right _ card_edge
  intro e
  refine Nat.mul_le_mul ?_ (potential_le e)
  calc
    W.d e ≤ W.d e * inc e.src e := Nat.le_mul_of_pos_right _ (by unfold inc; rw [if_pos rfl]; omega)
    _ ≤ W.cost (inc e.src) :=
      Finset.single_le_sum (f := fun p => W.d p * inc e.src p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ ≤ d := h _

def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)

abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

lemma SeparableAt.trace {S : Slice} {g : (X.prod Y).el → ℤ} (hg : SeparableAt S g) :
    SeparableAt S (fun x : X.el => ∑ y : Y.el, g (x,y)) := by
  intro x x'
  let σ (p : Y.el × Y.el) := (Y.mix S p.1 p.2, Y.mix S p.2 p.1)
  have hs : Function.Involutive σ := fun ⟨_,_⟩ => by simp [σ, Space.mix_mix]
  beta_reduce
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (hs.toPerm σ) _ _ (fun p => (hg (x,p.1) (x',p.2)).symm)

open Classical in
lemma SeparableAt.mask {S : Slice} {g : X.el → ℤ} (hg : SeparableAt S g)
    (P : X.el → Prop) [DecidablePred P] (h : ∀ x y, P x → P y → P (X.mix S x y)) :
    SeparableAt S (fun x => if P x then g x else 0) := by
  intro x y
  have iff : P (X.mix S x y) ∧ P (X.mix S y x) ↔ P x ∧ P y := by
    constructor
    · rintro ⟨a,b⟩
      simpa [Space.mix_mix] using And.intro (h _ _ a b) (h _ _ b a)
    · rintro ⟨a,b⟩
      exact ⟨h _ _ a b, h _ _ b a⟩
  beta_reduce
  simp only [ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ← ite_and, hg x y, iff]

namespace Polygon

variable {w s : ℕ} (P : Polygon N w s)

open Classical in
def eval (x : Bdy w s) : ℤ :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0

structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w

def energy := P.web.cost potential

variable {P} {C : ℕ}

theorem Small.sum_bound (h : P.Small C)
    (q : P.Ω.el → Prop) [DecidablePred q] (x : Bdy w s) :
    |∑ y, if q y then P.g (x,y) else 0| ≤ 2^((2*C)*w) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℤ)^(C*w)) (fun _ _ => ?_)).trans ?_
  · split
    · exact h.weight _
    · rw [abs_zero]; exact pow_nonneg (by decide) _
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      two_mul, add_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (pow_nonneg (by decide) _)

theorem Small.eval_bound (h : P.Small C) (x : Bdy w s) :
    |P.eval x| ≤ 2^((2*C)*w) := by
  classical
  exact h.sum_bound (fun y => P.web.Ok (x,y)) x

theorem Small.interval_span (h : P.Small C)
    {a b k : ℕ} (hk : (N*N)*k ≤ w) (hall : Allowed (P.web.Fat k) a b)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w)) :
    Spanned P.eval (100*w) (interval s a b) := by
  classical
  let S := band a b
  let good (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  let kernel t z := if good t z then P.g z else 0
  let part t (x : Bdy w s) := ∑ y : P.Ω.el, kernel t (x,y)
  have sep t : SeparableAt S (kernel t) :=
    (P.sep S).mask (good t) (fun _ _ => P.web.rect)
  have sp (x y : Bdy w s) :
      splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if _ then _ else _) = if S i.val then x i else y i
    simp [mem_interval, S, band]
  refine spanned_of_decomp part ?_ (fun t x => h.sum_bound (fun y => good t (x,y)) x) ?_ ?_
  · intro x
    unfold eval part
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : P.web.Ok (x,y) <;> simp [kernel,good,hy]
  · intro t x y
    rw [sp,sp]
    exact (sep t).trace x y
  · have ht : Fintype.card (P.web.Tag S) ≤ 2^(65*w) := by
      rw [Web.card_tag]
      refine Nat.pow_le_pow_right (by decide) ((thin_cut_bound _ hall).trans ?_)
      have := h.load a
      have := h.load b
      omega
    refine (Nat.mul_le_mul hsave ht).trans ?_
    rw [← pow_add, ← add_mul]

theorem Small.thin (h : P.Small C)
    {k : ℕ} (hk : (N*N)*k ≤ w) (hs : 0 < s) (hsN : s ≤ N)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w))
    (hplan : Noncrossing (P.web.Fat k)) :
    Thin P.eval (100*w) (List.ofFn id) := by
  refine thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => h.interval_span hk ha hsave)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {N w : ℕ} {X : Space}

def hit (i : ℕ) (p : ℕ) : ℕ := if i = p then 1 else 0

theorem Web.link (W : Web N X)
    {i j : ℕ} (hi : i < N) (hj : j < N)
    {a b : X.el → Msg w} (ha : Local i a) (hb : Local j b) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ send (a z) = send (b z)) ∧
      (∀ p, V.cost (inc p) = W.cost (inc p) + (w+w) * (hit p i + hit p j)) := by
  simp only [send_inj.eq_iff]
  rcases le_total i j with h|h
  · obtain ⟨V,ok,cost⟩ := W.add (e := ⟨i,j,h,hj⟩)
      ⟨_,_,_,ha.post (pack ..),hb.post (pack ..)⟩
    refine ⟨V,?_,fun _ => cost _⟩
    simpa [Strand.Ok] using ok
  · obtain ⟨V,ok,cost⟩ := W.add (e := ⟨j,i,h,hi⟩)
      ⟨_,_,_,hb.post (pack ..),ha.post (pack ..)⟩
    refine ⟨V,fun z => ?_,fun p => ?_⟩
    · rw [eq_comm]
      simpa [Strand.Ok] using ok z
    · rw [add_comm (hit p i)]
      exact cost _

variable {I : Type}

theorem few_hits {f : I → Dart ℕ} (hf : Function.Injective f)
    (s : Finset I) (p : ℕ) :
    ∑ i ∈ s, hit p (f i).1 ≤ 4 := by
  let t := s.filter (fun i => p = (f i).1)
  have inj : Function.Injective (fun i : t => (f i).2) := fun i j e =>
    Subtype.ext <| hf <| Prod.ext
      (((Finset.mem_filter.mp i.property).2).symm.trans (Finset.mem_filter.mp j.property).2) e
  rw [show ∑ i ∈ s, hit p (f i).1 = ∑ _i ∈ t, (1:ℕ) from
    (Finset.sum_filter (fun i => p = (f i).1) (fun _ => (1:ℕ))).symm]
  simpa [Port] using Fintype.card_le_of_injective _ inj

theorem Web.links (W : Web N X) (s : Finset I)
    (f g : I → Dart ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfN : ∀ i, (f i).1 < N) (hgN : ∀ i, (g i).1 < N)
    {a b : I → X.el → Msg w} (ha : ∀ i, Local (f i).1 (a i)) (hb : ∀ i, Local (g i).1 (b i)) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) ≤ W.cost (inc p) + 16*w) := by
  classical
  suffices ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) =
        W.cost (inc p) + (w+w) * ∑ i ∈ s, (hit p (f i).1 + hit p (g i).1)) by
    obtain ⟨V,ok,cost⟩ := this
    refine ⟨V,ok,fun p => ?_⟩
    rw [cost,Finset.sum_add_distrib, show 16*w = (w+w)*(4+4) by omega]
    exact add_le_add le_rfl (Nat.mul_le_mul_left _
      (add_le_add (few_hits hf s p) (few_hits hg s p)))
  induction s using Finset.induction_on with
  | empty => exact ⟨W, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,ok,cost⟩ := ih
    obtain ⟨V',ok',cost'⟩ := V.link (hfN i) (hgN i) (ha i) (hb i)
    refine ⟨V',fun z => ?_,fun p => ?_⟩
    · rw [ok',ok,Finset.forall_mem_insert,and_assoc]
      exact and_congr_right (fun _ => and_comm)
    · rw [cost',cost,Finset.sum_insert hi]
      conv => rhs; rw [mul_add]
      omega

variable {V : Type} [Finite V] {s K : ℕ}

theorem leg_bound (hK : Nat.card V ≤ K)
    {leg : Fin s → Dart V} (hinj : Function.Injective leg) : s ≤ 4*K := by
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
  omega

theorem initial (hK : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (leg : Fin s → Dart V) (hinj : Function.Injective leg) :
    ∃ P : Polygon (4*K) w s, P.Small K ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  let pos (v) := ((Fintype.equivFin V) v).val
  have posN (v) : pos v < 4*K :=
    ((Fintype.equivFin V v).isLt).trans_le (by rw [Fintype.card_eq_nat_card]; omega)
  let place := onDart pos
  have place_inj : Function.Injective place :=
    fun _ _ e => Prod.ext
      ((Fintype.equivFin V).injective (Fin.ext (congrArg Prod.fst e))) (congrArg (fun d : Dart ℕ => d.2) e)
  let Ω := Space.family pos (fun v => (r v).state)
  let Y := Joint w s Ω
  have local_state (v) : Local (pos v) (fun z : Y.el => z.2 v) := fun _ _ _ => rfl
  let msg (d : Dart V) (z : Y.el) : Msg w :=
    (⟨_, (hr d.1).fst (z.2 d.1) d.2⟩, ⟨_, (hr d.1).snd (z.2 d.1) d.2⟩)
  have hm (d) : Local (pos d.1) (msg d) :=
    (local_state d.1).post (fun u =>
      ((⟨_, (hr d.1).fst u d.2⟩, ⟨_, (hr d.1).snd u d.2⟩) : Msg w))
  have ht (i : Fin s) : Local i.val (fun z : Y.el => z.1 i) := fun _ _ _ => rfl
  obtain ⟨W₀,ok₀,cost₀⟩ := Web.zero (N := 4*K) (X := Y)
  obtain ⟨W₁,ok₁,cost₁⟩ := W₀.links (Finset.univ.filter (fun d => d ∉ Set.range leg))
    (place ∘ G.flip) place (place_inj.comp G.involutive.injective) place_inj
    (fun _ => posN _) (fun _ => posN _)
    (a := fun d => msg (G.flip d)) (b := fun d z => (msg d z).swap)
    (fun _ => hm _) (fun _ => (hm _).post Prod.swap)
  obtain ⟨W,ok,cost⟩ := W₁.links Finset.univ (place ∘ leg) (fun i => (i.val,0))
    (place_inj.comp hinj) (fun _ _ e => Fin.ext (congrArg Prod.fst e))
    (fun _ => posN _) (fun i => i.isLt.trans_le (leg_bound hK hinj))
    (a := fun i => msg (leg i)) (fun _ => hm _) ht
  have matched (x : Bdy w s) (y : Ω.el) :
      W.Ok (x,y) ↔ G.Matched leg (encode x) (LocalRule.messages r y) := by
    let z : Y.el := (x,y)
    change W.Ok z ↔ _
    rw [ok z, ok₁ z]
    simp only [ok₀ z, true_and, Finset.mem_filter, Finset.mem_univ, forall_const]
    exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.flip,h.leg⟩⟩
  let g (z : Y.el) := ∏ v, (r v).wt (z.2 v)
  have sep : Separable g := by
    intro S z u
    unfold g
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((local_state v).post (r v).wt).separable S z u
  let P : Polygon (4*K) w s := ⟨Ω, W, g, sep⟩
  refine ⟨P, ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    refine (LocalRule.card_states hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_comm K]
    exact Nat.mul_le_mul_left _ hK
  · intro z
    exact (LocalRule.abs_prod_wt hr z.2).trans (one_le_pow₀ (by decide))
  · intro i
    have := cost₁ i
    rw [cost₀] at this
    exact (cost i).trans (by omega)
  · change (∑ y : Ω.el, if W.Ok (x,y) then g (x,y) else 0) = _
    simp only [matched]
    exact (G.partition_eq ..).symm

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

variable {N w s k : ℕ}

namespace Quad
variable (q : Quad N)

def e13 : Edge N :=
  ⟨q.a, q.c, (q.ab.trans q.bc).le, q.cd.trans q.bound⟩
def e24 : Edge N :=
  ⟨q.b, q.d, (q.bc.trans q.cd).le, q.bound⟩

def e12 : Edge N :=
  ⟨q.a, q.b, q.ab.le, q.bc.trans (q.cd.trans q.bound)⟩
def e34 : Edge N :=
  ⟨q.c, q.d, q.cd.le, q.bound⟩
def e23 : Edge N :=
  ⟨q.b, q.c, q.bc.le, q.cd.trans q.bound⟩
def e14 : Edge N :=
  ⟨q.a, q.d, (q.ab.trans (q.bc.trans q.cd)).le, q.bound⟩

def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
def vert (f : Edge N → ℕ) := f q.e23 + f q.e14

lemma horiz_inc (i : ℕ) : q.horiz (inc i) = q.cross (inc i) := by
  let f (p) : ℕ := if i = p then 1 else 0
  change f q.a + f q.b + (f q.c + f q.d) = f q.a + f q.c + (f q.b + f q.d)
  exact add_add_add_comm ..

lemma vert_inc (i : ℕ) : q.vert (inc i) = q.cross (inc i) := by
  let f (p) : ℕ := if i = p then 1 else 0
  change f q.b + f q.c + (f q.a + f q.d) = f q.a + f q.c + (f q.b + f q.d)
  omega

private lemma potential_cast (e : Edge N) :
    (potential e : ℤ) = (e.tgt - (e.src:ℤ)) * (N - (e.tgt - (e.src:ℤ))) := by
  rw [potential, Nat.cast_mul, Nat.cast_sub ((Nat.sub_le ..).trans e.lt.le),
    Nat.cast_sub e.le]

lemma horiz_potential : q.horiz potential < q.cross potential := by
  rw [← Int.ofNat_lt]
  simp only [horiz, cross, Nat.cast_add, potential_cast, e12, e34, e13, e24]
  have h₁ : 0 < (q.c:ℤ) - q.b := by have := q.bc; omega
  have h₂ : 0 < (N:ℤ) - (q.d - (q.a:ℤ)) := by have := q.bound; omega
  linarith only [mul_pos h₁ h₂]

lemma vert_potential : q.vert potential < q.cross potential := by
  rw [← Int.ofNat_lt]
  simp only [vert, cross, Nat.cast_add, potential_cast, e23, e14, e13, e24]
  have h₁ : 0 < (q.b:ℤ) - q.a := by have := q.ab; omega
  have h₂ : 0 < (q.d:ℤ) - q.c := by have := q.cd; omega
  linarith only [mul_pos h₁ h₂]

lemma drop {u v : ℕ} (h : u+v ≤ k) :
    (u*q.horiz potential + v*q.vert potential) + k ≤ k*q.cross potential := by
  have hh := q.horiz_potential
  have hv := q.vert_potential
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_mul, add_mul]
  have hm (n x : ℕ) (hx : x < q.cross potential) :
      n*x + n ≤ n*q.cross potential := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hx
  have := hm u _ hh
  have := hm v _ hv
  have := hm r 0 (by omega)
  omega

end Quad

namespace Polygon

variable {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f

theorem spot (h : ¬ Noncrossing (P.web.Fat k)) : Nonempty (P.Spot k) := by
  unfold Noncrossing at h
  push Not at h
  obtain ⟨_,_,_,_,ab,bc,cd,⟨e,rfl,rfl,he⟩,⟨p,rfl,rfl,hp⟩,_⟩ := h
  obtain ⟨a,c,W,la,lc,dW,okW,costW⟩ := P.web.split he
  have hwp : k ≤ W.d p := by
    rw [dW p (fun e => ab.ne (congrArg _ e.symm))]
    exact hp
  obtain ⟨b,d,V,lb,ld,_,okV,costV⟩ := W.split hwp
  refine ⟨⟨⟨_,_,_,_,ab,bc,cd,p.lt⟩, a,b,c,d,la,lb,lc,ld,V,fun z => ?_,fun f => ?_⟩⟩
  · rw [okW,okV,and_assoc,@and_comm (b z = d z)]
  · rw [costW,costV,Quad.cross]
    change _ = _ + k * (f e + f p)
    rw [mul_add]
    omega

namespace Spot
variable (spt : P.Spot k)

include spt in
theorem floor : k ≤ P.energy := by
  rw [energy, spt.cost]
  exact (Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt spt.q.horiz_potential)).trans (Nat.le_add_left ..)

open Classical in
def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0

def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

theorem eval_test (x : Bdy w s) :
    P.eval x = ∑ y : P.Ω.el, spt.kernel (x,y) * spt.test (x,y) := by
  classical
  unfold eval
  apply Finset.sum_congr rfl
  intro y _
  simp only [kernel, test, mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr ((spt.ok (x,y)).trans and_comm) rfl rfl

def resolved (t : Term k) (z : P.All.el) : ℤ :=
  t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2

open Classical in
theorem contract (z : P.All.el) :
    spt.resolved t z = ∑ r, if linked t r then spt.weight t z r else 0 := by
  let f : Label t.u × Label t.u × Label t.v × Label t.v → Tuple t
    | (i,j,a,b) => ((i,b),(i,a),(j,a),(j,b))
  let g (r : Tuple t) := (r.1.1, r.2.2.1.1, r.2.1.2, r.1.2)
  have hf : Function.LeftInverse g f := fun ⟨_,_,_,_⟩ => rfl
  calc
    _ = ∑ x, spt.weight t z (f x) := by
      rw [resolved,Term.contract]
      simp only [Fintype.sum_prod_type, f, weight]
    _ = _ := by
      refine Fintype.sum_of_injective f hf.injective _ _ (fun r hr => if_neg ?_) ?_
      · rintro ⟨e₁,e₂,e₃,e₄⟩
        exact hr ⟨g r, Prod.ext rfl (Prod.ext (Prod.ext e₁ rfl)
          (Prod.ext (Prod.ext rfl e₃) (Prod.ext e₂ e₄)))⟩
      · rintro ⟨_,_,_,_⟩
        exact (if_pos ⟨rfl,rfl,rfl,rfl⟩).symm

theorem aux_card : Fintype.card (spt.aux t).el ≤ 2^(4*k) := by
  change Fintype.card (Tuple t) ≤ _
  simp only [Tuple, Color, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := t.width; omega)

theorem weight_bound {B : ℕ} (ht : t.Small B) (z : P.All.el) (r : Tuple t) :
    |spt.weight t z r| ≤ 2^(4*(B*k)) := by
  rcases ht with ⟨-,h₁,h₂,h₃,h₄⟩
  unfold weight
  rw [abs_mul,abs_mul,abs_mul]
  rw [show 4*(B*k) = (B*k)+(B*k)+(B*k)+(B*k) by omega, pow_add,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul (mul_le_mul (h₁ ..) (h₂ ..) (abs_nonneg _) (by positivity))
    (h₃ ..) (abs_nonneg _) (by positivity)) (h₄ ..) (abs_nonneg _) (by positivity)

abbrev AuxΩ := P.Ω.prod (spt.aux t)
abbrev New := Joint w s (spt.AuxΩ t)

def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
def snd (z : (spt.New t).el) : Tuple t := z.2.2

theorem proj : Preserves (spt.fst t) := fun _ _ _ => rfl

theorem aux_local :
    Local spt.q.a (fun z => (spt.snd t z).1) ∧
    Local spt.q.b (fun z => (spt.snd t z).2.1) ∧
    Local spt.q.c (fun z => (spt.snd t z).2.2.1) ∧
    Local spt.q.d (fun z => (spt.snd t z).2.2.2) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)

theorem sep : Separable (spt.newKernel t) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  have p := spt.proj t
  have a := (((spt.la.pull p).pair ha).post (fun r => t.t₁ r.1 r.2.1 r.2.2)).separable
  have b := (((spt.lb.pull p).pair hb).post (fun r => t.t₂ r.1 r.2.1 r.2.2)).separable
  have c := (((spt.lc.pull p).pair hc).post (fun r => t.t₃ r.1 r.2.1 r.2.2)).separable
  have d := (((spt.ld.pull p).pair hd).post (fun r => t.t₄ r.1 r.2.1 r.2.2)).separable
  exact (P.sep.pull p).mul (((a.mul b).mul c).mul d)

theorem new_web :
    ∃ W : Web N (spt.New t),
      (∀ z, W.Ok z ↔ spt.core.Ok (spt.fst t z) ∧ linked t (spt.snd t z)) ∧
      (∀ f, W.cost f =
        spt.core.cost f + (t.u * spt.q.horiz f + t.v * spt.q.vert f)) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  obtain ⟨W₁,ok₁,c₁⟩ := (spt.core.pull (spt.proj t)).add (e := spt.q.e12)
    ⟨t.u, _, _, ha.post Prod.fst, hb.post Prod.fst⟩
  obtain ⟨W₂,ok₂,c₂⟩ := W₁.add (e := spt.q.e34)
    ⟨t.u, _, _, hc.post Prod.fst, hd.post Prod.fst⟩
  obtain ⟨W₃,ok₃,c₃⟩ := W₂.add (e := spt.q.e23)
    ⟨t.v, _, _, hb.post Prod.snd, hc.post Prod.snd⟩
  obtain ⟨W₄,ok₄,c₄⟩ := W₃.add (e := spt.q.e14)
    ⟨t.v, _, _, ha.post Prod.snd, hd.post Prod.snd⟩
  refine ⟨W₄, fun z => ?_, fun f => ?_⟩
  · simp only [ok₄,ok₃,ok₂,ok₁,Web.ok_pull,and_assoc]
    rfl
  · simp only [c₄,c₃,c₂,c₁,Web.cost_pull,Quad.horiz,Quad.vert,mul_add,add_assoc]

theorem child {C B : ℕ} (hk : k ≤ w) (hP : P.Small C) (ht : t.Small B) :
    ∃ Q : Polygon N w s,
      Q.Small (C + 4*B + 4) ∧ Q.energy + k ≤ P.energy ∧
      ∀ x, Q.eval x =
        ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, fun x => ?_⟩
  · change Fintype.card (P.Ω.el × (spt.aux t).el) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hP.card (spt.aux_card t)).trans ?_
    rw [← pow_add, add_mul, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro z
    change |spt.newKernel t z| ≤ _
    rw [newKernel, abs_mul]
    refine (mul_le_mul (hP.weight _) (spt.weight_bound t ht ..)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, add_mul, add_mul, mul_assoc]
    have := Nat.mul_le_mul_left B hk
    exact pow_le_pow_right₀ (by decide) (by omega)
  · intro i
    change W.cost _ ≤ _
    refine le_trans ?_ (hP.load i)
    rw [cost, spt.cost, Quad.horiz_inc, Quad.vert_inc, ← add_mul]
    exact add_le_add le_rfl (Nat.mul_le_mul_right _ t.width)
  · change W.cost _ + k ≤ P.web.cost _
    rw [cost, spt.cost, add_assoc]
    exact add_le_add le_rfl (spt.q.drop t.width)
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl

end Spot
end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
def Above (k : ℤ) (x : ℝ) := ∃ z : ℤ, x = (2:ℝ)^k * z

section
variable {k l : ℤ} {x y : ℝ}

theorem Below.mono (h : Below k x) (e : k ≤ l) : Below l x :=
  le_trans h (zpow_le_zpow_right₀ (by norm_num) e)

theorem Below.zero (k) : Below k 0 := by unfold Below; rw [abs_zero]; exact zpow_nonneg (by norm_num) _
theorem Below.pow (k) : Below k ((2:ℝ)^k) :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le

theorem Below.int {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below, zpow_natCast]
  exact_mod_cast h

theorem Below.neg (h : Below k x) : Below k (-x) := by rwa [Below,abs_neg]

theorem Below.add (h : Below k x) (j : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add h j)

theorem Below.sub (h : Below k x) (j : Below k y) : Below (k+1) (x-y) := h.add j.neg

theorem Below.mul (h : Below k x) (j : Below l y) : Below (k+l) (x*y) := by
  rw [Below, abs_mul, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]
  exact mul_le_mul h j (abs_nonneg _) (zpow_nonneg (by norm_num) _)

theorem Below.sum {I : Type} [Fintype I] {f : I → ℝ}
    (h : ∀ i, Below k (f i)) {n : ℕ} (hc : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast]
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℝ)^k) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)

theorem Above.zero (k) : Above k 0 := ⟨0, by simp⟩
theorem Above.pow (k) : Above k ((2:ℝ)^k) := ⟨1, by simp⟩
theorem Above.int (z : ℤ) : Above 0 z := ⟨z, by simp⟩

theorem Above.mono (h : Above k x) (e : l ≤ k) : Above l x := by
  obtain ⟨z,rfl⟩ := h
  let n := (k-l).toNat
  refine ⟨2^n*z, ?_⟩
  conv => lhs; rw [show k = l + n by omega]
  simp [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]

theorem Above.add (h : Above k x) (j : Above k y) : Above k (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a+b, by rw [Int.cast_add,mul_add]⟩

theorem Above.sub (h : Above k x) (j : Above k y) : Above k (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a-b, by rw [Int.cast_sub,mul_sub]⟩

theorem Above.mul (h : Above k x) (j : Above l y) : Above (k+l) (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a*b, by rw [Int.cast_mul, mul_mul_mul_comm,
    zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]⟩

theorem Above.sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Above k (f i)) :
    Above k (∑ i, f i) := by
  choose z e using h
  exact ⟨∑ i, z i, by simp [e,Finset.mul_sum]⟩

theorem strip (h : Above k x) {n : ℕ} (b : Below (k+n) x) :
    ∃ z : ℤ, |z| ≤ 2^n ∧ x = (2:ℝ)^k * z := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have p : 0 < (2:ℝ)^k := zpow_pos (by norm_num) _
  rw [Below, abs_mul, abs_of_pos p, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num),
    zpow_natCast] at b
  exact_mod_cast le_of_mul_le_mul_left b p

end

def Almost (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above m z ∧ Below (-(m:ℤ)) (x-y-z)

namespace Almost
variable {m n : ℕ} {x y : ℝ}

theorem refl (m x) : Almost m x x :=
  ⟨0, Above.zero _, by rw [sub_self, sub_zero]; exact Below.zero _⟩

theorem mono (h : Almost m x y) (e : n ≤ m) : Almost n x y := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,a.mono (by omega),b.mono (by omega)⟩

theorem trans {z} (h : Almost (m+1) x y) (j : Almost (m+1) y z) :
    Almost m x z := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := j
  refine ⟨u+v,(a.add c).mono (by omega),?_⟩
  rw [show x-z-(u+v) = (x-y-u)+(y-z-v) by ring]
  exact (b.add d).mono (by omega)

theorem scale (h : Almost m x y) {z : ℝ} {k : ℕ}
    (a : Above (-(k:ℤ)) z) (b : Below k z) (e : k+n ≤ m) :
    Almost n (z*x) (z*y) := by
  obtain ⟨u,c,d⟩ := h
  refine ⟨z*u,(a.mul c).mono (by omega),?_⟩
  rw [← mul_sub, ← mul_sub]
  exact (b.mul d).mono (by omega)

theorem sum {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, Almost m (f i) (g i))
    {k : ℕ} (hc : Fintype.card I ≤ 2^k) (e : k+n ≤ m) :
    Almost n (∑ i, f i) (∑ i, g i) := by
  choose z a b using h
  refine ⟨∑ i, z i, (Above.sum a).mono (by omega), ?_⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Below.sum b hc).mono (by omega)

end Almost

open Filter

theorem tendsto_div_const (D : ℕ) (hD : 0 < D) :
    Tendsto (fun w : ℕ => w/D) atTop atTop :=
  tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (n*D)).mono (fun _ h => (Nat.le_div_iff_mul_le hD).mpr h)

theorem eventually_exp (a b D : ℕ) (hD : 0 < D) :
    ∀ᶠ w : ℕ in atTop, a*w+b ≤ 2^(w/D) := by
  let d := D*2
  have hd : 0 < d := Nat.mul_pos hD (by decide)
  filter_upwards [(tendsto_div_const d hd).eventually
    (eventually_ge_atTop (a*d+b))] with w h
  let n := w/d
  change a*d+b ≤ n at h
  have hw : w ≤ d*(n+1) := by
    rw [mul_comm,add_mul,one_mul]
    exact (Nat.lt_div_mul_add hd).le
  calc
    a*w+b ≤ a*(d*(n+1))+b*(n+1) :=
      add_le_add (Nat.mul_le_mul_left _ hw) (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ 2^n * 2^n := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul (h.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have : n = w/D/2 := (Nat.div_div_eq_div_mul ..).symm
      omega

theorem div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) :
    w ≤ (2*D)*(w/D) := by
  rw [mul_assoc,mul_comm D]
  have h : D ≤ w/D*D := Nat.le_mul_of_pos_left _ (Nat.div_pos hw hD)
  have := Nat.lt_div_mul_add (a := w) hD
  omega

namespace Polygon

open Crossing

variable {N w s k C B : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

variable {P : Polygon N w s}

theorem Approx.of_thin {n d : ℕ} (h : Thin P.eval (100*w) (List.ofFn id))
    (hP : P.Small C) (hd : 2*C*w+1 ≤ 2^d) :
    P.Approx n d := by
  obtain ⟨t,ht,_,eq⟩ := h.expand 0 _ hP.eval_bound
  simp only [zpow_zero,one_mul] at eq
  exact ⟨_, inferInstance, t, by simpa, fun i => (ht i).mono (by omega),
    fun x => by rw [← eq]; exact Almost.refl ..⟩

theorem Approx.combine {n m d d₁ d₂ r cap : ℕ}
    (e : Fin r → ℤ) (he : ∀ i, |e i| ≤ cap)
    (Q : Fin r → Polygon N w s) (ha : ∀ i, (Q i).Approx m d₂)
    (hp : ∀ x, Almost (n+1) (P.eval x)
      (∑ i, (2:ℝ)^(e i) * ((Q i).eval x : ℝ)))
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d) (hm : cap + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose I fin t hc ht ha using ha
  let u (p : Sigma I) : Piece s :=
    { t p.1 p.2 with e := e p.1 + (t p.1 p.2).e }
  refine ⟨_, inferInstance, u, ?_, fun p => ht p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hd
  · apply (hp x).trans
    rw [Fintype.sum_sigma]
    refine Almost.sum (fun i => ?_) (k := d₁) (by simpa) le_rfl
    have eq (j) : (u ⟨i,j⟩).term x = (2:ℝ)^(e i) * (t i j).term x := by
      change (2:ℝ)^(e i + (t i j).e) * ((t i j).eval _ : ℝ) = _
      rw [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]
      rfl
    simp only [eq, ← Finset.mul_sum]
    have hb := abs_le.mp (he i)
    exact (ha i x).scale ((Above.pow _).mono hb.1) ((Below.pow _).mono hb.2) hm

theorem Spot.approx (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {r prec n m d d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*B+4) → Q.energy + k ≤ P.energy → Q.Approx m d₂)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : B*k + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ he eq using fun i => spot.child (t i) hk hP (ht i)
  refine Approx.combine (fun i => (t i).e) (fun i => (ht i).1) Q
    (fun i => ih _ (hQ i) (he i)) ?_ hr hd hm
  intro x
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^(C*w) := by
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int hb) hp

private theorem depth_lemma (cross : CrossingRule) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    obtain ⟨B,hcross⟩ := cross R (D*2) (by omega)
    have hchild := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD] with w hw child ge grows
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx hP hk (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [add_mul,add_mul]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega

theorem straighten (cross : CrossingRule) (N C A : ℕ) :
    ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))
  filter_upwards [depth_lemma cross N J hJ (Nat.le_succ _) (cap*(2*J)+1)
    C A 1 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h s hs hsN P hP he

end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

theorem clip {I : Type} [Fintype I]
    (x : ℤ) (e : I → ℤ) (f : I → ℝ) {b w : ℕ}
    (hx : |x| ≤ 2^b) (ha : ∀ i, Above (e i) (f i)) (hb : ∀ i, Below (e i+b) (f i))
    (hc : Fintype.card I ≤ 2^w)
    (l h m : ℕ) (hm : b+w+2 ≤ m)
    (approx : Almost (l+h) x (∑ i, f i)) :
    ∃ y z : ℤ, |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x : ℝ) =
        (∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i) +
        ((2:ℝ)^(-(l:ℤ)) * y + (2:ℝ)^(h:ℤ) * z) := by
  let mid := ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i
  let low (i) := if e i < -(l:ℤ) then f i else 0
  let high (i) := if (h:ℤ) < e i then f i else 0
  have sum_eq : ∑ i, f i = mid + (∑ i, low i) + ∑ i, high i := by
    have eq : mid = ∑ i, if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0 :=
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
        (fun i hi => if_neg (fun z => hi ⟨⟨_,z⟩,rfl⟩))
        (fun i => (if_pos i.property).symm)
    rw [eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold low high
    split_ifs <;> first | omega | simp
  have ma : Above (-(l:ℤ)) mid := Above.sum (fun i => (ha i).mono i.property.1)
  have mb : Below ((w:ℤ)+((h:ℤ)+b)) mid :=
    Below.sum (fun (i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}) => (hb i).mono (add_le_add i.property.2 le_rfl))
      ((Fintype.card_subtype_le _).trans hc)
  rw [sum_eq] at approx
  obtain ⟨u,ua,ub⟩ := approx
  let hi := u + ∑ i, high i
  let lo := (x:ℝ) - mid - hi
  have hia : Above (h:ℤ) hi := (ua.mono (by omega)).add (Above.sum (fun i => by
    unfold high
    split
    · exact (ha i).mono (by omega)
    · exact Above.zero _))
  have loa : Above (-(l:ℤ)) lo :=
    (((Above.int x).mono (by omega)).sub ma).sub (hia.mono (by omega))
  have lob : Below ((w:ℤ)+(-(l:ℤ)+b)+1) lo := by
    rw [show lo = ((x:ℝ)-(mid + (∑ i, low i) + ∑ i, high i)-u) + ∑ i, low i
        by unfold lo hi; ring]
    refine Below.add (ub.mono (by omega)) (Below.sum (fun i => ?_) hc)
    unfold low
    split
    · exact (hb i).mono (by omega)
    · exact Below.zero _
  have hib : Below ((w:ℤ)+((h:ℤ)+b)+1+1) hi := by
    rw [show hi = ((x:ℝ)-mid)-lo by unfold lo; ring]
    exact (((Below.int hx).mono (by omega)).sub mb).sub (lob.mono (by omega))
  obtain ⟨y,by',ey⟩ := strip (n := m) loa (lob.mono (by omega))
  obtain ⟨z,bz,ez⟩ := strip (n := m) hia (hib.mono (by omega))
  refine ⟨y,z,by',bz,?_⟩
  change _ = mid + _
  rw [← ey, ← ez]
  unfold lo
  ring

variable {K M L H w s : ℕ}

theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := (thin_wide τ hs).expand e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    have : w*s ≤ 4*(K*w) := calc
      _ ≤ w*(4*K) := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    rw [mul_assoc 2, mul_assoc 1000, add_mul,one_mul]
    omega
  refine ⟨t,fun i => ?_,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := by omega
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have hi : 0 ≤ (H:ℤ)*w := by exact_mod_cast Nat.zero_le _
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, (tw i).mono widen, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, add_mul, neg_mul]
    intro h₁ h₂
    exfalso
    omega

theorem Polygon.Approx.exact_expansion {N : ℕ} {P : Polygon N w s}
    (ha : P.Approx ((L+H)*w) w)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  rw [add_mul] at ha
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i)).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  choose y z hy hz dec using fun x =>
    clip (P.eval x) (fun i => (t i).e) (fun i => (t i).term x) (hx x)
      (fun i => ⟨_,rfl⟩) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm (eq x)
  obtain ⟨a,ba,ey⟩ := edge_expansion (L := L) (H := H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := edge_expansion (L := L) (H := H) hs hsK z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds ..
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, (ht i).mono ?_, fun _ _ => ht i⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H M)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl

section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)

open Classical in
def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }

theorem mask_small (v : V) {d : ℕ} (h : (r v).Small d) :
    (mask w r leg v).Small d := by
  refine ⟨h.card,h.fst,h.snd,fun a => ?_⟩
  dsimp [mask]
  split
  · exact h.wt _
  · simp

theorem mask_id (h : ∀ v, (r v).Small w) :
    mask w r leg = r := by
  have key (v a) : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p, (h v).snd a p⟩
  funext v
  simp [mask,key]

def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)

theorem to_bdy (x : Fin s → ℕ × ℕ) (hx : Legal w x) :
    ∃ y : Bdy w s, x = encode y :=
  ⟨fun i => (⟨_,(hx i).1⟩, ⟨_,(hx i).2⟩), rfl⟩

open Classical in
theorem partition_mask [Finite V] (G : Map V) (x : Fin s → ℕ × ℕ) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  change (∑ᶠ a : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r a)
    then ∏ᶠ v, (mask w r leg v).wt (a v)
    else 0) = _
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  by_cases hx : Legal w x
  · rw [if_pos hx, Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    split
    next ha =>
      refine Finset.prod_congr rfl (fun v _ => if_pos ?_)
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi, ha.leg]
      exact hx i
    next => rfl
  · rw [if_neg hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    apply Finset.sum_eq_zero
    intro a _
    split
    next ha =>
      refine Finset.prod_eq_zero (Finset.mem_univ (leg i).1) (if_neg ?_)
      intro h
      apply hi
      rw [← ha.leg]
      exact h (leg i).2 ⟨i,rfl⟩
    next => rfl

def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }

theorem Piece.Bounds.masked {t : Piece s} (h : t.Bounds K M L H w) :
    (t.masked w).Bounds K M L H w :=
  ⟨h.lower,h.upper,fun v => mask_small _ _ _ _ (h.wide v),
   fun a b v => mask_small _ _ _ _ (h.narrow a b v)⟩

end mask

end Patch

open Patch Filter

theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  let M := 12000*K + 3
  refine ⟨M, by omega, fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (4*K) K (L+H), eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w straighten hw grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := (straighten s hs hsK P hp).exact_expansion hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => (u (σ i)).masked w, hc.trans ?_, fun i => (hu _).masked w, fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [Expands]
    conv => lhs; rw [← mask_id w r leg hr]
    simp only [Piece.masked, Piece.eval, partition_mask]
    by_cases hx : Legal w x
    · simp only [if_pos hx]
      obtain ⟨y,rfl⟩ := to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

section
namespace OAI.NumberTheory.Transcendence.Tensor

structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹

instance {W : Wires Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (d : BlockDiscount W δ p η) : Fintype d.H := d.finH
instance {W : Wires Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (d : BlockDiscount W δ p η) : Nonempty d.H := d.nonemptyH
instance {W : Wires Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (d : BlockDiscount W δ p η) : Fintype d.I := d.finI
instance {W : Wires Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (d : BlockDiscount W δ p η) : Nonempty d.I := d.nonemptyI

class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)

end OAI.NumberTheory.Transcendence.Tensor
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)

def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma sup (h : R x a) (g : R y b) : R (x ⊔ y) (a ⊔ b) :=
  hR.sup_le (hR.trans h (hR.of_le le_sup_left)) (hR.trans g (hR.of_le le_sup_right))

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _

lemma prod {ι : Type*} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, R (f i) (g i)) :
    R (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact hR.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact hR.mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h

lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]

lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]

end IsPrice

lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm

lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv

lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩

lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd

def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩

lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)

lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

section Impose
variable [SupDistrib A]

lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _

lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)

lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))

end Impose

def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q

lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩

lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)

lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)

omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩

namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR

lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩

include hn

lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g

include hu

lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))

lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder

lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩

lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)

theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩

structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h

lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h

lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩

theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _

variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}

theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)

lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig

theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0

instance {S : Type} (r : Raw S) : Finite r.X := r.finite

variable {r s t : Raw S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩

lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)

instance (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩

def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

end Raw

def Obj (S : Type) := Quotient (Raw.isoSetoid S)

def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩

lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o

abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())

abbrev Raw.prod (r s : Raw S) : Raw S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))

instance : One (Obj S) := ⟨(Raw.one S).obj⟩

instance : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)

@[simp] lemma Raw.one_obj : (Raw.one S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw S) : (r.prod s).obj = r.obj * s.obj := rfl

instance : CommMonoid (Obj S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero

lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from Layout.ext fun _ _ _ => by simp)

lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm

lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

def Obj.map (f : S → S') : Obj S →* Obj S' where
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

def B (k : ℕ) : ℝ := 2 ^ k

@[simp] lemma B_zero : B 0 = 1 := pow_zero _
lemma B_pos (k : ℕ) : 0 < B k := pow_pos (by norm_num) _
lemma B_nn (k : ℕ) : 0 ≤ B k := (B_pos k).le
lemma B_mono : Monotone B := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)
lemma B_add (k l : ℕ) : B (k + l) = B k * B l := pow_add ..
lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..
lemma B_inv_mono {k l} (h : k ≤ l) : (B l)⁻¹ ≤ (B k)⁻¹ :=
  inv_anti₀ (B_pos k) (B_mono h)

lemma exists_le_B (x : ℝ) : ∃ k, x ≤ B k :=
  (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp (fun _ => le_of_lt)

lemma exists_forall_le_B {J : Type*} [Finite J] (f : J → ℝ) : ∃ k, ∀ j, f j ≤ B k := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨k, hk⟩ := exists_le_B x
  exact ⟨k, fun j => le_trans (hx (Set.mem_range_self j)) hk⟩

structure Raw.Bounded (r : Raw S) (k : ℕ) : Prop where
  card : Nat.card r.X ≤ 2 ^ k
  norm_le (x) : ‖r.val x‖ ≤ B k
  lower : ∃ x, (B k)⁻¹ ≤ ‖r.val x‖

variable {k l : ℕ}

namespace Raw

lemma Bounded.mono (h : r.Bounded k) (hkl : k ≤ l) : r.Bounded l where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hkl)
  norm_le x := (h.norm_le x).trans (B_mono hkl)
  lower := h.lower.imp fun _ hx => (B_inv_mono hkl).trans hx

lemma Bounded.iso (h : r.Bounded k) (e : r.Iso s) : s.Bounded k := by
  obtain ⟨f, _, hv⟩ := e
  refine ⟨by rw [← Nat.card_congr f]; exact h.card, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hv]
    exact h.norm_le _
  · obtain ⟨x, hx⟩ := h.lower
    exact ⟨f x, by rw [← hv]; exact hx⟩

lemma exists_bounded (r : Raw S) : ∃ k, r.Bounded k := by
  obtain ⟨x, hx⟩ := r.exists_ne
  obtain ⟨m, hm⟩ := exists_le_B ‖r.val x‖⁻¹
  obtain ⟨n, hn⟩ := exists_forall_le_B (fun y => ‖r.val y‖)
  exact ⟨Nat.card r.X + m + n,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun y => (hn y).trans (B_mono (by omega)),
    x, (B_inv_mono (show m ≤ _ by omega)).trans (by
      simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hx)) hm)⟩

lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp⟩

lemma Bounded.prod (h : r.Bounded k) (g : s.Bounded l) :
    (r.prod s).Bounded (k + l) where
  card := by
    change Nat.card (r.X × s.X) ≤ _
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h.card g.card
  norm_le x := by
    change ‖r.val x.1 * s.val x.2‖ ≤ _
    rw [norm_mul, B_add]
    exact mul_le_mul (h.norm_le _) (g.norm_le _) (norm_nonneg _) (B_nn _)
  lower := by
    obtain ⟨x, hx⟩ := h.lower
    obtain ⟨y, hy⟩ := g.lower
    refine ⟨(x, y), ?_⟩
    change _ ≤ ‖r.val x * s.val y‖
    rw [norm_mul, B_add, mul_inv]
    exact mul_le_mul hx hy (inv_nonneg.mpr (B_nn _)) (norm_nonneg _)

lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩

lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))

end Raw

variable {x y : Obj S}

namespace Obj

def Bounded (x : Obj S) (k : ℕ) : Prop :=
  Quotient.lift (fun r : Raw S => r.Bounded k) (fun _ _ e => propext
    ⟨fun h => h.iso e, fun h => h.iso (Raw.Iso.symm e)⟩) x

@[simp] lemma bounded_obj : r.obj.Bounded k ↔ r.Bounded k := Iff.rfl

lemma Bounded.mono (h : x.Bounded k) (hkl : k ≤ l) : x.Bounded l := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).mono hkl

lemma exists_bounded (x : Obj S) : ∃ k, x.Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact r.exists_bounded

lemma bounded_one : (1 : Obj S).Bounded 0 := Raw.bounded_one

lemma Bounded.mul (h : x.Bounded k) (g : y.Bounded l) : (x * y).Bounded (k + l) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact (bounded_obj.mp h).prod (bounded_obj.mp g)

lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : (x ^ n).Bounded (k * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f

end Obj

inductive Mode
  | strict
  | mod

variable {m : Mode}

namespace Obj

def Allowed (x : Obj S) (m : Mode) : Prop :=
  Quotient.lift (fun r : Raw S => m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) (by
    rintro r s ⟨e, _, he⟩
    simp_rw [he]
    exact congrArg (fun P => m = .mod → P)
      (propext (e.surjective.forall (p := fun i => s.val i = 0 ∨ s.val i = 1)).symm)) x

lemma allowed_obj : r.obj.Allowed m ↔ (m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) := Iff.rfl

@[simp] lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simp [allowed_obj]

lemma allowed_one : (1 : Obj S).Allowed m := by
  rw [← Raw.one_obj, allowed_obj]
  exact fun _ _ => .inr rfl

lemma Allowed.mul (h : x.Allowed m) (g : y.Allowed m) : (x * y).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, allowed_obj]
  rintro hm ⟨i, j⟩
  change r.val i * s.val j = _ ∨ r.val i * s.val j = _
  rcases allowed_obj.mp h hm i with h|h <;>
    rcases allowed_obj.mp g hm j with g|g <;> simp [h, g]

lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : (x ^ n).Allowed m := by
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : (∏ i ∈ s, a i).Allowed m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h

end Obj

open Classical

namespace Raw

abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)

variable (a b : S) [Finite X] [Nonempty X]

lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl

lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_equiv [Finite Y] [Nonempty Y] (e : X ≃ Y) :
    (edge a b X).obj = (edge a b Y).obj := by
  refine obj_eq.mpr ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩
  intro p
  change wire X ℂ p = wire Y ℂ (e p.1, e p.2)
  simp [wire]

lemma edge_pow (n : ℕ) :
    (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Fintype S]

abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)

lemma star_obj : (star a X).obj = ∏ b, (edge a b X).obj := pi_obj _

lemma star_allowed : (star a X).obj.Allowed m := by
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)

lemma star_pow (n : ℕ) :
    (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]

end Raw

def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)

lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

namespace Realizes

variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}

lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]

lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h

lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩

lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩

lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩

lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm

lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp

lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)

lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _

lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm

lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _

lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)

lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp)
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [pow_succ])) (by simp [pow_succ])

lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩

lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, eq]

lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp)).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl

end Realizes

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

def Dyadic (k : ℕ) (z : ℂ) : Prop :=
  ∃ a : GaussianInt, 2 ^ k * z = GaussianInt.toComplex a

def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * GaussianInt.toComplex a‖ ≤ (B p)⁻¹

lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)

lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]

lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]

section Close
variable {x y z : ℂ}

lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩

lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)

lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)

lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)

lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))

lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)

lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]

end Close

lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]

lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega

lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := GaussianInt.toComplex a / 2 ^ p
  have e : 2 ^ p * w = GaussianInt.toComplex a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - GaussianInt.toComplex a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)

section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}

def roundCost (S : Type) := 3 + 3 * Nat.card S

lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)

lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩

end Round

def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T

def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩

lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩

namespace Sim

lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs

lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩

lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩

lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩

lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩

lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)

lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩

lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)

lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x

lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))

lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)

def inner (S : Type) := 2 + roundCost S * Nat.card S

lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)

lemma expand (hr : r.Bounded k) (ha : 1 ∈ A) : Sim m A p k k r.lay r.val := by
  classical
  let := Fintype.ofFinite r.X
  let g (i x : r.X) : ℂ := (if x = i then 1 else 0) * r.val i
  refine ⟨r.X, inferInstance, g, hr.card, fun i => ?_, fun x => ?_⟩
  · have hg : r.lay.Pure (g i) :=
      (Layout.pure_eq r.lay.local_id (r.lay.local_const r.lay i)).mul (Layout.pure_const _ _)
    have hb (x) : ‖g i x‖ ≤ B k := by
      dsimp only [g]
      split
      · rw [one_mul]; exact hr.norm_le _
      · rw [zero_mul, norm_zero]; exact B_nn _
    refine ⟨Raw.one S, ha, (Realizes.local_mul
      (r.lay.local_const (Raw.one S).lay ()) hg hb).congr ?_⟩
    exact fun x => one_mul _
  · rw [show ∑ i, g i x = r.val x by simp [g]]
    exact Close.refl _

end Sim

open scoped Pointwise

def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val

namespace Play

lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq

lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)

lemma mono (hs : Play m p h k A D) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Play m q e l A D :=
  fun _ hx => (hs _ hx).mono hp hh hk

lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)

lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)

lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩

lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩

lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩

end Play

open Filter

def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)

def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)

variable {a b c : ℕ → Set (Obj S)}

namespace Run

lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩

lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩

lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))

lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩

lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg

lemma expand (hb : ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (n / d)) :
    Run m p d a (fun _ => 1) := by
  refine ⟨1, ?_⟩
  filter_upwards [hb] with n hn
  rw [one_mul]
  intro r hr
  exact (Sim.expand (hn _ hr) (Set.mem_one.mpr rfl)).mono le_rfl le_rfl (Nat.div_le_self ..)

lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))

end Run

lemma tendsto_divide (hk : 0 < k) : Tendsto (fun n => n / k) atTop atTop :=
  (map_div_atTop_eq_nat k hk).le

lemma Run.sample (hs : Run m (p * (2 * k)) d a b) (hk : 0 < k) :
    Run m p d (fun n => a (n / k)) (fun n => b (n / k)) := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu, eventually_ge_atTop k] with n g hn
  have le := Nat.div_le_self n k
  refine g.mono ?_ (Nat.div_le_div_right le) (Nat.mul_le_mul_left u le)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_right k (Nat.div_pos hn hk)
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  omega

lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))

lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))

lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n * b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)

lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)

lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩

lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩

lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))

lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise
open Filter

structure Traj (S : Type) (m : Mode) where
  atN : ℕ → Set (Obj S)
  nonempty (n) : (atN n).Nonempty
  allowed (n) : ∀ x ∈ atN n, x.Allowed m
  bound : ExpBound atN

variable {S S' S'' : Type} {m : Mode}

namespace Traj

lemma ext {x y : Traj S m} (h : x.atN = y.atN) : x = y := by cases x; cases y; simp only [Traj.mk.injEq]; exact h

@[simp] lemma atN_inj {x y : Traj S m} : x.atN = y.atN ↔ x = y :=
  ⟨Traj.ext, congrArg _⟩

lemma extn {x y : Traj S m} (h : ∀ n, x.atN n = y.atN n) : x = y :=
  Traj.ext (funext h)

instance : PartialOrder (Traj S m) := PartialOrder.lift atN (fun _ _ => Traj.ext)

instance : SemilatticeSup (Traj S m) where
  sup x y := {
    atN n := x.atN n ∪ y.atN n
    nonempty n := (x.nonempty n).mono Set.subset_union_left
    allowed n z hz := hz.elim (x.allowed n z) (y.allowed n z)
    bound := x.bound.union y.bound
  }
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h g n := Set.union_subset (h n) (g n)

def konst (x : Obj S) (hx : x.Allowed m) : Traj S m where
  atN _ := {x}
  nonempty _ := Set.singleton_nonempty _
  allowed := by rintro _ _ rfl; exact hx
  bound := expBound_const _

instance : One (Traj S m) := ⟨konst 1 Obj.allowed_one⟩

instance : Mul (Traj S m) where
  mul x y := {
    atN n := x.atN n * y.atN n
    nonempty n := (x.nonempty n).mul (y.nonempty n)
    allowed n := by
      rintro _ h
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
      exact (x.allowed n a ha).mul (y.allowed n b hb)
    bound := x.bound.mul y.bound
  }

instance : CommMonoid (Traj S m) where
  one_mul x := extn fun n => one_mul (x.atN n)
  mul_one x := extn fun n => mul_one (x.atN n)
  mul_assoc x y z := extn fun n => mul_assoc (x.atN n) (y.atN n) (z.atN n)
  mul_comm x y := extn fun n => mul_comm (x.atN n) (y.atN n)

instance : SupDistrib (Traj S m) where
  sup_mul _ _ _ := extn fun _ => Set.union_mul

def eval (n : ℕ) : Traj S m →* Set (Obj S) where
  toFun x := x.atN n
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp] lemma one_atN (n : ℕ) : (1 : Traj S m).atN n = 1 := rfl

@[simp] lemma mul_atN (x y : Traj S m) (n) :
    (x * y).atN n = x.atN n * y.atN n := rfl

@[simp] lemma pow_atN (x : Traj S m) (k n : ℕ) :
    (x ^ k).atN n = x.atN n ^ k := map_pow (eval n) x k

@[simp] lemma sup_atN (x y : Traj S m) (n) :
    (x ⊔ y).atN n = x.atN n ∪ y.atN n := rfl

lemma le_iff {x y : Traj S m} : x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n := Iff.rfl

def map (f : S → S') : Traj S m →* Traj S' m where
  toFun x := {
    atN n := Obj.map f '' x.atN n
    nonempty n := (x.nonempty n).image _
    allowed := by
      rintro n _ ⟨a, ha, rfl⟩
      exact (x.allowed _ a ha).map _
    bound := x.bound.map _
  }
  map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
  map_mul' _ _ := extn fun _ => Set.image_mul _

@[simp] lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl

lemma map_sup (f : S → S') (x y : Traj S m) : map f (x ⊔ y) = map f x ⊔ map f y :=
  extn fun _ => Set.image_union ..

lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]

@[simp] lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]

def sample {k : ℕ} (hk : 0 < k) : Traj S m →* Traj S m where
  toFun x := {
    atN n := x.atN (n / k)
    nonempty _ := x.nonempty _
    allowed _ := x.allowed _
    bound := x.bound.sample hk
  }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl

def lift : Traj S .mod →* Traj S .strict where
  toFun x := {
    atN := x.atN
    nonempty := x.nonempty
    allowed := fun _ _ _ => Obj.allowed_strict _
    bound := x.bound
  }
  map_one' := rfl
  map_mul' _ _ := rfl

end Traj

def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN

variable {x y z : Traj S m}

lemma Tx.of_le (h : x ≤ y) : Tx x y := fun _ _ _ => Run.of_subset h

lemma Tx.of_dvd (h : ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  fun _ _ _ => Run.of_dvd x.bound y.bound h

lemma Tx.refl (x : Traj S m) : Tx x x := .of_le le_rfl

lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)

lemma tx_compatible [Fintype S] [Nonempty S] : Compatible (Tx (S := S) (m := m)) where
  of_le := Tx.of_le
  trans := Tx.trans
  mul_right z h p d hd := (h p d hd).mul _ z.allowed
  sup_le h g p d hd := (h p d hd).union (g p d hd)
  one_le x := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨b, hb⟩ := x.nonempty n
    exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩

lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩

lemma Tx.sample (h : Tx x y) {k : ℕ} (hk : 0 < k) :
    Tx (Traj.sample hk x) (Traj.sample hk y) :=
  fun _ d hd => (h _ d hd).sample hk

lemma Tx.konst (a : Obj S) (ha : a.Allowed m) : Tx (Traj.konst a ha) 1 := by
  intro p d hd
  obtain ⟨k, hk⟩ := a.exists_bounded
  exact Run.expand ((tendsto_divide hd).eventually (eventually_ge_atTop k) |>.mono (by
    intro n hn b hb
    rw [show b = a from hb]
    exact hk.mono hn))

lemma Tx.drop [Fintype S] [Nonempty S]
    (h : ∀ d : ℕ, 0 < d → ∃ z : Traj S m, Tx x (y * z) ∧
      ∀ᶠ n in atTop, ∀ a ∈ z.atN n, a.Bounded (n / d)) : Tx x y := by
  intro p d hd
  have hd' : 0 < d * 2 := by omega
  obtain ⟨z, htx, hb⟩ := h _ hd'
  rw [mul_comm] at htx
  refine (htx (p + 1) _ hd').compose (z * y).bound (fun q => ?_)
  simpa only [one_mul] using! (Run.expand (p := q) hb).mul _ y.allowed

open Classical in

def ray (m : Mode) (a : Obj S) : Traj S m :=
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1

variable {a b : Obj S}

lemma ray_atN (ha : a.Allowed m) (n) : (ray m a).atN n = {a ^ n} := by
  rw [ray, dif_pos ha]

lemma ray_one : ray m (1 : Obj S) = 1 :=
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl

lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    ray m (a * b) = ray m a * ray m b :=
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]

lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    ray m (a ^ k) = ray m a ^ k :=
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]

lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]

lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]

lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm

lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h

lemma star_unit [Fintype S] (s : S) :
    IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d

section Finite
variable [Fintype S] [Nonempty S]

structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : Tx (Traj.sample hk (x ^ k)) x

theorem Stable.compare (hx : Stable x) (hy : Stable y)
    (hv : ∀ v, IsPrice Tx v → v x ≤ v y) : Tx x y := by
  let s := Classical.arbitrary S
  let a := (Raw.star s (Fin 2)).obj
  have ha : a.Allowed m := Raw.star_allowed _
  obtain ⟨k, hk⟩ := a.exists_bounded
  refine Tx.drop (fun d hd => ?_)
  let M := k * d + 1
  obtain ⟨j, hj, hr⟩ := tx_compatible.iterates (star_unit s) hv M
  have hpos : 0 < M * j := Nat.mul_pos (Nat.succ_pos _) hj
  have hs := hr.sample hpos
  rw [map_mul] at hs
  refine ⟨Traj.sample hpos (ray m a ^ j),
    (hx.entry hpos).trans (hs.trans (tx_compatible.mul_right _ (hy.exit hpos))),
    Eventually.of_forall (fun n => ?_)⟩
  rw [← ray_pow ha, Traj.sample_atN, ray_atN (ha.pow j)]
  intro b hb
  rw [Set.mem_singleton_iff.mp hb]
  refine ((hk.pow j).pow _).mono ((Nat.le_div_iff_mul_le hd).mpr ?_)
  rw [mul_right_comm, mul_right_comm k j d]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
    (Nat.mul_div_le n (M * j))

lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : IsPrice Tx v) :
    ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s

end Finite

def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n

variable {f : S → S'} {u w : Traj S' m}

lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩

lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : Moves f (u ⊔ w) (x ⊔ y) := by
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩

lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩

lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩

lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : IsPrice Tx v) (f : S → S') :
    IsPrice Tx (fun x => v (Traj.map f x)) where
  mono h := hv.mono (h.map f)
  mul x y := by rw [map_mul, hv.mul]
  sup x y := by rw [Traj.map_sup, hv.sup]

structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i

namespace Basket

variable {I : Type} [Fintype I] (b : Basket S m I)

def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i

def pack (p : I → ℕ) : Obj S := ∏ i, b.letter i ^ p i

lemma pack_zero : b.pack 0 = 1 := by simp [pack]
lemma cost_zero : b.cost 0 = 0 := by simp [cost]

lemma pack_add (p q) : b.pack (p + q) = b.pack p * b.pack q := by
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma pack_scale (p : I → ℕ) (k : ℕ) :
    b.pack (fun i => p i * k) = b.pack p ^ k := by
  simp only [pack, pow_mul, Finset.prod_pow]

lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma pack_allowed (p) : (b.pack p).Allowed m :=
  Obj.allowed_prod _ fun i => (b.allowed i).pow _

lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le

lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)

lemma pack_dvd {p q} (h : p ≤ q) : b.pack p ∣ b.pack q :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}

lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    b.letter i ^ k ∈ b.menu c := by
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]

lemma one_mem {c : ℝ} (hc : 0 ≤ c) : 1 ∈ b.menu c :=
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩

lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩

lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    x * y ∈ b.menu (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩

lemma menu_pow (c : ℝ) (k : ℕ) : b.menu c ^ k ⊆ b.menu (k * c) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy

lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)

lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp

lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))

def traj : Traj S m where
  atN n := b.menu n
  nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
  allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
  bound := by
    obtain ⟨C, hC⟩ := b.counts_bounded
    choose k hk using fun i => (b.letter i).exists_bounded
    refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
    rintro n _ ⟨p, hp, rfl⟩
    rw [Finset.sum_mul]
    exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hC n p hp i))

lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl

def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos

lemma traj_asStrict (b : Basket S .mod I) : b.asStrict.traj = Traj.lift b.traj := rfl

lemma split_budget (k : ℕ) (hk : 0 < k) (r : ℝ) :
    ∃ z : Obj S, z.Allowed m ∧ ∀ c : ℝ, 0 ≤ c →
      ∀ x ∈ b.menu (k * c + r), ∃ y ∈ b.menu c ^ k, x ∣ y * z := by
  choose C hC using fun i => exists_nat_gt (r / b.weight i)
  let D i := C i + k
  refine ⟨_, b.pack_allowed D, ?_⟩
  rintro c hc x ⟨p, hp, rfl⟩
  let u i := p i - C i
  have hu : b.cost u ≤ k * c := by
    by_cases h : ∀ i, p i ≤ C i
    · rw [show u = 0 from funext (fun i => Nat.sub_eq_zero_of_le (h i)), b.cost_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hc
    obtain ⟨i, hi⟩ := not_forall.mp h
    let w j := p j - u j
    have hw : r ≤ b.cost w := by
      refine le_trans ?_ (b.le_cost w i)
      rw [show w i = C i by dsimp [w, u]; omega]
      exact ((div_lt_iff₀ (b.pos i)).mp (hC i)).le
    apply le_of_add_le_add_right (a := r)
    have eq : u + w=p := by
      funext j
      exact Nat.add_sub_of_le (Nat.sub_le _ _)
    refine (add_le_add_right hw _).trans ?_
    rwa [← b.cost_add, eq]
  let q i := u i / k
  have hq : b.cost q ≤ c := by
    rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hk)]
    refine le_trans ?_ hu
    rw [mul_comm, ← b.cost_scale]
    exact b.cost_mono (fun i => Nat.div_mul_le_self _ _)
  have hmem : b.pack q ∈ b.menu c := ⟨q, hq, rfl⟩
  refine ⟨_, Set.pow_mem_pow hmem, ?_⟩
  rw [← b.pack_scale, ← b.pack_add]
  refine b.pack_dvd (fun i => ?_)
  change p i ≤ u i / k * k + (C i + k)
  have := Nat.div_add_mod (u i) k
  have := Nat.mod_lt (u i) hk
  have he : u i = p i - C i := rfl
  rw [mul_comm]
  omega

variable [Fintype S] [Nonempty S]

lemma tx_split (x y : Traj S m) (k : ℕ) (hk : 0 < k) (r : ℝ)
    (h : ∀ n, ∃ c : ℝ, 0 ≤ c ∧ x.atN n ⊆ b.menu (k * c + r) ∧ b.menu c ^ k ⊆ y.atN n) :
    Tx x y := by
  obtain ⟨z, hz, hs⟩ := b.split_budget k hk r
  have g : Tx x (y * Traj.konst z hz) := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨c, hc, hx, hy⟩ := h n
    obtain ⟨w, hw, d⟩ := hs c hc a (hx ha)
    exact ⟨w * z, Set.mul_mem_mul (hy hw) (Set.mem_singleton _), d⟩
  simpa using g.trans (tx_compatible.mul_left y (Tx.konst z hz))

theorem stable : Stable b.traj where
  entry {k} hk := by
    refine b.tx_split _ _ k hk k (fun n => ?_)
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine ⟨_, Nat.cast_nonneg (n / k), b.menu_mono ?_, Set.Subset.rfl⟩
    norm_cast
    have := Nat.div_add_mod n k
    have := Nat.mod_lt n hk
    omega
  exit {k} hk := by
    refine Tx.of_le (Traj.le_iff.mpr (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine (b.menu_pow _ k).trans (b.menu_mono ?_)
    exact_mod_cast Nat.mul_div_le n k

variable {v : Traj S m → ℝ}

lemma price_letter_le (hv : IsPrice Tx v) (i) :
    v (ray m (b.letter i)) ≤ b.weight i * v b.traj := by
  refine le_of_amortized (v b.traj) (fun l hl => ?_)
  let k := ⌈l * b.weight i⌉₊
  have hpos : 0 < l * b.weight i := mul_pos (Nat.cast_pos.mpr hl) (b.pos i)
  have hk : 0 < k := Nat.ceil_pos.mpr hpos
  have g : Tx (ray m (b.letter i) ^ l) (b.traj ^ k) := by
    refine b.tx_split _ _ k hk 0 (fun n => ?_)
    rw [Traj.pow_atN b.traj, traj_atN]
    refine ⟨n, Nat.cast_nonneg _, ?_, Set.Subset.rfl⟩
    rw [add_zero, ← ray_pow (b.allowed i), ray_atN ((b.allowed i).pow l),
      ← pow_mul, Set.singleton_subset_iff]
    refine b.pow_mem i _ ?_
    rw [Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  rw [← hv.pow]
  refine (hv.mono g).trans ?_
  rw [hv.pow]
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le
    (hv.nonneg tx_compatible _)).trans ?_
  rw [add_mul, mul_assoc, one_mul]

omit [Fintype S] [Nonempty S] in
lemma price_pack_le (hv : IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

omit [Fintype S] [Nonempty S] in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le

omit [Fintype S] [Nonempty S] in

lemma price_le (hv : IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)

end Basket

theorem stable_ray [Fintype S] [Nonempty S] (ha : a.Allowed m) : Stable (ray m a) where
  entry {k} hk := by
    let z := Traj.konst (a ^ k) (ha.pow k)
    let y := Traj.sample hk (ray m a ^ k)
    have g : Tx (ray m a) (y * z) := by
      refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
      rw [ray_atN ha]
      rintro _ rfl
      change ∃ _ ∈ (ray m a ^ k).atN (n / k) * ({a ^ k} : Set (Obj S)), _
      rw [Traj.pow_atN, ray_atN ha, Set.singleton_pow, Set.singleton_mul_singleton,
        ← pow_mul, ← pow_add]
      exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.lt_div_mul_add hk).le⟩
    have h : Tx z 1 := Tx.konst _ _
    exact g.trans (by simpa only [mul_one] using tx_compatible.mul_left y h)
  exit {k} hk := by
    refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, ray_atN ha, ray_atN ha, Set.singleton_pow, ← pow_mul]
    rintro _ rfl
    exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.div_mul_le_self ..)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)

variable {v : Traj S m → ℝ}

lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf

lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))

variable [Fintype S] [Nonempty S]

lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)

lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]

lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega

omit [Nonempty S] in

lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply if_neg
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]

def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos

omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩

  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _

def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b

lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)

section Strict

variable {w : Traj S .strict → ℝ}

open Classical in
def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0

omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dif_pos h

omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero

lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]

  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i

lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])

def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _

end Strict

lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)

lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩

section Geometry
variable [PriceGeometry]

lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]

def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws

def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩

variable [MetricResults]

lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩

end Geometry

abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)

lemma Raw.wires_allowed (W : Wires S') : (Raw.wires W).obj.Allowed m := by
  rw [Raw.wires, Raw.pi_obj]
  exact Obj.allowed_prod _ (fun _ => Raw.edge_allowed _ _)

lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]

def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}

lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]

theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp; ring)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter
variable {S : Type}

def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP

open Classical

section Budget

variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]

lemma budget_price {v} (hv : IsPrice Tx v)
    (hd : ∀ a b, distOf v a b = dist (p a) (p b)) :
    v (budget hp hP).traj ≤ P := by
  refine (budget hp hP).price_le hv hP.le ?_
  rintro ⟨⟨a, b⟩, _⟩
  change distOf v a b ≤ dist (p a) (p b) / P * P
  rw [div_mul_cancel₀ _ hP.ne', hd]

variable [Nonempty S] [PriceGeometry]

lemma dist_le_budget {w : Traj S .strict → ℝ} (hw : IsPrice Tx w) (a b : S) :
    distOf w a b ≤
      w (budget hp hP).asStrict.traj / P * dist (p a) (p b) := by
  by_cases e : a = b
  · subst b
    rw [hw.wireLaws.self, dist_self, mul_zero]
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact (budget hp hP).asStrict.price_letter_le hw ⟨⟨a, b⟩, e⟩

variable [MetricResults]

lemma budget_tx {I : Type} [Fintype I] (b : Basket S .strict I)
    (h : ∀ i, ∃ (r : Raw S) (c : ℝ), r.obj = b.letter i ∧
      TP (r.lay.map p) r.val c ∧ c / P ≤ b.weight i) :
    Tx b.traj (budget hp hP).asStrict.traj := by
  apply b.stable.compare (Basket.stable _)
  intro w hw
  refine b.price_le hw (hw.nonneg tx_compatible _) (fun i => ?_)
  obtain ⟨r, c, he, ht, hc⟩ := h i
  rw [← he, ← valOf_raw (w := w)]
  refine (hw.val_tp hp (div_nonneg (hw.nonneg tx_compatible _) hP.le)
    (dist_le_budget hp hP hw) r.ne_zero ht).trans ?_
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hc (hw.nonneg tx_compatible _)

include hp in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g

end Budget

lemma Avail.zero {X : Type} {L : Layout S X} {A : Set (Obj S)} {k : ℕ}
    (h : A.Nonempty) : Avail A L k 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r, hx, _, Layout.pure_const _ 0, fun _ => by rw [norm_zero]; exact B_nn _, by simp⟩

lemma Raw.exists_one {r : Raw S} (h : r.obj.Allowed .mod) : ∃ x, r.val x = 1 :=
  let ⟨x, hx⟩ := r.exists_ne
  ⟨x, (Obj.allowed_obj.mp h rfl x).resolve_left hx⟩

lemma Sim.trim_powers {A : Set (Obj S)} {p h k n N : ℕ} {r t : Raw S}
    (hs : Sim .mod A p h k t.lay t.val)
    (hr : r.obj.Allowed .mod) (he : t.obj = r.obj ^ N) (hle : n ≤ N) :
    Sim .mod A p h k (r.power n).lay (r.power n).val := by
  let u := r.power (N-n)
  let s := r.power n
  obtain ⟨x, hx⟩ := Raw.exists_one (r := u)
    (by rw [Raw.power_obj]; exact hr.pow _)
  have he' : t.obj = (s.prod u).obj := by
    unfold s u
    rw [he, Raw.prod_obj, Raw.power_obj, Raw.power_obj, ← pow_add, Nat.add_sub_of_le hle]
  have hf : s.lay.Local (s.prod u).lay (fun y => (y, x)) :=
    s.lay.local_id.prod (s.lay.local_const u.lay x)
  exact ((hs.iso he').pull hf).congr (fun y => show s.val y * u.val x = _ by rw [hx, mul_one])

namespace Discount

structure Model (S : Type) (W : Wires Plane) where
  p : S → Plane
  inj : Function.Injective p
  f : Plane → S
  eq : ∀ x ∈ endpoints W, p (f x) = x

variable {W : Wires Plane} (M : Model S W)

abbrev target := (Raw.wires W).map M.f

lemma allowed : (target M).obj.Allowed .mod :=
  (Raw.wires_allowed W).map _

lemma layout_target : (target M).lay.map M.p = W.layout := by
  change ((W.layout).map M.f).map M.p = _
  rw [← Layout.map_comp]
  simp [Wires.layout, Layout.wire, M.eq _ (src_mem W _), M.eq _ (dst_mem W _)]

variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)

abbrev block := Raw.pi (fun _ : D.H => target M)

abbrev letter (i : {i // D.z i ≠ 0}) :=
  Raw.of (block M D).lay (D.z i) i.property

lemma letter_tp (i) :
    TP ((letter M D i).lay.map M.p) (letter M D i).val (D.price i) := by
  change TP ((Layout.pi fun _ => (target M).lay).map M.p) (D.z i) _
  rw [Layout.map_pi, layout_target]
  exact D.tp i

variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]

include M in
lemma price_nonneg (i : D.I) (hi : D.z i ≠ 0) : 0 ≤ D.price i :=
  nonneg_of_tp M.inj (letter_tp M D ⟨i, hi⟩)

omit [PriceGeometry] [MetricResults] in
lemma norm_one_sub (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ((2:ℝ) ^ n)⁻¹ < ‖1 - (2:ℂ) ^ n * d‖ := by
  have h : 2 ≤ (2:ℝ) ^ n := le_self_pow₀ (by norm_num) (by omega)
  refine (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h)).trans_le ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt d 0 with hd | hd
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_comm, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Int.cast_nonpos.mpr hd)
  · refine le_trans ?_ (neg_le_abs _)
    have := h.trans (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)))
    linarith only [this]

include M D in
lemma delta_le (hq : 0 < q) : δ ≤ W.cost := by
  obtain ⟨J, hJ, h⟩ := D.expansion 1
  obtain ⟨x, hx⟩ := Raw.exists_one (Raw.wires_allowed W)
  obtain ⟨d, hd⟩ := h (fun _ _ => x)
  change W.tensor ℂ x = 1 at hx
  simp only [hx, Finset.prod_const_one, Fintype.prod_unique, mul_one] at hd
  have hne : ∑ f ∈ J, D.z (f default) (fun _ => x) ≠ 0 := by
    intro he
    rw [he, sub_zero] at hd
    exact (norm_one_sub _ (Nat.mul_pos hq Fintype.card_pos) d).not_ge hd

  obtain ⟨f, hf, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have g := hJ f hf
  rw [Fintype.sum_unique, Nat.cast_one, mul_one] at g
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((price_nonneg M D _ (fun he => hz (congrFun he _))).trans g)
    (Nat.cast_pos.mpr Fintype.card_pos))

variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)

def alphabet : Basket S .strict {i // D.z i ≠ 0} where
  letter i := (letter M D i).obj
  allowed _ := Obj.allowed_strict _
  weight i := (D.price i + (Fintype.card D.H)* (δ/4)) / (W.cost-δ/2)
  pos i := div_pos (add_pos_of_nonneg_of_pos (price_nonneg M D i i.property)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity))) hP

lemma alphabet_tx :
    Tx (alphabet M D hδ hP).traj (budget M.inj hP).asStrict.traj := by
  apply budget_tx
  intro i
  exact ⟨_, _, rfl, letter_tp M D i,
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP.le⟩

lemma word_avail (n k : ℕ)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (f : Fin k → D.I)
    (hf : ∑ i, D.price (f i) ≤ (W.cost-δ) * k * Fintype.card D.H) :
    Avail ((alphabet M D hδ hP).traj.atN n) ((block M D).lay.pow k) 0
      (tpi fun i => D.z (f i)) := by
  by_cases hz : ∀ i, D.z (f i) ≠ 0
  swap
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have e : (tpi fun i => D.z (f i)) = 0 :=
      funext fun _ => Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi _)
    rw [e]
    exact .zero (Traj.nonempty _ _)

  let g (i) : {j // D.z j ≠ 0} := ⟨f i, hz i⟩
  refine ⟨Raw.pi (fun i => letter M D (g i)), ?_, Realizes.refl _ _⟩
  rw [Raw.pi_obj]
  refine (alphabet M D hδ hP).menu_mono ?_
    ((alphabet M D hδ hP).word_mem Finset.univ g)
  simp only [alphabet, g, ← Finset.sum_div, div_le_iff₀ hP, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hf, hsize]

lemma play (n k e : ℕ) (hn : n ≤ k * Fintype.card D.H)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (hc : Nat.card (Fin k → D.I) ≤ 2 ^ e) :
    Play .mod (q * n) e 0 ((ray .mod (target M).obj).atN n)
      ((alphabet M D hδ hP).traj.atN n) := by
  have he : ((block M D).power k).obj = (target M).obj ^ (k * Fintype.card D.H) := by
    rw [Raw.power_obj, block, Raw.pi_obj, Finset.prod_const, Finset.card_univ, ← pow_mul,
      mul_comm]
  rw [ray_atN (allowed M), ← Raw.power_obj]
  refine Play.singleton (Sim.trim_powers ?_ (allowed M) he hn)
  obtain ⟨J, hJ, h⟩ := D.expansion k
  refine ⟨J, inferInstance, (fun f => tpi fun i => D.z (f.val i)),
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc,
    (fun f => word_avail M D hδ hP n k hsize f (hJ f f.property)), ?_⟩

  intro x
  obtain ⟨z, hz⟩ := h x
  rw [J.sum_subtype (p := (· ∈ J)) (fun _ => Iff.rfl), mul_assoc] at hz
  exact Close.mono ⟨(z:GaussianInt), by rw [map_intCast]; exact hz⟩
    (Nat.mul_le_mul_left q hn)

lemma run (d : ℕ) (hd : 0 < d) (he : η = (4 * d : ℝ)⁻¹) :
    Run .mod q d (ray .mod (target M).obj).atN (alphabet M D hδ hP).traj.atN := by
  let N := Fintype.card D.H
  have hN : 0 < N := Fintype.card_pos
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 * d),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((N * (W.cost-δ/2)) / (δ/4)))] with n hn hnd hndelta
  let k := n / N + 1
  have hle : n ≤ k * N := by
    rw [show k * N=n / N * N + N by dsimp [k]; rw [add_mul, one_mul]]
    exact (Nat.lt_div_mul_add hN).le
  have hge : k * N ≤ n + N := by
    dsimp [k]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  rw [zero_mul]
  apply play M D hδ hP n k _ hle

  · have l : (n : ℝ) ≤ (k:ℝ) * N := by exact_mod_cast hle
    have g : (k:ℝ) * N ≤ n + (N:ℝ) := by exact_mod_cast hge
    rw [div_le_iff₀ (by positivity)] at hndelta
    linarith only [hndelta, mul_le_mul_of_nonneg_right l hδ.le,
      mul_le_mul_of_nonneg_right g hP.le]
  · subst η
    apply card_small_of_rate d n hd hnd
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) D.card_le _).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc
      _ = (4 * (d:ℝ))⁻¹ * (k * N) := by rw [mul_assoc, mul_comm (k:ℝ)]
      _ ≤ (4 * (d:ℝ))⁻¹ * (2 * (n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast show k * N ≤ 2 * n by omega
      _ = _ := by field_simp; ring

include hδ in
lemma tx (h : ∀ q η, 0 < η → Nonempty (BlockDiscount W δ q η)) :
    Tx (ray .mod (target M).obj) (budget M.inj hP).traj := by
  intro q d hd
  have hpos : 0 < d * 2 := by omega
  obtain ⟨E⟩ := h (q + 1) _ (by positivity : 0 < (4 * ((d * 2 : ℕ):ℝ))⁻¹)
  exact (run M E hδ hP _ hpos rfl).compose (alphabet M E hδ hP).traj.bound
    (fun q => (alphabet_tx M E hδ hP q _ hpos).of_strict)

end Discount

open Discount

theorem obstruction [PriceGeometry] [MetricResults]
    (plane : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → Plane),
      (wireFamily .mod).good (fun a b => dist (p a) (p b))) : BlockObstruction where
  forbid W δ hδ h := by
    obtain ⟨S, _, _, p, f, hp, hr⟩ := finite_sites _ (endpoints_finite W)
    let M : Model S W := ⟨p, hp, f, hr⟩
    obtain ⟨D⟩ := h 1 1 one_pos
    have hP : 0 < W.cost-δ/2 := by linarith only [delta_le M D Nat.one_pos, hδ]
    obtain ⟨v, hv, he⟩ := plane S M.p
    have hd a b : distOf v a b = dist (M.p a) (M.p b) := congrFun (congrFun he a) b
    have eq : v (ray .mod (target M).obj) = W.cost := by
      rw [target, hv.wires_map, Wires.cost]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [hd, M.eq _ (src_mem W i), M.eq _ (dst_mem W i)])

    have g := (hv.mono (tx M hδ hP h)).trans (budget_price M.inj hP hv hd)
    rw [eq] at g
    linarith only [g, hδ]

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open WireGeometry Diagonal Crossing Filter

abbrev S := Fin 4

abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))

abbrev cross := pair 0 2 1 3
abbrev horiz := pair 0 1 2 3
abbrev vert := pair 1 2 0 3

lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)

lemma pair_pow {a b c d w} : (pair a b c d 1).obj ^ w = (pair a b c d w).obj := by
  have e : (Fin w → Label 1) ≃ Label w :=
    Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv _ _ e]

lemma pair_price {v} (hv : IsPrice Tx v) (a b c d : S) :
    v (ray .mod (pair a b c d 1).obj) = distOf v a b + distOf v c d := by
  rw [pair, Raw.prod_obj, ray_mul (Raw.edge_allowed _ _) (Raw.edge_allowed _ _), hv.mul]
  rfl

def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos

abbrev boundary (u v) := (horiz u).prod (vert v)

lemma boundary_of_mem {w x} (h : x ∈ sides.traj.atN w) :
    ∃ u v, u + v ≤ w ∧ x = (boundary u v).obj := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p false, p true, ?_, ?_⟩
  · simp [Basket.cost, sides] at hp
    rw [add_comm]
    exact_mod_cast hp
  · rw [Basket.pack, Fintype.prod_bool, mul_comm]
    exact congrArg₂ (· * ·) pair_pow pair_pow

lemma tx [PriceGeometry]
    (h : ∀ v : Traj S .mod → ℝ, IsPrice Tx v → ¬ NonTree (distOf v)) :
    Tx (ray .mod (cross 1).obj) sides.traj := by
  refine (stable_ray pair_allowed).compare sides.stable (fun v hv => ?_)
  have hx : distOf v 0 2 + distOf v 1 3 ≤
      max (distOf v 0 1 + distOf v 2 3) (distOf v 0 3 + distOf v 2 1) :=
    le_of_not_gt fun g => h v hv ⟨_, _, _, _, g⟩
  rw [pair_price hv]
  rw [hv.wireLaws.comm 2 1, add_comm (distOf v 0 3),
    ← pair_price hv 0 1, ← pair_price hv 1 2] at hx
  have g (i) := sides.price_letter_le hv i
  have he (i) : sides.weight i = 1 := rfl
  simp only [he, one_mul] at g
  exact hx.trans (max_le (g false) (g true))

def entry (z : GaussianInt) : Bool → Bool → ℤ
  | false, false => z.re
  | false, true => -z.im
  | true, false => z.im
  | true, true => z.re

lemma entry_mul (z w : GaussianInt) (i j : Bool) :
    entry (z * w) i j = ∑ b, entry z i b * entry w b j := by
  rw [Fintype.sum_bool]
  cases i <;> cases j <;> simp only [entry, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

abbrev Path := Bool × Bool × Bool

def entryProd (a b c d : GaussianInt) (p : Path) : ℤ :=
  entry a false p.1 * entry b p.1 p.2.1 * entry c p.2.1 p.2.2 * entry d p.2.2 false

lemma re_prod (a b c d : GaussianInt) :
    (a * b * c * d).re = ∑ p, entryProd a b c d p := by
  change entry (a * b * c * d) false false = _
  simp only [mul_assoc, entry_mul, Fintype.sum_prod_type, Finset.mul_sum, entryProd]

lemma entry_le {z : GaussianInt} {k : ℕ} (h : ‖GaussianInt.toComplex z‖ ≤ B k) (i j : Bool) :
    |entry z i j| ≤ 2 ^ k := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [GaussianInt.re_toComplex, B] at hr
  rw [GaussianInt.im_toComplex, B] at hi
  cases i <;> cases j <;> simp only [entry, abs_neg] <;>
    [exact_mod_cast hr; exact_mod_cast hi; exact_mod_cast hi; exact_mod_cast hr]

lemma scaled_re {a b c d : GaussianInt} {a' b' c' d' : ℂ} {k : ℕ}
    (ha : 2 ^ k * a' = GaussianInt.toComplex a) (hb : 2 ^ k * b' = GaussianInt.toComplex b)
    (hc : 2 ^ k * c' = GaussianInt.toComplex c) (hd : 2 ^ k * d' = GaussianInt.toComplex d) :
    (a'*b'*c'*d').re = ∑ p, (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * (entryProd a b c d p : ℝ) := by
  have eq : ((2 ^ (k * 4):ℝ):ℂ) * (a'*b'*c'*d') = GaussianInt.toComplex (a * b * c * d) := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_ofNat,
      map_mul, map_mul, map_mul, ← ha, ← hb, ← hc, ← hd]
    ring
  have h := congrArg Complex.re eq
  rw [Complex.re_ofReal_mul, GaussianInt.re_toComplex, re_prod, Int.cast_sum] at h
  rw [← Finset.mul_sum, ← h, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)]

variable {u v w : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))

abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))

lemma diag_sum (g : (boundary u v).X → ℂ) :
    ∑ y, (boundary u v).val y * g y =
      ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ ℂ y.1.1 * wire _ ℂ y.1.2 *
    (wire _ ℂ y.2.1 * wire _ ℂ y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]

def amount (t : Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)

lemma real_tables (g : S → ((boundary u v).X × (cross w).X) → ℂ)
    (hg : ∀ s, ((boundary u v).lay.prod (cross w).lay).At s (g s))
    (hwidth : u + v ≤ w) {k C : ℕ} (hk : k * 4 ≤ C * w)
    (hd : ∀ s x, Dyadic k (g s x)) (hb : ∀ s x, ‖g s x‖ ≤ B k) :
    ∃ t : Path → Term w, (∀ p, (t p).Small C) ∧
      ∀ x, (∑ y, (boundary u v).val y * ∏ s, g s (y, x)).re = ∑ p, amount (t p) x := by
  choose z hz using hd
  let T (s : S) (r r' : Bool) : Table w u v := fun x i a =>
    entry (z s (diag i i a a, same x)) r r'
  have ht s r r' x i a : |T s r r' x i a| ≤ 2 ^ (C * w) := by
    refine entry_le ?_ _ _
    rw [← hz, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (hb _ _) (B_nn k)).trans ?_
    exact le_trans (B_add k k).symm.le (B_mono (by omega))
  refine ⟨(fun p => ⟨u, v, hwidth, T 0 false p.1, T 1 p.1 p.2.1, T 2 p.2.1 p.2.2,
    T 3 p.2.2 false, -((k * 4 : ℕ):ℤ)⟩), fun p => ⟨?_, ht _ _ _, ht _ _ _, ht _ _ _, ht _ _ _⟩, ?_⟩
  · change |-((k * 4 : ℕ):ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast hk
  intro x
  rw [diag_sum]
  simp only [Complex.re_sum, Fin.prod_univ_four, amount, Term.contract,
    Int.cast_sum, Finset.mul_sum]
  symm
  change ∑ p : Path, ∑ i, ∑ j, ∑ a, ∑ b,
    (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * ((entryProd (z 0 (diag i i b b, same x.1.1))
      (z 1 (diag i i a a, same x.2.1)) (z 2 (diag j j a a, same x.1.2))
      (z 3 (diag j j b b, same x.2.2)) p : ℤ):ℝ) = _
  iterate 4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
  refine (scaled_re ?_ ?_ ?_ ?_).symm
  all_goals
    rw [← hz]
    refine congrArg _ (hg _ _ _ ?_)
    simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge, Raw.prod, Raw.of,
      Layout.wire]

lemma tables_of_piece {k C : ℕ} {G : (cross w).X → ℂ}
    (hk : 1 ≤ k) (hc : (roundCost S * k) * 4 ≤ C * w)
    (hb : ∀ x ∈ sides.traj.atN w, x.Bounded k)
    (hg : Avail (sides.traj.atN w) (cross w).lay k G) :
    ∃ (F : (cross w).X → ℂ) (t : Path → Term w), (∀ p, (t p).Small C) ∧
      (∀ x, Close .mod k (G x) (F x)) ∧
      (∀ x, (F x).re = ∑ p, amount (t p) x) := by
  obtain ⟨r, hr, hg⟩ := hg
  obtain ⟨u, v, hwidth, eq⟩ := boundary_of_mem hr
  have hbk : (boundary u v).Bounded k :=
    Obj.bounded_obj.mp (hb _ (eq ▸ hr))
  obtain ⟨g, ha, hd, hb', he⟩ := (hg.source eq).round_factors hk hbk
  obtain ⟨t, ht, ht'⟩ := real_tables g ha hwidth hc hd hb'
  exact ⟨_, t, ht, he, ht'⟩

lemma close_real {x y : ℂ} {p : ℕ} (h : Close .mod p x y) :
    ∃ z : ℤ, |x.re-y.re - 2 ^ p * z| ≤ (B p)⁻¹ := by
  obtain ⟨a, ha⟩ := h
  have g := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, GaussianInt.re_toComplex] at g
  exact ⟨_, g⟩

lemma crossingRule (htx : Tx (ray .mod (cross 1).obj) sides.traj) : CrossingRule := by
  intro A D hD
  obtain ⟨L, hL⟩ := htx (A + 1) (D * 2) (by omega)
  obtain ⟨M, hM⟩ := sides.traj.bound
  let K := L + M + (A + 2)
  let C := 4 * (roundCost S * K)
  refine ⟨C, ?_⟩
  filter_upwards [hL, hM, eventually_ge_atTop (6 * D)] with w hL hM hw
  have hk : A * w + 1 + w / (D * 2) ≤ K * w := by
    unfold K
    rw [add_mul, add_mul A]
    have := Nat.div_le_self w (D * 2)
    omega
  have hc : (roundCost S * (K * w)) * 4 ≤ C * w := by
    unfold C
    rw [mul_comm, mul_assoc, mul_assoc]
  have hb : ∀ x ∈ sides.traj.atN w, x.Bounded (K * w) := fun x hx =>
    (hM x hx).mono (Nat.mul_le_mul_right _ (by unfold K; omega))
  have g := hL (cross w) (by unfold cross; rw [ray_atN pair_allowed, pair_pow]; exact Set.mem_singleton _)
  obtain ⟨I, _, G, hI, hG, he⟩ := g.mono (q := A * w + 1) (by rw [add_mul]; omega)
    le_rfl (Nat.mul_le_mul_right w (show L ≤ K by unfold K; omega))
  have hk1 : 1 ≤ K * w := Nat.mul_pos (by unfold K; omega) (by omega)
  choose F t hs hGF hF using fun i => tables_of_piece hk1 hc hb (hG i)
  let e := (Fintype.equivFin (I × Path)).symm
  refine ⟨_, (fun j => t (e j).1 (e j).2), ?_, (fun _ => hs _ _), ?_⟩
  · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, show Fintype.card Path = 2 ^ 3 by simp [Path]]
    refine (Nat.mul_le_mul_right _ hI).trans ?_
    rw [← pow_add, ← Nat.div_div_eq_div_mul]
    have := (Nat.le_div_iff_mul_le hD).mpr hw
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro x₁ x₂ x₃ x₄
    let x : (cross w).X := ((x₁, x₃), (x₂, x₄))
    have heq : ((cross w).val x).re = if x₁=x₃ ∧ x₂=x₄ then 1 else 0 := by
      change (wire _ ℂ x.1 * wire _ ℂ x.2).re = _
      by_cases h₁ : x₁=x₃ <;> by_cases h₂ : x₂=x₄ <;> simp [wire, x, h₁, h₂]
    have h := close_real ((he x).trans (.sum hI (fun i => (hGF i x).mono hk)))
    have he' : ∑ j, amount (t (e j).1 (e j).2) x = (∑ i, F i x).re := by
      rw [e.sum_comp (fun y => amount (t y.1 y.2) x), Fintype.sum_prod_type,
        Complex.re_sum]
      simp_rw [hF]
    rw [heq, ← he'] at h
    exact h

lemma nonTree [PriceGeometry] [NoCrossing] :
    ∃ d : Distance S, (wireFamily .mod).good d ∧ NonTree d := by
  by_contra! h
  exact NoCrossing.impossible (crossingRule (tx (fun v hv => h _ ⟨v, hv, rfl⟩)))

end Square

open WireGeometry Diagonal

theorem assemblyStepBlock [PriceGeometry] [MetricResults] [NoCrossing] :
    BlockObstruction := by
  obtain ⟨d, hd, hnt⟩ := Square.nonTree
  exact obstruction fun _ _ _ p => MetricResults.plane _ hd hnt p

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

def ind (P : Prop) : ℂ := if P then 1 else 0

@[simp] theorem ind_true : ind True = 1 := by simp [ind]

@[simp] theorem ind_false : ind False = 0 := by simp [ind]

theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]

theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]

theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm

theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm

def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')

structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'

def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok

structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)

instance {X : Type} {L : Layout Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : Wires Plane} {ε : ℝ} {R : ℕ} (a : Amplifier L Y r w W ε R) : Fintype a.U := a.finU
instance {X : Type} {L : Layout Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : Wires Plane} {ε : ℝ} {R : ℕ} (a : Amplifier L Y r w W ε R) : Fintype a.H := a.finH
instance {X : Type} {L : Layout Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : Wires Plane} {ε : ℝ} {R : ℕ} (a : Amplifier L Y r w W ε R) : Nonempty a.H := a.nonemptyH

def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)

def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w

end OAI.NumberTheory.Transcendence.Tensor.Robust
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c

namespace Pays

theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h

theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc

theorem congr {Q : X → Prop} (h : Pays L P c) (hQ : ∀ x, P x ↔ Q x) :
    Pays L Q c := by
  simpa only [show P = Q from funext fun x => propext (hQ x)] using h

variable [Finite X]

theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm

theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm

theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k

theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h

theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf

theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp

omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)

theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm

end Pays

namespace CanRoute

theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩

theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)

theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))

theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ

variable {A : Type} {N : Layout Plane A}

theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1

end CanRoute

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

namespace Amplifier

variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}

theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]

end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f

def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩

def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩

structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

instance (t : Label) : Fintype t.A := t.fin
instance (t : Label) : AddCommGroup t.A := t.add

namespace Label
variable (t : Label)

abbrev Index := t.A × t.A × t.A

def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A

def tensor : t.Index → ℂ := triple t.A ℂ

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

instance (b : Book) : Fintype b.I := b.fin

namespace Book
variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

def cost : ℝ := ∑ i, (b.lab i).cost

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)

namespace Representable

theorem pull {w : ℝ} (h : Representable M U w) (e : Embedding L T M U) :
    Representable L T w := by
  obtain ⟨b, rfl, ⟨d⟩⟩ := h
  exact ⟨b, rfl, ⟨e.trans d⟩⟩

theorem single (t : Label) : Representable t.layout t.tensor t.cost := by
  let a : Book := { I := Unit, lab := fun _ => t }
  refine ⟨a, by simp [cost, a], ⟨?_⟩⟩
  exact
    { f := fun x _ => x
      inj := fun _ _ h => congrFun h ()
      loc := fun _ _ _ h _ => h
      good := by simp [tensor_ne_zero, a]
      covers := fun y _ => ⟨y (), rfl⟩ }

theorem of_triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A) := by
  let := Fintype.ofFinite A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin A).addCommGroup
  exact single { A := A, x := a, y := b, z := c }

theorem of_wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  have e : dist a b = perim3 a b b := by
    rw [perim3, dist_self, dist_comm b a]
    ring
  rw [e]
  apply (of_triple a b b A).pull
  refine
    { f := fun p => (p.1, p.2, p.2)
      inj := ?_
      loc := fun _ _ _ h => ⟨h.1, h.2, h.2⟩
      good := by simp [wire, triple]
      covers := ?_ }
  · simp [Function.Injective]
  · rintro ⟨x, y, z⟩ h
    simp [triple] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(_, _), rfl⟩

theorem pi {K : Type} [Fintype K] {X : K → Type}
    {L : ∀ k, Layout Plane (X k)} {T : ∀ k, X k → ℂ} {w : K → ℝ}
    (h : ∀ k, Representable (L k) (T k) (w k)) :
    Representable (Layout.pi L) (tpi T) (∑ k, w k) := by
  choose b hw he using h
  let e := fun k => (he k).some
  let a : Book := { I := Σ k, (b k).I, lab := fun i => (b i.1).lab i.2 }
  refine ⟨a, by simp [cost, a, hw, Fintype.sum_sigma], ⟨?_⟩⟩
  refine
    { f := fun x i => (e i.1).f (x i.1) i.2
      inj := ?_
      loc := fun s _ _ hx i => (e i.1).loc s (hx i.1) i.2
      good := ?_
      covers := ?_ }
  · intro x x' hh
    exact funext fun k => (e k).inj (funext fun j => congrFun hh ⟨k, j⟩)
  · intro x
    rw [tpi_ne_zero, tensor_ne_zero]
    constructor
    · intro hx i
      have hg := ((e i.1).good _).mp (hx i.1)
      exact ((b i.1).tensor_ne_zero _).mp hg i.2
    · intro hx k
      rw [(e k).good, tensor_ne_zero]
      exact fun j => hx ⟨k, j⟩
  · intro y hy
    rw [tensor_ne_zero] at hy
    choose x hx using fun k => (e k).covers (fun j => y ⟨k, j⟩)
      (((b k).tensor_ne_zero _).mpr fun j => hy ⟨k, j⟩)
    exact ⟨x, funext fun i => congrFun (hx i.1) i.2⟩

theorem prod {p q : ℝ} (hx : Representable L T p) (hy : Representable M U q) :
    Representable (L.prod M) (tmul T U) (p + q) := by
  let A : Bool → Type := Bool.rec X Y
  let B : ∀ i, Layout Plane (A i) := Bool.rec L M
  let S : ∀ i, A i → ℂ := Bool.rec T U
  let w : Bool → ℝ := Bool.rec p q
  have h : ∀ i, Representable (B i) (S i) (w i) := Bool.rec hx hy
  have e : p + q = ∑ i, w i := by simpa [w] using add_comm p q
  rw [e]
  apply (pi h).pull
  refine
    { f := fun x => Bool.rec x.1 x.2
      inj := fun _ _ he => Prod.ext (congrFun he false) (congrFun he true)
      loc := fun _ _ _ hh => Bool.rec hh.1 hh.2
      good := ?_
      covers := fun y _ => ⟨(y false, y true), by funext i; cases i <;> rfl⟩ }
  intro x
  rw [tmul_apply, mul_ne_zero_iff, tpi_ne_zero, Bool.forall_bool]

theorem of_target {w : ℝ} (h : IsTarget L T w) : Representable L T w := by
  induction h with
  | wire => exact of_wire ..
  | triple => exact of_triple ..
  | prod _ _ ix iy => exact ix.prod iy
  | pi _ ih => exact pi ih
  | reindex _ e he hT ih =>
    exact ih.pull
      { f := e
        inj := e.injective
        loc := fun s x y => (he s x y).mp
        good := fun _ => by rw [hT]
        covers := fun y _ => e.surjective y }

end Representable

def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl

def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

theorem similar_of_confusable (x y : b.Index)
    (h : Confusable (fun z => b.tensor z ≠ 0) x y) : b.Similar x y := by
  rcases h with rfl | ⟨hx, hy⟩
  · simp [Similar]
  · exact b.diag.sub_mem hx hy

theorem sufficient
    (h : ∀ b : Book, Amplifies b.layout b.tensor b.Similar b.cost) :
    HasAmplifiers := by
  intro X L T w hY ε hε
  obtain ⟨b, rfl, ⟨e⟩⟩ := Representable.of_target hY
  obtain ⟨W, hW⟩ := h b hε
  refine ⟨W, ?_⟩
  filter_upwards [hW] with R ha
  exact ⟨ha.some.pull e b.similar_of_confusable⟩

end Book

abbrev Cell (R : ℕ) := Fin R × Fin R

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x
def v : Plane := t.z - t.y

def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr

def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)

theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]

def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]

open Filter

theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)

def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))

theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e

theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm

theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

variable {R : ℕ}

inductive Leg
  | a | b | c

inductive Side
  | h | v | d

inductive Tag
  | h | v | upper | lower
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide

abbrev Point := ℕ × ℕ

def shift (p : Point) : Point := (p.1, p.2 + 1)

def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)

def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)

abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }

def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩

def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)

def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a

def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a

theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl

def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d

abbrev Line (R : ℕ) := Fin R × Tag

namespace Line

def side (p : Line R) := p.2.side

def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val

def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)

theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega

def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)

def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ

theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl

theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega

def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val

theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega

end Line

def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val

theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega

variable {A : Type}

def origin [NeZero R] : Cell R := (0, 0)

theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..

theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl

abbrev Tri (A : Type) := A × A × A

def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2

def diag (x : A) : Tri A := (x, x, x)

theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl

theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl

def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2

theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)

theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)

theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩

abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A

abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A

abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)

def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)

def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2

variable [AddCommGroup A] [NeZero R]

def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))

def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  (∀ d, Diagonal (a.1 d)) ∧
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)

namespace Valid

variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}

theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel

theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m

theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j

theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm

theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl

theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]

end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

def DivBy (z : ℂ) (d : ℤ) : Prop :=
  ∃ c : ℤ, z = (2 : ℂ) ^ d * c

namespace DivBy

variable {z w : ℂ} {d e : ℤ}

theorem zero (d : ℤ) : DivBy 0 d :=
  ⟨0, by simp⟩

theorem one : DivBy 1 0 :=
  ⟨1, by simp⟩

theorem neg (hz : DivBy z d) : DivBy (-z) d := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨-c, by rw [Int.cast_neg, mul_neg]⟩

theorem add (hz : DivBy z d) (hw : DivBy w d) : DivBy (z + w) d := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b + c, by rw [Int.cast_add, mul_add]⟩

theorem mul (hz : DivBy z d) (hw : DivBy w e) : DivBy (z * w) (d + e) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b * c, by rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), Int.cast_mul]; ring⟩

theorem mono (hz : DivBy z d) (he : e ≤ d) : DivBy z e := by
  let n := (d - e).toNat
  have ed : d = e + n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr he), add_sub_cancel]
  obtain ⟨c, rfl⟩ := hz
  refine ⟨2 ^ n * c, ?_⟩
  rw [ed, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
  simp

theorem sum {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, DivBy (f i) d) :
    DivBy (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {f : ι → ℂ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, DivBy (f i) (g i)) :
    DivBy (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

end DivBy

structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ

namespace Table

variable {I J X K : Type}

def row (T : Table I J X) [Fintype J] (i : I) (x : X) : ℂ :=
  ∑ j, T.z i j x

def total (T : Table I J X) [Fintype I] [Fintype J] (x : X) : ℂ :=
  ∑ i, T.row i x

def Arch (T : Table I J X) [Fintype J] : Prop :=
  ∀ i x, ‖T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i)

def Divisible (T : Table I J X) : Prop :=
  ∀ i j x, DivBy (T.z i j x) (T.d j)

def power (T : Table I J X) (K : Type) [Fintype K] :
    Table (K → I) (K → J) (K → X) where
  z i j x := ∏ k, T.z (i k) (j k) (x k)
  a i := ∑ k, T.a (i k)
  d j := ∑ k, T.d (j k)

theorem Divisible.power {T : Table I J X} (h : T.Divisible)
    (K : Type) [Fintype K] : (T.power K).Divisible :=
  fun _ _ _ => DivBy.prod fun _ _ => h _ _ _

section
variable [Fintype K] [DecidableEq K] [Fintype J]

theorem power_row (T : Table I J X) (i : K → I) (x : K → X) :
    (T.power K).row i x = ∏ k, T.row (i k) (x k) :=
  (Fintype.prod_sum fun k j => T.z (i k) j (x k)).symm

theorem power_total [Fintype I] (T : Table I J X) (x : K → X) :
    (T.power K).total x = ∏ k, T.total (x k) := by
  simp_rw [total, power_row]
  exact (Fintype.prod_sum fun k i => T.row i (x k)).symm

theorem Arch.power {T : Table I J X} (h : T.Arch) :
    (T.power K).Arch := by
  intro i x
  rw [power_row, norm_prod]
  simp only [Table.power, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => h _ _

end

variable [Fintype I] [Fintype J]

theorem trim (T : Table I J X) (hA : T.Arch) (hD : T.Divisible)
    (p : ℕ) (b : ℝ) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, T.a t.1 ≤ (p : ℝ) + b ∧ T.d t.2 ≤ p) ∧
      ∀ x, ∃ c : ℤ,
        ‖T.total x - (∑ t ∈ s, T.z t.1 t.2 x) - (2 : ℂ) ^ p * c‖ ≤
          ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let R := Finset.univ.filter fun i => T.a i ≤ (p : ℝ) + b
  let C := Finset.univ.filter fun j => T.d j ≤ p
  refine ⟨R ×ˢ C, ?_, ?_⟩
  · simp [R, C]
  intro x
  have hdiv : DivBy (∑ i ∈ R, ∑ j ∈ Cᶜ, T.z i j x) p := by
    apply DivBy.sum
    intro i _
    apply DivBy.sum
    intro j hj
    exact (hD i j x).mono (le_of_lt (by simpa [C] using hj))
  obtain ⟨c, hc⟩ := hdiv
  rw [zpow_natCast] at hc
  refine ⟨c, ?_⟩
  rw [← hc, Finset.sum_product, sub_sub, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_sum_compl]
  change ‖(∑ i, T.row i x) - ∑ i ∈ R, T.row i x‖ ≤ _
  rw [← Finset.sum_compl_add_sum R, add_sub_cancel_right]
  let r := (2 : ℝ) ^ (-((p : ℝ) + b))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ i ∈ Rᶜ, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ Rᶜ.card • r := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply (hA i x).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [R] using hi))
    _ ≤ (2 : ℝ) ^ b * r := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hr
      exact_mod_cast Finset.card_le_univ _
    _ = _ := by
      dsimp [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b + (-((p : ℝ) + b)) = -(p : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]

end Table

namespace Table

variable {I J X : Type}

def price (T : Table I J X) (c α β : ℝ) (i : I) (j : J) : ℝ :=
  c + α * T.a i + β * T.d j

theorem price_sum {K : Type} [Fintype K] (T : Table I J X)
    (c α β : ℝ) (i : K → I) (j : K → J) :
    ∑ k, T.price c α β (i k) (j k) =
      (T.power K).price (Fintype.card K * c) α β i j := by
  simp [price, Finset.sum_add_distrib, ← Finset.mul_sum, power]

def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)

variable [Fintype I] [Fintype J]

private theorem card_rows_power [Nonempty J] (r : ℝ)
    (hc : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ r) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  have hI : Fintype.card I ≤ Fintype.card (I × J) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact Fintype.card_le_of_injective (fun i => (i, j)) (fun _ _ => congrArg Prod.fst)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hI).trans hc) n

variable {H : Type} [Fintype H] [Nonempty H]
variable [Nonempty I] [Nonempty J]

theorem discount {W : Wires Plane} {δ η c α β : ℝ} {p : ℕ}
    (T : Table I J (H → W.Index))
    (htotal : ∀ x, T.total x = ∏ h, W.tensor ℂ (x h))
    (hA : T.Arch) (hD : T.Divisible)
    (hprice : T.Priced (Layout.pi fun _ => W.layout) c α β)
    (hcard : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbudget : c + (α * (p + η) + β * p) * Fintype.card H ≤
      (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I × J
    card_le := hcard
    z := fun t => T.z t.1 t.2
    price := fun t => T.price c α β t.1 t.2
    tp := fun t => hprice t.1 t.2
    expansion := ?_
  }⟩
  intro k
  let N := Fintype.card H
  let P := T.power (Fin k)
  obtain ⟨s, hs, hx⟩ := P.trim hA.power (hD.power _)
    (p * k * N) (η * N * k) (card_rows_power _ hcard k)
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.map e.toEmbedding, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hf
    change ∑ l, T.price c α β (t.1 l) (t.2 l) ≤ (W.cost - δ) * k * N
    rw [price_sum, Fintype.card_fin]
    obtain ⟨ha, hd⟩ := hs t ht
    have hd' : (P.d t.2 : ℝ) ≤ (p : ℝ) * k * N := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul] at ha
    calc
      _ ≤ (k : ℝ) * c + α * ((p : ℝ) * k * N + η * N * k) + β * ((p : ℝ) * k * N) :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hα))
          (mul_le_mul_of_nonneg_left hd' hβ)
      _ = (k : ℝ) * (c + (α * (p + η) + β * p) * N) := by ring
      _ ≤ (k : ℝ) * ((W.cost - δ) * N) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  · intro x
    have ex : P.total x = ∏ i, ∏ h, W.tensor ℂ (x i h) := by
      rw [power_total]
      simp_rw [htotal]
    obtain ⟨d, hd⟩ := hx x
    refine ⟨d, ?_⟩
    rw [← ex, Finset.sum_map]
    exact hd

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table

variable {I J X Z : Type}

def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)

section

variable [Fintype J] {T : Table I J X} {r : X → X → Prop}

theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _

theorem Controlled.norm_sum_le (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i

end

section

variable [Fintype X]

def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d

variable {T : Table I J X}

theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _

variable [Fintype J]

theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]

variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}

theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_le
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2

theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)

end

def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d

section

variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)

theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring

theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring

theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring

theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg

theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]

end

end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}

namespace Table

theorem Priced.map_power [Finite X] {T : Table I J X}
    (h : T.Priced L c α β)
    {U : Type} [Fintype U] (f : U → Plane → Plane) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ u x y, dist (f u x) (f u y) = r * dist x y) :
    (T.power U).Priced (Layout.pi fun u => L.map (f u))
      (r * (Fintype.card U * c)) (r * α) (r * β) := by
  intro i j
  refine (TP.tpi (fun u =>
    (h (i u) (j u)).map (f u) hr (fun x y => (hf u x y).le))).mono ?_
  rw [← Finset.mul_sum, price_sum]
  unfold price
  exact le_of_eq (by ring)

theorem Priced.push [Fintype X] [Finite Z] {T : Table I J X}
    (h : T.Priced L c α β)
    {ok : X × Z → Prop} {d : ℝ} (hk : Pays (L.prod M) ok d) :
    (T.push ok).Priced M (c + d) α β := by
  intro i j
  have hs : (M.prod L).Local (L.prod M) Prod.swap :=
    fun _ _ _ he => ⟨he.2, he.1⟩
  refine (((h i j).pull (M.local_snd L)).mul (hk.pull hs).tp).contract.mono ?_
  change T.price c α β i j + d ≤ T.price (c + d) α β i j
  unfold price
  exact le_of_eq (by ring)

theorem splitTable_priced [Finite X] {Y Z D : X → ℂ}
    {w g h : ℝ} {n u v : ℕ}
    (hY : TP L Y (w * n)) (hZ : TP L Z ((w - g) * n))
    (hD : TP L D ((w + h) * n))
    (hα : 0 ≤ α) (hg : g = α + β * u) (hh : h = β * v - α) :
    (splitTable Y Z D n (-↑(u * n)) (v * n)).Priced L
      ((w - α) * n + 2 * α) α β := by
  have neg {T : X → ℂ} {p : ℝ} (hT : TP L T p) : TP L (-T) p := by
    simpa using hT.smul (-1)
  have := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n)
  subst g
  subst h
  rintro (_|_) (_|(_|_)) <;>
    simp only [price, splitTable] <;> push_cast
  · exact TP.zero L _
  · exact hZ.mono (le_of_eq (by ring))
  · exact hD.mono (le_of_eq (by ring))
  · exact hY.mono (le_of_eq (by ring))
  · exact (neg hZ).mono (by linarith only [this])
  · exact (neg hD).mono (by linarith only [this])

theorem Priced.mono {T : Table I J X} (h : T.Priced L c α β)
    {c' : ℝ} (hc : c ≤ c') : T.Priced L c' α β :=
  fun i j => (h i j).mono <| by unfold price; gcongr

variable [Fintype I] [Fintype J]

structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β

def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))

def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))

variable [Fintype X] {T : Table I J X} {r : X → X → Prop} {P : X → Prop}

theorem Plan.power (h : T.Plan L P c α β)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    (T.power U).Plan (Layout.pi fun u => L.map (f u)) (fun x => ∀ u, P (x u))
      (s * (Fintype.card U * c)) (s * α) (s * β) where
  total x := by simp_rw [power_total, h.total, ind_forall]
  divisible := h.divisible.power _
  priced := h.priced.map_power f hs hf

theorem Plan.push (h : T.Plan L P c α β) (hs : T.Survives L P r)
    [Fintype Z] [Nonempty Z] {Q d} (hk : CanRoute L P r M Q d)
    (hr : ∀ x y, P x → P y → r x y) :
    ∃ A : Table I J Z, A.Arch ∧ A.Plan M Q (c + d + α * (bits I + bits Z)) α β := by
  obtain ⟨ok, hok⟩ := hk
  obtain ⟨S, hp, hrow⟩ := hs hok h
  let A := { S.push ok with a := fun i => S.a i - (bits I + bits Z) }
  refine ⟨A, ?_, push_total_route hp.total hok hr, hp.divisible.push _, ?_⟩
  · intro i z
    simpa only [row, A, sub_eq_add_neg, neg_add, neg_neg] using hrow i z
  · intro i j
    refine ((hp.priced.push hok.tp) i j).mono ?_
    simp only [price, A, Table.push]
    exact le_of_eq (by ring)

theorem Controlled.ready (h : T.Controlled r) : T.Ready L P r := by
  intro U _ _ _ Z _ _ _ _ _ _ hk _ _ _ hp
  exact ⟨_, hp, fun i z =>
    ((h.power U).push_arch hk i z).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (add_nonneg (bits_nonneg _) (bits_nonneg _)))⟩

end Table

open Filter

private theorem target_ind {Y : X → ℂ} {w : ℝ}
    (hY : IsTarget L Y w) (x : X) :
    ind (Y x ≠ 0) = Y x := by
  rcases hY.zero_or_one x with e|e <;> simp [e]

variable [BlockObstruction]

theorem forbid_tile_table (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    {Y : X → ℂ} {w : ℝ} [Fintype X] {r : X → X → Prop}
    (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Table I J (Fin n → X),
      T.Ready (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) →
      ¬ T.Plan (L.pow n) (fun x => tpow Y n x ≠ 0) ((w - 3 * δ) * n) α β := by
  classical
  obtain ⟨W, hW⟩ := h hδ
  obtain ⟨p, η, hη, hno⟩ : ∃ p η, 0 < η ∧ ¬ Nonempty (BlockDiscount W δ p η) := by
    by_contra! h
    apply BlockObstruction.forbid W δ hδ
    exact h
  have large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))
  obtain ⟨R, ⟨a⟩, hR, hb⟩ := (hW.and ((eventually_gt_atTop 0).and
    (large (α * (p + 2 * η + bits W.Index) + β * p) δ hδ))).exists
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcopies : 0 < Fintype.card a.H := Fintype.card_pos
  filter_upwards [eventually_gt_atTop 0, large
      (bits ((a.U → I) × (a.U → J))) (η * Fintype.card a.H) (by positivity)]
    with n hn hsize
  intro T hready hplan
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  have hp := hplan.power a.place (by positivity) a.scale
  obtain ⟨A, ha, ht⟩ := hp.push (hready _ _) (a.pow_route n)
    (fun _ _ hx hy u i => hr _ _ (tpi_ne_zero.mp (hx u) i) (tpi_ne_zero.mp (hy u) i))
  apply hno
  refine A.discount ?_ ha ht.divisible ht.priced ?_ (by positivity) (by positivity) ?_
  · intro z
    rw [ht.total, ind_forall]
    exact Finset.prod_congr rfl fun _ _ => target_ind W.isTarget _
  · rw [← bits_le_iff, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hsize.trans (le_of_eq (by ring))
  · -- Saving survives. Log of row count bounded by log of table size.
    rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.cast_mul]
    rw [mul_assoc (R : ℝ), inv_mul_cancel_left₀ hR'.ne']
    rw [bits_prod] at hsize
    have he := (inv_mul_le_iff₀ hR').mpr hb
    have hi := (le_add_of_nonneg_right (bits_nonneg (a.U → J))).trans hsize
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n : ℝ) * (Fintype.card a.H : ℝ)) * he

omit [BlockObstruction] in
private theorem slope {g h u v : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hu : 0 ≤ u) (hgap : u * h < v * g) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ g = α + β * u ∧ h = β * v - α := by
  have hv : 0 < v := pos_of_mul_pos_left
    ((mul_nonneg hu hh).trans_lt hgap) hg.le
  refine ⟨(v * g - u * h) / (u + v), (g + h) / (u + v),
    div_pos (sub_pos.mpr hgap) (by positivity), by positivity, ?_, ?_⟩ <;>
    field_simp <;> ring

theorem not_ready_of_discount [Fintype X]
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    {r : X → X → Prop} (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    {u v : ℕ} {g h' : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h') (hgap : u * h' < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h') * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ (Table.splitTable (tpow Y n) Z D n (-↑(u * n)) (v * n)).Ready
        (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) := by
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ := slope hg hh (by positivity) hgap
  filter_upwards [eventually_ge_atTop 8,
    forbid_tile_table Bool (Option Bool) h hr ha.le hb
      (show 0 < a / 4 by positivity)] with n hn hno
  intro Z D hZ hD hdZ hdD hready
  apply hno _ hready
  refine ⟨fun x => ?_, Table.splitTable_divisible _ _ _ _ _ _
    (hY.pow n).zero_or_one hdZ hdD, ?_⟩
  · rw [Table.splitTable_total, target_ind (hY.pow n)]
  · have hy := htp.tpow n
    rw [mul_comm] at hy
    apply (Table.splitTable_priced hy hZ hD ha.le hlow hhigh).mono
    have h8 : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h8 ha.le]

theorem robustPrice (ha : HasAmplifiers)
    (tp : ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w},
      IsTarget L Y w → TP L Y w) :
    RobustPrice := by
  constructor
  intro X _ L Y w hY u v g h hg hh hgap
  filter_upwards [not_ready_of_discount hY (tp hY) (ha hY)
    (fun _ _ hx hy => .inr ⟨hx, hy⟩) hg hh hgap] with n hno
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, herr⟩
  refine hno Z D hZ hD ?_ ?_ (Table.Controlled.ready ?_)
  · intro x
    obtain ⟨c, hc⟩ := hdZ x
    exact ⟨c, by rw [hc, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x
  · obtain ⟨C, fin, code, m, hc, hm⟩ := Table.splitTable_controlled _ _ _ _
      (-↑(u * n)) (v * n) (hY.pow n).zero_or_one herr
    refine ⟨C, fin, code, m, ?_, hm⟩
    intro x y he i
    rcases hc x y he with rfl | ⟨hx, hy⟩
    · exact .inl rfl
    · exact .inr ⟨tpi_ne_zero.mp hx i, tpi_ne_zero.mp hy i⟩

end OAI.NumberTheory.Transcendence.Tensor.Robust
end

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open Grid

variable (t : Label) {R : ℕ}

theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]

theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity

def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v

def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z

def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)

variable (o : Plane)

theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module

def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)

theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring

def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))

theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module

theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module

def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖

theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))

def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)

def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout

def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A

def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)

def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)

theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]

theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _

variable (f : Side → Plane)

theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i

theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl

theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]

theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (if_neg hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d

def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)

theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))

def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd

def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A

theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))

theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)

theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]

private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]

def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖

theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring

def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)

theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)

open Filter

theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]

theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

end Robust.Label

open Robust

theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid

theorem hasAmplifiers : HasAmplifiers :=
  Book.sufficient Book.amplifies

theorem RobustPrice.assemblyStep [BlockObstruction] : RobustPrice := by
  exact Robust.robustPrice hasAmplifiers IsTarget.tp

end OAI.NumberTheory.Transcendence.Tensor
end


theorem OMA.solution : OMA.R_mo_83435_R3_H2_R1.H4 := by
  intro hw hm hp ha hb
  have : OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry := hw
  have : OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults := hm
  have : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.stepFlavor
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep
      hp ha hb
  have : OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
    OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
  exact OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
