import OMAReductions.R_oeis_a266191_R1_H1_R1
import Mathlib

/-!
# A266191. Small consecutive products from two actual-odd-value tail bounds

Liuning Peng (@Magicalliuning), with Antigravity (building on the backward
tracing modules Trace/Occupancy/OddSupply/Lengths developed with OpenAI Codex).
Source: https://oeis.org/A266191 . Target: @MonMothma1ABY's R1.H1.R1.H1 (#392646).

This is an independent sibling of R1.H1.R1.H1.R1 (#400372) that eliminates
the separate two-adic valuation tail hypothesis completely and works purely
with distinct actual odd values in `terms (11^d)`.

- `H1` bounds the count of distinct odd values in the moderate tail
  `[16^d, 256^(d+2))` by `11^d / (5760000 * (d+2)^3)` on arbitrarily large
  scales `d`, relaxing the `5^d` cap of #400372 exponentially.
- `H2` bounds the total binary length of distinct odd values in the extreme
  tail `[256^(d+2), ∞)` by `11^d / (720000 * (d+2)^2)` for all sufficiently
  large `d`.

The base-four subset-sum upper bound (`step_upper_of_subset_sum`) is adapted
from our merged R2 reduction (#344571, Apache 2.0), which credits @JensFred
(#138224) and @AtTheGallows (#240814). All PR numbers refer to
lefttosolve2/open-math-agents.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R2

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open Classical

/-- Moderate tail: on arbitrarily large scales `d`, the distinct actual odd
values in `terms (11^d)` lying in `[16^d, 256^(d+2))` number at most
`11^d / (5760000 * (d+2)^3)`. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    5760000 * (d + 2) ^ 3 *
      ((terms (11 ^ d)).toFinset.filter (fun u => Odd u ∧ 16 ^ d ≤ u ∧ u < 256 ^ (d + 2))).card ≤
    11 ^ d

/-- Extreme tail: for all sufficiently large `d`, the total binary length
`∑ (Nat.log 2 u + 1)` of distinct actual odd values in `terms (11^d)` with
`256^(d+2) ≤ u` is at most `11^d / (720000 * (d+2)^2)`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    720000 * (d + 2) ^ 2 *
      (∑ u ∈ (terms (11 ^ d)).toFinset.filter (fun u => Odd u ∧ 256 ^ (d + 2) ≤ u),
        (Nat.log 2 u + 1)) ≤
    11 ^ d

section Helpers

-- Thin aliases matching R2 helper names on top of R1.H1.R1.
private lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide +kernel)
private lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide +kernel)



/-- At the first step use 6 as a witness. Thereafter shift the
departing term until it exceeds the sum of the entire list. -/
private lemma choice_spec (i : ℕ) : 0 < a (i+4) ∧ a (i+4) ∉ terms i ∧
    IsFibbinary (a (i+4) * a (i+3) * a (i+2)) := by
  have exists_base : ∃ b : ℕ, 0 < b ∧ IsFibbinary (b * a (i+3) * a (i+2)) := by
    cases i with
    | zero =>
      rw [two,three]
      exact ⟨6,by decide,by unfold IsFibbinary; decide⟩
    | succ j =>
      exact ⟨a (j+2),by
        cases j with
        | zero => rw [two]; decide
        | succ j =>
          cases j with
          | zero => rw [three]; decide
          | succ j => exact (choice_spec j).1,
        by
          have h := (choice_spec j).2.2
          rwa [show a (j+2) * a (j+1+3) * a (j+1+2) =
            a (j+4) * a (j+3) * a (j+2) by ring]⟩
  obtain ⟨b,hb,hf⟩ := exists_base
  let e := (terms i).sum+1
  have hbig : (terms i).sum < b*2^e := by
    have hp : e < 2^e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans hp) (Nat.le_mul_of_pos_left (2^e) hb)
  have le_sum (l : List ℕ) (m : ℕ) (h : m ∈ l) : m ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with he | hm
      · omega
      · exact (ih hm).trans (Nat.le_add_left _ _)
  have hfree : b*2^e ∉ terms i := fun hm => hbig.not_ge (le_sum _ _ hm)
  rw [a_next,← (tail_values i).1,← (tail_values i).2]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧
    IsFibbinary (m * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}) ?_
  refine ⟨b*2^e,by positivity,hfree,?_⟩
  rw [(tail_values i).1,(tail_values i).2,
    show b*2^e*a (i+3)*a (i+2) = b*a (i+3)*a (i+2)*2^e by ring,fib_scale]
  exact hf
termination_by i
decreasing_by all_goals omega

private lemma positive (i : ℕ) : 0 < a (i+2) := by
  match i with
  | 0 => rw [two]; decide
  | 1 => rw [three]; decide
  | i+2 => exact (choice_spec i).1

private lemma ordered {i j : ℕ} (h : i < j) : a (i+2) ≠ a (j+2) := by
  match j with
  | 0 => omega
  | 1 =>
    have : i = 0 := by omega
    rw [this,two,three]
    decide
  | j+2 =>
    intro he
    exact (choice_spec j).2.1 (he ▸ mem_index (i := i+1) (by omega))

private lemma injective_shift : Function.Injective (fun i => a (i+2)) := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (ordered h he).elim
  · exact h
  · exact (ordered h he.symm).elim

private lemma down (n x : ℕ) (hx : 0 < x) (h : 2*x ∈ terms n) : x ∈ terms n := by
  induction n with
  | zero => simp [terms] at h ⊢; omega
  | succ n ih =>
    rw [terms,List.mem_append,List.mem_singleton,← a_next] at h ⊢
    rcases h with hm | he
    · exact Or.inl (ih hm)
    left
    by_contra hm
    have hf := (choice_spec n).2.2
    rw [← he,mul_comm (2:ℕ) x,show x*2*a (n+3)*a (n+2) =
      x*(a (n+2)*a (n+3))*2^1 by ring,fib_scale] at hf
    have := (winner hx hm hf).2
    omega

private lemma core_mem (n x e : ℕ) (hx : 0 < x) (h : 2^e*x ∈ terms n) : x ∈ terms n := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (down n _ (by positivity) h)

private lemma core_odd {x : ℕ} (h : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) h.ne'; omega)

private lemma core_unique {x u e : ℕ} (h : x = 2^e * u) (ho : Odd u) : x.divMaxPow 2 = u := by
  have hp : 0 < x := by rw [h]; have := ho.pos; positivity
  have hc := core_odd hp
  have he := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hpow : 2^padicValNat 2 x * x.divMaxPow 2 = 2^e*u := he.trans h
  rcases lt_trichotomy (padicValNat 2 x) e with hlt|heq|hgt
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hj,add_assoc,pow_add,mul_assoc] at hpow
    have := Nat.mul_left_cancel (show 0 < 2^padicValNat 2 x by positivity) hpow
    rw [this,pow_succ',mul_assoc] at hc
    exact (by have := Nat.odd_iff.mp hc; omega)
  · rw [heq] at hpow
    exact Nat.mul_left_cancel (by positivity) hpow
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_lt hgt
    rw [hj,add_assoc,pow_add,mul_assoc] at hpow
    have := Nat.mul_left_cancel (show 0 < 2^e by positivity) hpow
    rw [← this,pow_succ',mul_assoc] at ho
    exact (by have := Nat.odd_iff.mp ho; omega)

private lemma core_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x*y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  apply core_unique (e := padicValNat 2 x + padicValNat 2 y) _ ((core_odd hx).mul (core_odd hy))
  rw [pow_add,mul_mul_mul_comm (2^_) (2^_), Nat.pow_padicValNat_mul_divMaxPow,
    Nat.pow_padicValNat_mul_divMaxPow]

private lemma core_fib {x : ℕ} (hf : IsFibbinary x) : IsFibbinary (x.divMaxPow 2) := by
  apply (fib_scale _ (padicValNat 2 x)).mp
  rwa [mul_comm,Nat.pow_padicValNat_mul_divMaxPow]

private lemma pattern (i : ℕ) :
    (a (i+2)).divMaxPow 2 % 4 = (if i%3 = 0 then 1 else 3) ∧
    (a (i+3)).divMaxPow 2 % 4 = (if i%3 = 2 then 1 else 3) := by
  induction i with
  | zero =>
    have h2 := core_unique (x := 2) (u := 1) (e := 1) rfl (by decide)
    have h3 := core_unique (x := 3) (u := 3) (e := 0) rfl (by decide)
    rw [two,three,h2,h3]
    decide
  | succ i ih =>
    have hx := positive i
    have hy := positive (i+1)
    have hz := positive (i+2)
    have hf := core_fib (choice_spec i).2.2
    rw [core_mul (Nat.mul_pos hz hy) hx,core_mul hz hy] at hf
    have ho := ((core_odd hz).mul (core_odd hy)).mul (core_odd hx)
    have hr : ((a (i+4)).divMaxPow 2 * (a (i+3)).divMaxPow 2 * (a (i+2)).divMaxPow 2)%4 = 1 := by
      let z := (a (i+4)).divMaxPow 2 * (a (i+3)).divMaxPow 2 * (a (i+2)).divMaxPow 2
      have hz0 : z%2 = 1 := Nat.odd_iff.mp ho
      have hb := (fib_bits z).mp hf 0
      rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq] at hb
      change z%4 = 1
      simp [hz0] at hb
      omega
    rw [Nat.mul_mod,Nat.mul_mod ((a (i+4)).divMaxPow 2) ((a (i+3)).divMaxPow 2) 4,ih.1,ih.2] at hr
    change (a (i+3)).divMaxPow 2 % 4 = _ ∧ (a (i+4)).divMaxPow 2 % 4 = _
    rw [ih.2]
    split_ifs at * <;> omega

private lemma residue (i : ℕ) :
    (a (i+2)*a (i+3)).divMaxPow 2 % 4 = if i%3 = 1 then 1 else 3 := by
  rw [core_mul (positive i) (positive (i+1)),Nat.mul_mod,(pattern i).1,(pattern i).2]
  split_ifs <;> omega

private lemma retain {J S : Finset ℕ} {g : ℕ → ℕ} (hg : Function.Injective g) :
    J.card ≤ (J.filter (fun j => g j ∉ S)).card + S.card := by
  have hcard : (J.filter (fun j => g j ∈ S)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn g
    · exact fun _ h => (Finset.mem_filter.mp h).2
    · exact hg.injOn
  have h := Finset.card_filter_add_card_filter_not (s := J) (p := fun j => g j ∈ S)
  omega


private lemma gap (d : ℕ) : (d+10)*10^d ≤ 10*11^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right 11 ih, Nat.zero_le (d * 10^d)]



private lemma a_one : a 1 = 1 := at_index (n := 0) (i := 0) (by decide +kernel)
private lemma a_two : a 2 = 2 := two
private lemma a_three : a 3 = 3 := three
private lemma length_terms (n : ℕ) : (terms n).length = n + 3 := len n
private lemma terms_getLastD {n : ℕ} : (terms n).getLastD 0 = a (n + 3) := (tail_values n).1
private lemma terms_dropLast_getLastD {n : ℕ} : (terms n).dropLast.getLastD 0 = a (n + 2) := (tail_values n).2
private lemma a_eq_next {n : ℕ} (hn : 4 ≤ n) : a n = next (terms (n - 4)) := by
  have := a_next (n - 4)
  rwa [show n - 4 + 4 = n by omega] at this
private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases eq_or_lt_of_le hn with rfl | h
  · rw [a_one]; decide
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    exact positive i
private lemma injection : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro n m hn hm he
  by_cases hn1 : n = 1
  · subst n
    by_cases hm1 : m = 1
    · exact hm1.symm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    rw [a_one] at he
    cases j with
    | zero => rw [two] at he; omega
    | succ j =>
      cases j with
      | zero => rw [three] at he; omega
      | succ j =>
        exact ((choice_spec j).2.1 (he ▸ mem_index (i := 0) (by omega))).elim
  · by_cases hm1 : m = 1
    · subst m
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      rw [a_one] at he
      cases i with
      | zero => rw [two] at he; omega
      | succ i =>
        cases i with
        | zero => rw [three] at he; omega
        | succ i =>
          exact ((choice_spec i).2.1 (he.symm ▸ mem_index (i := 0) (by omega))).elim
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
      have := injective_shift he
      omega


private theorem append_spaced (x d : ℕ) (hd : d ≤ 1)
    (hx : ∀ i : ℕ, x.testBit (2 * i + 1) = false) :
    ∀ i : ℕ, (4 * x + d).testBit (2 * i + 1) = false := by
  intro i
  cases i with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by decide, Nat.testBit_eq_decide_div_mod_eq]
    have h : (4 * x + d) / 2 ^ 1 = 2 * x := by norm_num; omega
    rw [h]
    simp
  | succ i =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, Nat.testBit_add]
    have h : (4 * x + d) / 2 ^ 2 = x := by norm_num; omega
    simpa only [h] using hx i

private theorem fibbinary_of_spaced (x : ℕ)
    (h : ∀ i : ℕ, x.testBit (2 * i + 1) = false) : IsFibbinary x := by
  unfold IsFibbinary
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [Nat.add_comm 1, h]; simp
  · rw [h]; simp

private theorem subset_sum_four_spaced (s : Finset ℕ) :
    ∀ i : ℕ, (∑ j ∈ s, 4 ^ j).testBit (2 * i + 1) = false := by
  intro i
  have haux : ∀ m : ℕ, ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
      ∀ i : ℕ, (∑ j ∈ s, 4 ^ j).testBit (2 * i + 1) = false := by
    intro m
    induction m with
    | zero =>
      intro s hs i
      have : s = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := hs j hj; omega)
      subst this
      simp
    | succ m ih =>
      intro s hs i
      let s' := (s.erase 0).image (· - 1)
      have hs' : ∀ j ∈ s', j < m := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hkm : k < m + 1 := hs k (Finset.mem_erase.mp hk).2
        omega
      have heq : ∑ j ∈ s, 4 ^ j =
          4 * (∑ j ∈ s', 4 ^ j) + if 0 ∈ s then 1 else 0 := by
        have hsum_er : ∑ j ∈ s.erase 0, 4 ^ j = 4 * ∑ j ∈ s', 4 ^ j := by
          rw [Finset.mul_sum]
          rw [show s' = (s.erase 0).image (· - 1) from rfl]
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          · intro a ha b hb hab
            have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
            have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
            dsimp only at hab
            omega
        by_cases h0 : 0 ∈ s
        · rw [if_pos h0, ← hsum_er, ← Finset.add_sum_erase s _ h0]
          simp [add_comm]
        · rw [if_neg h0, add_zero, ← hsum_er, Finset.erase_eq_of_notMem h0]
      rw [heq]
      exact append_spaced _ _ (by split_ifs <;> decide) (ih s' hs') i
  exact haux (s.sup id + 1) s (fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) i

private theorem subset_sum_four_fibbinary (s : Finset ℕ) :
    IsFibbinary (∑ j ∈ s, 4 ^ j) :=
  fibbinary_of_spaced _ (subset_sum_four_spaced s)

private lemma fibbinary_half {x : ℕ} (h : IsFibbinary (2 * x)) : IsFibbinary x := by
  rw [IsFibbinary, Nat.shiftRight_eq_div_pow, pow_one] at h ⊢
  have hx : 2 * x / 2 = x := by omega
  rw [hx] at h
  have h' : (2 * x &&& x) / 2 = 0 / 2 := congrArg (fun z : ℕ => z / 2) h
  simpa only [Nat.and_div_two, hx, Nat.zero_div] using h'

/-- Appending a zero bit also preserves the absence of adjacent ones. -/
private lemma fibbinary_double {x : ℕ} (h : IsFibbinary x) : IsFibbinary (2 * x) := by
  rw [IsFibbinary, Nat.shiftRight_eq_div_pow, pow_one] at h ⊢
  have hx : 2 * x / 2 = x := by omega
  rw [hx]
  have hdiv : (2 * x &&& x) / 2 = 0 := by
    simpa only [Nat.and_div_two, hx] using h
  have hmod : (2 * x &&& x) % 2 ≠ 1 := by
    intro ho
    have hm := (Nat.and_mod_two_eq_one.mp ho).1
    omega
  omega

private lemma fibbinary_two_mul_iff {x : ℕ} : IsFibbinary (2 * x) ↔ IsFibbinary x :=
  ⟨fibbinary_half, fibbinary_double⟩

private lemma fibbinary_pow_two_mul (j x : ℕ) (h : IsFibbinary x) :
    IsFibbinary (2 ^ j * x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simpa only [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (fibbinary_double ih)

private lemma fibbinary_pow_two_mul_iff (j x : ℕ) :
    IsFibbinary (2 ^ j * x) ↔ IsFibbinary x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : 2 ^ (j + 1) * x = 2 * (2 ^ j * x) := by rw [pow_succ]; ring
    rw [this, fibbinary_two_mul_iff, ih]

/-- The odd part of a natural number (`oddPart 0 = 0`). -/
private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      oddPart ((n + 1) / 2)
    else
      n + 1
termination_by n => n
decreasing_by omega

private lemma oddPart_zero : oddPart 0 = 0 := by rw [oddPart]

private lemma oddPart_of_odd {k : ℕ} (hk : Odd k) : oddPart k = k := by
  cases k with
  | zero => obtain ⟨r, hr⟩ := hk; omega
  | succ n =>
    rw [oddPart]
    have hmod : (n + 1) % 2 ≠ 0 := by obtain ⟨r, hr⟩ := hk; omega
    simp [hmod]

private lemma oddPart_two_mul (k : ℕ) : oddPart (2 * k) = oddPart k := by
  cases k with
  | zero => simp [oddPart_zero]
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, oddPart]
    have hmod : ((2 * n + 1) + 1) % 2 = 0 := by omega
    rw [if_pos hmod, show ((2 * n + 1) + 1) / 2 = n + 1 by omega]

private lemma oddPart_pow_two_mul (j k : ℕ) : oddPart (2 ^ j * k) = oddPart k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 ^ (j + 1) * k = 2 * (2 ^ j * k) by rw [pow_succ]; ring, oddPart_two_mul, ih]

private lemma eq_pow_two_mul_oddPart {k : ℕ} (hk : 0 < k) :
    ∃ j : ℕ, k = 2 ^ j * oddPart k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨v, hv⟩ := he
      have hk2 : k = 2 * v := by omega
      obtain ⟨j, hj⟩ := ih v (by omega) (by omega)
      refine ⟨j + 1, ?_⟩
      rw [hk2, oddPart_two_mul]
      calc
        2 * v = 2 * (2 ^ j * oddPart v) := by rw [← hj]
        _ = 2 ^ (j + 1) * oddPart v := by rw [pow_succ]; ring
    · exact ⟨0, by rw [pow_zero, one_mul, oddPart_of_odd ho]⟩

private lemma oddPart_odd {k : ℕ} (hk : 0 < k) : Odd (oddPart k) := by
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart hk
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨v, hv⟩ := he
      have hk2 : k = 2 * v := by omega
      rw [hk2, oddPart_two_mul]
      obtain ⟨j', hj'⟩ := eq_pow_two_mul_oddPart (k := v) (by omega)
      exact ih v (by omega) (by omega) j' hj'
    · rw [oddPart_of_odd ho]; exact ho

private lemma oddPart_pos {k : ℕ} (hk : 0 < k) : 0 < oddPart k := by
  obtain ⟨r, hr⟩ := oddPart_odd hk; omega

private lemma oddPart_le (k : ℕ) : oddPart k ≤ k := by
  cases k with
  | zero => simp [oddPart_zero]
  | succ n =>
    obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart (k := n + 1) (by omega)
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    calc
      oddPart (n + 1) = 1 * oddPart (n + 1) := by ring
      _ ≤ 2 ^ j * oddPart (n + 1) := Nat.mul_le_mul_right _ hpos
      _ = n + 1 := hj.symm

private lemma oddPart_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    oddPart (x * y) = oddPart x * oddPart y := by
  obtain ⟨i, hi⟩ := eq_pow_two_mul_oddPart hx
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart hy
  have hxy : x * y = 2 ^ (i + j) * (oddPart x * oddPart y) := by
    calc
      x * y = (2 ^ i * oddPart x) * (2 ^ j * oddPart y) := by rw [← hi, ← hj]
      _ = 2 ^ (i + j) * (oddPart x * oddPart y) := by rw [pow_add]; ring
  rw [hxy, oddPart_pow_two_mul, oddPart_of_odd ((oddPart_odd hx).mul (oddPart_odd hy))]

private lemma fibbinary_mul_oddPart_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    IsFibbinary (x * y) ↔ IsFibbinary (oddPart x * oddPart y) := by
  obtain ⟨i, hi⟩ := eq_pow_two_mul_oddPart hx
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart hy
  have hxy : x * y = 2 ^ (i + j) * (oddPart x * oddPart y) := by
    calc
      x * y = (2 ^ i * oddPart x) * (2 ^ j * oddPart y) := by rw [← hi, ← hj]
      _ = 2 ^ (i + j) * (oddPart x * oddPart y) := by rw [pow_add]; ring
  rw [hxy, fibbinary_pow_two_mul_iff]

private lemma fibbinary_triple_oddPart_iff {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IsFibbinary (x * y * z) ↔ IsFibbinary (oddPart x * oddPart y * oddPart z) := by
  rw [fibbinary_mul_oddPart_iff (Nat.mul_pos hx hy) hz, oddPart_mul hx hy]



private lemma repunit_mul_eq (m : ℕ) : 3 * (∑ i ∈ Finset.range m, 4 ^ i) + 1 = 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega


/-! ## Section 5: Uniform base-4 subset-sum theorem and unconditional B3 lower bound -/

/-- Elementary bound `cos (π / 16) ≤ 99 / 100`, obtained from `cos (π / 4) = √2 / 2`
by applying the double-angle formula twice. -/
private lemma cos_pi_div_16_le : Real.cos (Real.pi / 16) ≤ 99 / 100 := by
  have h4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have h4_le : Real.cos (Real.pi / 4) ≤ 72 / 100 := by
    rw [h4]
    have hsq : Real.sqrt 2 ≤ 144 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have h8_nn : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h8_sq : Real.cos (Real.pi / 8) ^ 2 = (1 + Real.cos (Real.pi / 4)) / 2 := by
    have := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at this
    linarith
  have h8_le : Real.cos (Real.pi / 8) ≤ 93 / 100 := by nlinarith
  have h16_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h16_sq : Real.cos (Real.pi / 16) ^ 2 = (1 + Real.cos (Real.pi / 8)) / 2 := by
    have := Real.cos_two_mul (Real.pi / 16)
    rw [show 2 * (Real.pi / 16) = Real.pi / 8 by ring] at this
    linarith
  nlinarith

private lemma norm_one_add_exp_I_div_two (θ : ℝ) :
    ‖(1 + Complex.exp (Complex.I * (θ : ℂ))) / 2‖ = |Real.cos (θ / 2)| := by
  have he : 1 + Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * (Real.cos (θ / 2) : ℂ)) := by
    have hcos_eq : (Real.cos (θ / 2) : ℂ) =
        (Complex.exp ((θ / 2 : ℝ) * Complex.I) + Complex.exp (-(θ / 2 : ℝ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
    rw [hcos_eq, show Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (2 * ((Complex.exp ((θ / 2 : ℝ) * Complex.I) +
          Complex.exp (-(θ / 2 : ℝ) * Complex.I)) / 2)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp ((θ / 2 : ℝ) * Complex.I) +
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (-(θ / 2 : ℝ) * Complex.I) by ring]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h1 : Complex.I * ((θ / 2 : ℝ) : ℂ) + (θ / 2 : ℝ) * Complex.I =
        Complex.I * (θ : ℂ) := by push_cast; ring
    have h2 : Complex.I * ((θ / 2 : ℝ) : ℂ) + -(θ / 2 : ℝ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero, add_comm]
  rw [he]
  have h2 : (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * (Real.cos (θ / 2) : ℂ))) / 2 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ) := by ring
  rw [h2, norm_mul, show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma abs_cos_pi_div_add_nat (k : ℕ) (y : ℝ) :
    |Real.cos (Real.pi * ((k : ℝ) + y))| = |Real.cos (Real.pi * y)| := by
  have heq : Real.pi * ((k : ℝ) + y) = Real.pi * y + k * Real.pi := by ring
  rw [heq, Real.cos_add_nat_mul_pi]
  simp [abs_mul]

private def b4Word (d L ξ : ℕ) (j : Fin L) : Fin 4 :=
  ⟨((ξ * 4 ^ (j.val + 1)) / d) % 4, Nat.mod_lt _ (by decide)⟩

private def b4Active (L : ℕ) (w : Fin L → Fin 4) (j : Fin (L - 1)) : Prop :=
  w ⟨j.val, by omega⟩ = 1 ∨ w ⟨j.val, by omega⟩ = 2 ∨
    w ⟨j.val, by omega⟩ ≠ w ⟨j.val + 1, by omega⟩

private noncomputable def b4ActCnt (L : ℕ) (w : Fin L → Fin 4) : ℕ := by
  classical
  exact (Finset.univ.filter (b4Active L w)).card

private lemma b4Word_eq_rem (d L ξ : ℕ) (hd : 0 < d) (j : Fin L) :
    (b4Word d L ξ j).val = (4 * ((ξ * 4 ^ j.val) % d)) / d := by
  dsimp only [b4Word]
  have hdiv : ξ * 4 ^ j.val = d * ((ξ * 4 ^ j.val) / d) + (ξ * 4 ^ j.val) % d :=
    (Nat.div_add_mod _ _).symm
  have hmul : ξ * 4 ^ (j.val + 1) =
      d * (4 * ((ξ * 4 ^ j.val) / d)) + 4 * ((ξ * 4 ^ j.val) % d) := by
    rw [pow_succ]; linarith
  rw [hmul, Nat.mul_add_div hd]
  rw [show 4 * ((ξ * 4 ^ j.val) / d) + (4 * ((ξ * 4 ^ j.val) % d)) / d =
      (4 * ((ξ * 4 ^ j.val) % d)) / d + 4 * ((ξ * 4 ^ j.val) / d) by ring,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
    have := Nat.mod_lt (ξ * 4 ^ j.val) hd; omega))

private lemma b4Word_val_sum (d L ξ : ℕ) (hd : 0 < d) (hξ : ξ < d) :
    ∑ j : Fin L, (b4Word d L ξ j).val * 4 ^ (L - 1 - j.val) = (ξ * 4 ^ L) / d := by
  induction L with
  | zero =>
    simp [Nat.div_eq_of_lt hξ]
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ i : Fin L, (b4Word d (L + 1) ξ i.castSucc).val *
        4 ^ (L + 1 - 1 - i.castSucc.val) =
        4 * ∑ i : Fin L, (b4Word d L ξ i).val * 4 ^ (L - 1 - i.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hw : (b4Word d (L + 1) ξ i.castSucc).val = (b4Word d L ξ i).val := rfl
      rw [hw]
      have he : L + 1 - 1 - i.castSucc.val = (L - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [he, pow_succ]; ring
    rw [hfirst, ih]
    have hlast_pow : L + 1 - 1 - (Fin.last L).val = 0 := by simp [Fin.last]
    rw [hlast_pow, pow_zero, mul_one]
    dsimp only [b4Word]
    simp only [Fin.val_last]
    have hq_eq : (ξ * 4 ^ (L + 1)) / d = 4 * ((ξ * 4 ^ L) / d) +
        (4 * ((ξ * 4 ^ L) % d)) / d := by
      have hdiv := (Nat.div_add_mod (ξ * 4 ^ L) d).symm
      have hmul : ξ * 4 ^ (L + 1) =
          d * (4 * ((ξ * 4 ^ L) / d)) + 4 * ((ξ * 4 ^ L) % d) := by
        rw [pow_succ]; linarith
      rw [hmul, Nat.mul_add_div hd]
    have hlt4 : (4 * ((ξ * 4 ^ L) % d)) / d < 4 :=
      Nat.div_lt_of_lt_mul (by
        have := Nat.mod_lt (ξ * 4 ^ L) hd; omega)
    rw [hq_eq]
    have hmod : (4 * ((ξ * 4 ^ L) / d) + (4 * ((ξ * 4 ^ L) % d)) / d) % 4 =
        (4 * ((ξ * 4 ^ L) % d)) / d := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt4]
    rw [hmod, add_comm]

private lemma b4Word_inj {d L : ℕ} (hd : 0 < d) (hL : d < 4 ^ L) :
    Set.InjOn (b4Word d L) (Finset.Ico 1 d : Set ℕ) := by
  intro x hx y hy heq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
  have hsx := b4Word_val_sum d L x hd hx.2
  have hsy := b4Word_val_sum d L y hd hy.2
  rw [heq] at hsx
  have hq : (x * 4 ^ L) / d = (y * 4 ^ L) / d := hsx.symm.trans hsy
  have hx1 := Nat.div_add_mod (x * 4 ^ L) d
  have hx2 := Nat.mod_lt (x * 4 ^ L) hd
  have hy1 := Nat.div_add_mod (y * 4 ^ L) d
  have hy2 := Nat.mod_lt (y * 4 ^ L) hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hstep : (x + 1) * 4 ^ L ≤ y * 4 ^ L := Nat.mul_le_mul_right _ h
    have hstep2 : x * 4 ^ L + 4 ^ L ≤ y * 4 ^ L := by linarith
    have hle1 : d * (x * 4 ^ L / d) ≤ x * 4 ^ L := by omega
    have hstep3 : d * (x * 4 ^ L / d) + d ≤ d * (y * 4 ^ L / d) + y * 4 ^ L % d := by omega
    rw [hq] at hstep3; omega
  · have hstep : (y + 1) * 4 ^ L ≤ x * 4 ^ L := Nat.mul_le_mul_right _ h
    have hstep2 : y * 4 ^ L + 4 ^ L ≤ x * 4 ^ L := by linarith
    have hle1 : d * (y * 4 ^ L / d) ≤ y * 4 ^ L := by omega
    have hstep3 : d * (y * 4 ^ L / d) + d ≤ d * (x * 4 ^ L / d) + x * 4 ^ L % d := by omega
    rw [hq] at hstep3; omega

private lemma b4Word_ne_const_zero {d L ξ : ℕ} (hd : 0 < d) (hL : d < 4 ^ L)
    (hx1 : 1 ≤ ξ) (hx2 : ξ < d) : b4Word d L ξ ≠ (fun _ => 0) := by
  intro heq
  have hs := b4Word_val_sum d L ξ hd hx2
  rw [heq] at hs
  simp only [Fin.val_zero, zero_mul, Finset.sum_const_zero] at hs
  have hpos : 0 < (ξ * 4 ^ L) / d :=
    Nat.div_pos (by nlinarith) hd
  omega

private lemma b4Word_ne_const_three {d L ξ : ℕ} (hd : 0 < d) (hL : d < 4 ^ L)
    (hx2 : ξ < d) : b4Word d L ξ ≠ (fun _ => 3) := by
  intro heq
  have hs := b4Word_val_sum d L ξ hd hx2
  rw [heq] at hs
  have hsum3 : ∑ j : Fin L, (3 : Fin 4).val * 4 ^ (L - 1 - j.val) = 4 ^ L - 1 := by
    have hbij : ∑ j : Fin L, 4 ^ (L - 1 - j.val) = ∑ i ∈ Finset.range L, 4 ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_equiv (Fin.revPerm) (fun _ => by simp) (fun i _ => by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 1; omega)
    have h3 : ∑ j : Fin L, (3 : Fin 4).val * 4 ^ (L - 1 - j.val) =
        3 * ∑ j : Fin L, 4 ^ (L - 1 - j.val) := by
      rw [Finset.mul_sum]; rfl
    rw [h3, hbij]
    have := repunit_mul_eq L
    omega
  rw [hsum3] at hs
  have hdiv : (4 ^ L - 1) * d ≤ ξ * 4 ^ L := by
    rw [hs]; exact Nat.div_mul_le_self _ _
  have h1 : 1 ≤ 4 ^ L := Nat.one_le_pow _ _ (by decide)
  have hmul : (4 ^ L - 1) * d + d = 4 ^ L * d := by
    calc (4 ^ L - 1) * d + d = ((4 ^ L - 1) + 1) * d := by ring
      _ = 4 ^ L * d := by rw [Nat.sub_add_cancel h1]
  have hlt : ξ * 4 ^ L + 4 ^ L ≤ d * 4 ^ L := by
    calc ξ * 4 ^ L + 4 ^ L = (ξ + 1) * 4 ^ L := by ring
      _ ≤ d * 4 ^ L := Nat.mul_le_mul_right _ hx2
  linarith

private lemma blockProd_le_pow_actCnt {d L ξ : ℕ} (hd : 0 < d) :
    ∏ j ∈ Finset.range L, |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)| ≤
      (99 / 100 : ℝ) ^ b4ActCnt L (b4Word d L ξ) := by
  classical
  have hcos16 := cos_pi_div_16_le
  have hcos16_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hstep : ∀ j : Fin (L - 1), b4Active L (b4Word d L ξ) j →
      |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| ≤ 99 / 100 := by
    intro j hact
    let r := (ξ * 4 ^ j.val) % d
    have hr_lt : r < d := Nat.mod_lt _ hd
    have hq_eq : ((ξ * 4 ^ j.val : ℕ) : ℝ) / d =
        (((ξ * 4 ^ j.val) / d : ℕ) : ℝ) + (r : ℝ) / d := by
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hdm : ξ * 4 ^ j.val = d * ((ξ * 4 ^ j.val) / d) + r :=
        (Nat.div_add_mod (ξ * 4 ^ j.val) d).symm
      field_simp [hd_ne]
      exact_mod_cast hdm
    rw [show Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d =
        Real.pi * (((ξ * 4 ^ j.val : ℕ) : ℝ) / d) by ring,
      hq_eq, abs_cos_pi_div_add_nat]
    have hdj : (b4Word d L ξ ⟨j.val, by omega⟩).val = (4 * r) / d :=
      b4Word_eq_rem d L ξ hd ⟨j.val, by omega⟩
    have hdj1 : (b4Word d L ξ ⟨j.val + 1, by omega⟩).val = (4 * ((4 * r) % d)) / d := by
      have he := b4Word_eq_rem d L ξ hd ⟨j.val + 1, by omega⟩
      have hm : (ξ * 4 ^ (j.val + 1)) % d = (4 * r) % d := by
        dsimp only [r]
        rw [pow_succ, show ξ * (4 ^ j.val * 4) = 4 * (ξ * 4 ^ j.val) by ring,
          Nat.mul_mod, Nat.mul_mod 4 ((ξ * 4 ^ j.val) % d), Nat.mod_mod]
      rwa [hm] at he
    have hd_pos_r : (0 : ℝ) < d := by exact_mod_cast hd
    have hbound : Real.pi / 16 ≤ Real.pi * ((r : ℝ) / d) ∧
        Real.pi * ((r : ℝ) / d) ≤ 15 * Real.pi / 16 := by
      have h0 : 4 * r = d * ((4 * r) / d) + (4 * r) % d := (Nat.div_add_mod _ _).symm
      have h0' : 4 * ((4 * r) % d) =
          d * ((4 * ((4 * r) % d)) / d) + (4 * ((4 * r) % d)) % d :=
        (Nat.div_add_mod _ _).symm
      have hmod1 : (4 * r) % d < d := Nat.mod_lt _ hd
      have hmod2 : (4 * ((4 * r) % d)) % d < d := Nat.mod_lt _ hd
      have hd_r : d ≤ 16 * r ∧ 16 * r ≤ 15 * d := by
        rcases hact with h1 | h2 | hne
        · have hv : (4 * r) / d = 1 := by rw [← hdj, h1]; rfl
          rw [hv] at h0; omega
        · have hv : (4 * r) / d = 2 := by rw [← hdj, h2]; rfl
          rw [hv] at h0; omega
        · have hv_ne : (4 * r) / d ≠ (4 * ((4 * r) % d)) / d := by
            intro he; apply hne; apply Fin.ext; rw [hdj, hdj1, he]
          have hv_lt1 : (4 * r) / d < 4 := by
            rw [← hdj]; exact (b4Word d L ξ ⟨j.val, by omega⟩).isLt
          have hv_lt2 : (4 * ((4 * r) % d)) / d < 4 := by
            rw [← hdj1]; exact (b4Word d L ξ ⟨j.val + 1, by omega⟩).isLt
          have hqcases : (4 * r) / d = 0 ∨ (4 * r) / d = 1 ∨ (4 * r) / d = 2 ∨ (4 * r) / d = 3 := by omega
          rcases hqcases with hq0 | hq1 | hq2 | hq3
          · have hq2ge : 1 ≤ (4 * ((4 * r) % d)) / d := by omega
            have hdm : d ≤ 4 * ((4 * r) % d) := by
              have := Nat.mul_le_mul_left d hq2ge; omega
            rw [hq0] at h0; omega
          · rw [hq1] at h0; omega
          · rw [hq2] at h0; omega
          · have hq2le : (4 * ((4 * r) % d)) / d ≤ 2 := by omega
            have hdm : 4 * ((4 * r) % d) ≤ 3 * d := by
              have := Nat.mul_le_mul_left d hq2le; omega
            rw [hq3] at h0; omega
      constructor
      · have : (1 : ℝ) / 16 ≤ (r : ℝ) / d := by
          rw [div_le_div_iff₀ (by norm_num) hd_pos_r]
          exact_mod_cast (by linarith [hd_r.1] : 1 * d ≤ r * 16)
        nlinarith [Real.pi_pos]
      · have : (r : ℝ) / d ≤ 15 / 16 := by
          rw [div_le_div_iff₀ hd_pos_r (by norm_num)]
          exact_mod_cast (by linarith [hd_r.2] : r * 16 ≤ 15 * d)
        nlinarith [Real.pi_pos]
    have hcos_le : |Real.cos (Real.pi * ((r : ℝ) / d))| ≤ Real.cos (Real.pi / 16) := by
      have hsub : Real.pi * ((r : ℝ) / d) ≤ Real.pi - Real.pi / 16 := by linarith [hbound.2]
      by_cases hmid : Real.pi * ((r : ℝ) / d) ≤ Real.pi / 2
      · rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hmid⟩)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos, hbound.1], by linarith [Real.pi_pos]⟩ hbound.1
      · rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos]))]
        have hanti := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hbound.1], by linarith [Real.pi_pos]⟩ hsub
        rw [Real.cos_pi_sub] at hanti
        linarith
    exact hcos_le.trans hcos16
  have hfin : ∏ j ∈ Finset.range L, |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)| =
      ∏ j : Fin L, |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| :=
    (Fin.prod_univ_eq_prod_range
      (fun j => |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)|) L).symm
  rw [hfin]
  have hsub : (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
      (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have h1 : ∏ j : Fin L, |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| ≤
      ∏ j ∈ (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
        (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
        |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| := by
    rw [← Finset.prod_sdiff hsub]
    have hrest_le : ∏ j ∈ Finset.univ \
        (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
          (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
        |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
    have himg_nn : 0 ≤ ∏ j ∈ (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
        (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
        |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| :=
      Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    calc
      (∏ j ∈ Finset.univ \ _, _) * (∏ j ∈ _, _) ≤ 1 * (∏ j ∈ _, _) :=
        mul_le_mul_of_nonneg_right hrest_le himg_nn
      _ = _ := one_mul _
  calc
    ∏ j : Fin L, |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)|
      ≤ ∏ j ∈ (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
          (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
          |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| := h1
    _ = ∏ j ∈ Finset.univ.filter (b4Active L (b4Word d L ξ)),
          |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| := by
        rw [Finset.prod_image]
        intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
    _ ≤ ∏ _j ∈ Finset.univ.filter (b4Active L (b4Word d L ξ)), (99 / 100 : ℝ) := by
        exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j hj =>
          hstep j (Finset.mem_filter.mp hj).2)
    _ = (99 / 100 : ℝ) ^ b4ActCnt L (b4Word d L ξ) := by
        rw [Finset.prod_const]; rfl

private lemma word_weight_sum_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    ∑ w ∈ (Finset.univ.filter (fun w : Fin (n + 1) → Fin 4 =>
        w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt (n + 1) w ≤
      (7 / 2 : ℝ) * ((1 + 4 * x) ^ n - 1) := by
  classical
  let nonconst (m : ℕ) : Finset (Fin (m + 1) → Fin 4) :=
    Finset.univ.filter (fun w => w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))
  have hsnoc_act : ∀ (m : ℕ) (w : Fin (m + 1) → Fin 4) (c : Fin 4),
      b4ActCnt (m + 2) (Fin.snoc w c) = b4ActCnt (m + 1) w +
        if (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c) then 1 else 0 := by
    intro m w c
    unfold b4ActCnt
    have hsplit : (Finset.univ.filter (b4Active (m + 2) (Fin.snoc w c))) =
        (Finset.univ.filter (b4Active (m + 1) w)).image (fun j : Fin m =>
          (⟨j.val, by omega⟩ : Fin (m + 1))) ∪
        (if (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c)
          then {Fin.last m} else ∅) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      by_cases hlast : j = Fin.last m
      · subst hlast
        have hnot_img : ¬ ∃ a : Fin m, b4Active (m + 1) w a ∧
            (⟨a.val, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          rintro ⟨a, _, ha⟩
          have := congrArg Fin.val ha
          simp [Fin.last] at this
          omega
        simp only [hnot_img, false_or]
        have hact_eq : b4Active (m + 2) (Fin.snoc w c) (Fin.last m) ↔
            (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c) := by
          unfold b4Active
          have h1 : Fin.snoc (α := fun _ => Fin 4) w c ⟨(Fin.last m).val, by simp⟩ = w (Fin.last m) := by
            have := Fin.snoc_castSucc (α := fun _ => Fin 4) c w (Fin.last m)
            simpa [Fin.last] using this
          have h2 : Fin.snoc (α := fun _ => Fin 4) w c ⟨(Fin.last m).val + 1, by simp⟩ = c := by
            have := Fin.snoc_last (α := fun _ => Fin 4) c w
            simpa [Fin.last] using this
          rw [h1, h2]
        rw [hact_eq]
        by_cases hcond : w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c
        · simp [hcond]
        · simp [hcond]
      · have hjlt : j.val < m := by
          have := j.isLt
          have : j.val ≠ m := fun h => hlast (Fin.ext h)
          omega
        have hnot_last : j ∉ (if (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c)
            then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
          split_ifs <;> simp [hlast]
        simp only [hnot_last, or_false]
        constructor
        · intro ha
          refine ⟨⟨j.val, hjlt⟩, ?_, Fin.ext rfl⟩
          unfold b4Active at ha ⊢
          have h1 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val, by omega⟩ = w ⟨j.val, by omega⟩ :=
            Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val, by omega⟩ : Fin (m + 1))
          have h2 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val + 1, by omega⟩ = w ⟨j.val + 1, by omega⟩ :=
            Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val + 1, by omega⟩ : Fin (m + 1))
          rwa [h1, h2] at ha
        · rintro ⟨a, ha, heq⟩
          have hav : a.val = j.val := congrArg Fin.val heq
          unfold b4Active at ha ⊢
          have h1 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val, by omega⟩ = w ⟨a.val, by omega⟩ := by
            have hs : Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc =
                w ⟨j.val, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val, by omega⟩ : Fin (m + 1))
            change Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = _
            rw [hs]; congr 1; exact Fin.ext hav.symm
          have h2 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val + 1, by omega⟩ = w ⟨a.val + 1, by omega⟩ := by
            have hs : Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val + 1, by omega⟩ : Fin (m + 1)).castSucc =
                w ⟨j.val + 1, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val + 1, by omega⟩ : Fin (m + 1))
            change Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val + 1, by omega⟩ : Fin (m + 1)).castSucc = _
            rw [hs]; congr 1; exact Fin.ext (show j.val + 1 = a.val + 1 by omega)
          rwa [h1, h2]
    rw [hsplit, Finset.card_union_of_disjoint]
    · have hcimg : ((Finset.univ.filter (b4Active (m + 1) w)).image
          (fun j : Fin m => (⟨j.val, by omega⟩ : Fin (m + 1)))).card =
          (Finset.univ.filter (b4Active (m + 1) w)).card :=
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      rw [hcimg]
      split_ifs <;> simp
    · split_ifs
      · simp only [Finset.disjoint_singleton_right, Finset.mem_image, not_exists, not_and]
        intro a _ ha
        have hv : a.val = m := congrArg Fin.val ha
        exact absurd hv (Nat.ne_of_lt a.isLt)
      · exact Finset.disjoint_empty_right _
  have hrec : ∀ m : ℕ, 1 ≤ m →
      ∑ w ∈ nonconst (m + 1), x ^ b4ActCnt (m + 2) w ≤
        (1 + 4 * x) * (∑ w ∈ nonconst m, x ^ b4ActCnt (m + 1) w) + 6 * x := by
    intro m _
    have hbij : ∑ w ∈ nonconst (m + 1), x ^ b4ActCnt (m + 2) w =
        ∑ p ∈ (Finset.univ : Finset ((Fin (m + 1) → Fin 4) × Fin 4)).filter
          (fun p => Fin.snoc (α := fun _ => Fin 4) p.1 p.2 ≠ (fun _ => 0) ∧
                    Fin.snoc (α := fun _ => Fin 4) p.1 p.2 ≠ (fun _ => 3)),
          x ^ b4ActCnt (m + 2) (Fin.snoc (α := fun _ => Fin 4) p.1 p.2) := by
      refine Finset.sum_nbij (fun w => (Fin.init w, w (Fin.last (m + 1)))) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [nonconst, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [Fin.snoc_init_self] using hw
      · intro w1 _ w2 _ h
        have h1 : Fin.init w1 = Fin.init w2 := congrArg Prod.fst h
        have h2 : w1 (Fin.last (m + 1)) = w2 (Fin.last (m + 1)) := congrArg Prod.snd h
        rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, h1, h2]
      · intro p hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_image, nonconst,
          Finset.mem_univ, true_and] at hp ⊢
        refine ⟨Fin.snoc (α := fun _ => Fin 4) p.1 p.2, hp, ?_⟩
        exact Prod.ext (Fin.init_snoc (α := fun _ => Fin 4) p.2 p.1)
          (Fin.snoc_last (α := fun _ => Fin 4) p.2 p.1)
      · intro w _
        simp [Fin.snoc_init_self]
    rw [hbij]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    let snoc4 : (Fin (m + 1) → Fin 4) → Fin 4 → (Fin (m + 2) → Fin 4) :=
      fun w c => Fin.snoc (α := fun _ => Fin 4) w c
    let term : (Fin (m + 1) → Fin 4) → Fin 4 → ℝ := fun w c =>
      if snoc4 w c ≠ (fun _ => 0) ∧ snoc4 w c ≠ (fun _ => 3)
      then x ^ b4ActCnt (m + 2) (snoc4 w c) else 0
    let w0 : Fin (m + 1) → Fin 4 := fun _ => 0
    let w3 : Fin (m + 1) → Fin 4 := fun _ => 3
    have hsplit_w : ∑ w : Fin (m + 1) → Fin 4, ∑ c : Fin 4, term w c =
        (∑ w ∈ nonconst m, ∑ c : Fin 4, term w c) +
        (∑ c : Fin 4, term w0 c) + (∑ c : Fin 4, term w3 c) := by
      have h03 : w0 ≠ w3 := by
        intro h; have := congrFun h 0; exact (by decide : (0 : Fin 4) ≠ 3) this
      have huniv : (Finset.univ : Finset (Fin (m + 1) → Fin 4)) =
          insert w3 (insert w0 (nonconst m)) := by
        ext w; simp only [nonconst, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, w0, w3]; tauto
      rw [huniv, Finset.sum_insert, Finset.sum_insert]
      · ring
      · simp [nonconst, w0]
      · simp [nonconst, w0, w3, h03.symm]
    change ∑ w : Fin (m + 1) → Fin 4, ∑ c : Fin 4, term w c ≤ _
    rw [hsplit_w]
    have hconst_act0 : b4ActCnt (m + 1) w0 = 0 := by simp [b4ActCnt, b4Active, w0]
    have hconst_act3 : b4ActCnt (m + 1) w3 = 0 := by simp [b4ActCnt, b4Active, w3]
    have hterm0 : (∑ c : Fin 4, term w0 c) = 3 * x := by
      rw [Fin.sum_univ_four]
      have hc0 : snoc4 w0 0 = (fun _ => 0) := by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp [snoc4, w0]
      have hc1 : snoc4 w0 1 ≠ (fun _ => 0) ∧ snoc4 w0 1 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc2 : snoc4 w0 2 ≠ (fun _ => 0) ∧ snoc4 w0 2 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc3 : snoc4 w0 3 ≠ (fun _ => 0) ∧ snoc4 w0 3 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h 0
          change snoc4 w0 3 (0 : Fin (m + 1)).castSucc = (3 : Fin 4) at this
          rw [show snoc4 w0 3 (0 : Fin (m + 1)).castSucc = w0 0 from
            Fin.snoc_castSucc (α := fun _ => Fin 4) 3 w0 0] at this
          exact (by decide : (0 : Fin 4) ≠ 3) this
      dsimp only [term]
      rw [if_neg (by tauto), if_pos hc1, if_pos hc2, if_pos hc3]
      simp [snoc4, hsnoc_act, hconst_act0, w0]; ring
    have hterm3 : (∑ c : Fin 4, term w3 c) = 3 * x := by
      rw [Fin.sum_univ_four]
      have hc3 : snoc4 w3 3 = (fun _ => 3) := by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp [snoc4, w3]
      have hc0 : snoc4 w3 0 ≠ (fun _ => 0) ∧ snoc4 w3 0 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h 0
          change snoc4 w3 0 (0 : Fin (m + 1)).castSucc = (0 : Fin 4) at this
          rw [show snoc4 w3 0 (0 : Fin (m + 1)).castSucc = w3 0 from
            Fin.snoc_castSucc (α := fun _ => Fin 4) 0 w3 0] at this
          exact (by decide : (3 : Fin 4) ≠ 0) this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc1 : snoc4 w3 1 ≠ (fun _ => 0) ∧ snoc4 w3 1 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc2 : snoc4 w3 2 ≠ (fun _ => 0) ∧ snoc4 w3 2 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      dsimp only [term]
      rw [if_pos hc0, if_pos hc1, if_pos hc2, if_neg (by tauto)]
      simp [snoc4, hsnoc_act, hconst_act3, w3]; ring
    have hmain_le : (∑ w ∈ nonconst m, ∑ c : Fin 4, term w c) ≤
        (1 + 4 * x) * ∑ w ∈ nonconst m, x ^ b4ActCnt (m + 1) w := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      have hle_sum : (∑ c : Fin 4, term w c) ≤ ∑ c : Fin 4, x ^ b4ActCnt (m + 2) (snoc4 w c) :=
        Finset.sum_le_sum (fun c _ => by
          dsimp only [term]; split_ifs
          · exact le_rfl
          · exact pow_nonneg hx _)
      refine hle_sum.trans ?_
      rw [Fin.sum_univ_four]
      simp only [snoc4, hsnoc_act]
      have hpow_nn : 0 ≤ x ^ b4ActCnt (m + 1) w := pow_nonneg hx _
      cases hlast : w (Fin.last m) using Fin.cases with
      | zero => simp [pow_succ]; nlinarith
      | succ d =>
        cases d using Fin.cases with
        | zero => simp [pow_succ]; nlinarith
        | succ d =>
          cases d using Fin.cases with
          | zero => simp [pow_succ]; nlinarith
          | succ d =>
            have hd0 : d = 0 := Fin.ext (by have := d.isLt; omega)
            subst hd0
            simp [pow_succ]; nlinarith
    linarith
  induction n, hn using Nat.le_induction with
  | base =>
    -- n = 1, so L = 2: 14 non-constant words, each with actCnt = 1!
    have hsum : ∑ w ∈ nonconst 1, x ^ b4ActCnt 2 w = 14 * x := by
      have heq_f : ∀ w ∈ nonconst 1, x ^ b4ActCnt 2 w = x := by
        intro w hw
        simp only [nonconst, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hact1 : b4ActCnt 2 w = 1 := by
          unfold b4ActCnt
          have hcard : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
          have hne : b4Active 2 w 0 := by
            unfold b4Active
            by_contra hcon; push Not at hcon
            have h0 : w 0 = 0 ∨ w 0 = 3 := by
              have h1ne : w 0 ≠ 1 := hcon.1
              have h2ne : w 0 ≠ 2 := hcon.2.1
              have hlt : (w 0).val < 4 := (w 0).isLt
              have hne1 : (w 0).val ≠ 1 := fun e => h1ne (Fin.ext e)
              have hne2 : (w 0).val ≠ 2 := fun e => h2ne (Fin.ext e)
              have hv : (w 0).val = 0 ∨ (w 0).val = 3 := by omega
              rcases hv with hv | hv
              · exact Or.inl (Fin.ext hv)
              · exact Or.inr (Fin.ext hv)
            have h1 : w 0 = w 1 := hcon.2.2
            rcases h0 with h0 | h0
            · apply hw.1; funext i; fin_cases i
              · exact h0
              · exact h1.symm.trans h0
            · apply hw.2; funext i; fin_cases i
              · exact h0
              · exact h1.symm.trans h0
          have : Finset.univ.filter (b4Active 2 w) = Finset.univ := by
            ext i; fin_cases i; simp [hne]
          rw [this, hcard]
        rw [hact1, pow_one]
      rw [Finset.sum_congr rfl heq_f, Finset.sum_const, nsmul_eq_mul]
      have hcard : (nonconst 1).card = 14 := by
        have htot : Fintype.card (Fin 2 → Fin 4) = 16 := by simp
        have h03 : (fun _ : Fin 2 => (0 : Fin 4)) ≠ (fun _ => 3) := by
          intro h; have := congrFun h 0; exact (by decide : (0 : Fin 4) ≠ 3) this
        have hcompl : (Finset.univ : Finset (Fin 2 → Fin 4)) =
            insert (fun _ => 3) (insert (fun _ => 0) (nonconst 1)) := by
          ext w; simp only [nonconst, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and]; tauto
        have hc : (Finset.univ : Finset (Fin 2 → Fin 4)).card = (nonconst 1).card + 2 := by
          rw [hcompl, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
          · simp [nonconst]
          · simp [nonconst, h03.symm]
        simp only [Finset.card_univ, htot] at hc
        omega
      rw [hcard]; norm_num
    change ∑ w ∈ nonconst 1, x ^ b4ActCnt 2 w ≤ _
    rw [hsum]; ring_nf; linarith
  | succ m hm ih =>
    have hstep := hrec m hm
    have hfactor : 0 ≤ 1 + 4 * x := by linarith
    have h1 := mul_le_mul_of_nonneg_left ih hfactor
    have hpow : (1 + 4 * x) * (1 + 4 * x) ^ m = (1 + 4 * x) ^ (m + 1) := by
      rw [pow_succ']
    change ∑ w ∈ nonconst (m + 1), x ^ b4ActCnt (m + 2) w ≤ _
    nlinarith

/-- Explicit `O(log d * log log d)` length for the uniform base-4 subset-sum theorem. -/
private def tBound (d : ℕ) : ℕ :=
  let L := Nat.log 4 d + 2
  L * (70 * (Nat.log 2 L + 1) + 420)

private lemma tBound_mono : Monotone tBound := by
  intro a b hab
  dsimp only [tBound]
  have hL : Nat.log 4 a + 2 ≤ Nat.log 4 b + 2 :=
    Nat.add_le_add_right (Nat.log_mono_right hab) 2
  have hlog2 : Nat.log 2 (Nat.log 4 a + 2) ≤ Nat.log 2 (Nat.log 4 b + 2) :=
    Nat.log_mono_right hL
  exact Nat.mul_le_mul hL (by omega)

/-- **Uniform Base-4 Subset-Sum Theorem**: for every odd `d ≥ 3` and every residue `r`,
there is a subset `s ⊆ Finset.range (tBound d)` whose sum of powers of 4 is congruent
to `r` modulo `d`. -/
private theorem base_four_subset_sum {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) (r : ℕ) :
    ∃ s ∈ (Finset.range (tBound d)).powerset, (∑ j ∈ s, 4 ^ j) % d = r % d := by
  classical
  have hd_pos : 0 < d := by omega
  let L := Nat.log 4 d + 2
  let K := 70 * (Nat.log 2 L + 1) + 420
  have hL_ge2 : 2 ≤ L := by dsimp [L]; omega
  have hd_lt_4L : d < 4 ^ L := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 4) d
    exact this.trans (Nat.pow_lt_pow_right (by decide : 1 < 4) (by dsimp [L]; omega))
  have hK_pos : 0 < K := by dsimp [K]; omega
  have ht_eq : tBound d = K * L := by dsimp [tBound, L, K]; ring
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hζ_d : ζ ^ d = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hd_ne]
    rw [this, Complex.exp_two_pi_mul_I]
  have horth : ∀ a : ℤ, ∑ ξ ∈ Finset.range d, ζ ^ ((ξ : ℤ) * a) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
    intro a
    by_cases hdiv : (d : ℤ) ∣ a
    · rw [if_pos hdiv]
      obtain ⟨q, rfl⟩ := hdiv
      have h1 : ∀ ξ : ℕ, ζ ^ ((ξ : ℤ) * ((d : ℤ) * q)) = 1 := by
        intro ξ
        rw [show (ξ : ℤ) * ((d : ℤ) * q) = (d : ℤ) * ((ξ : ℤ) * q) by ring,
          zpow_mul, zpow_natCast, hζ_d, one_zpow]
      simp [h1]
    · rw [if_neg hdiv]
      have hne1 : ζ ^ a ≠ 1 := by
        intro heq
        dsimp only [ζ] at heq
        rw [← Complex.exp_int_mul] at heq
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
        have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h1 : (a : ℂ) = (d : ℂ) * (k : ℂ) := by
          field_simp [hd_ne] at hk
          exact_mod_cast hk
        have h2 : a = (d : ℤ) * k := by exact_mod_cast h1
        exact hdiv ⟨k, h2⟩
      have hsum : ∑ ξ ∈ Finset.range d, ζ ^ ((ξ : ℤ) * a) =
          ∑ ξ ∈ Finset.range d, (ζ ^ a) ^ ξ := by
        apply Finset.sum_congr rfl
        intro ξ _
        rw [mul_comm, zpow_mul, zpow_natCast]
      rw [hsum, geom_sum_eq hne1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hζ_d, one_zpow, sub_self, zero_div]
  let cnt : ℂ := ∑ s ∈ (Finset.range (tBound d)).powerset,
    if (∑ j ∈ s, 4 ^ j) % d = r % d then (1 : ℂ) else 0
  have hfourier : (d : ℂ) * cnt = ∑ ξ ∈ Finset.range d,
      ζ ^ (-((ξ : ℤ) * (r : ℤ))) * ∏ j ∈ Finset.range (tBound d), (1 + ζ ^ (ξ * 4 ^ j)) := by
    dsimp only [cnt]
    rw [Finset.mul_sum]
    have hterm : ∀ s : Finset ℕ,
        (d : ℂ) * (if (∑ j ∈ s, 4 ^ j) % d = r % d then (1 : ℂ) else 0) =
        ∑ ξ ∈ Finset.range d, ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
          ζ ^ ((ξ : ℤ) * ((∑ j ∈ s, 4 ^ j : ℕ) : ℤ)) := by
      intro s
      have hiff : (∑ j ∈ s, 4 ^ j) % d = r % d ↔
          (d : ℤ) ∣ (((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) - (r : ℤ)) := by
        constructor
        · intro h
          have hm : ((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] := by exact_mod_cast h
          exact Int.modEq_iff_dvd.mp hm.symm
        · intro h
          have hm : ((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] :=
            (Int.modEq_iff_dvd.mpr h).symm
          exact_mod_cast hm
      have hl : (d : ℂ) * (if (∑ j ∈ s, 4 ^ j) % d = r % d then (1 : ℂ) else 0) =
          if (d : ℤ) ∣ (((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) - (r : ℤ)) then (d : ℂ) else 0 := by
        by_cases h1 : (∑ j ∈ s, 4 ^ j) % d = r % d
        · rw [if_pos h1, if_pos (hiff.mp h1), mul_one]
        · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h)), mul_zero]
      rw [hl, ← horth (((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) - (r : ℤ))]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [mul_sub, sub_eq_add_neg, zpow_add₀ (Complex.exp_ne_zero _), mul_comm]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [← Finset.mul_sum]
    congr 1
    rw [show ∏ j ∈ Finset.range (tBound d), (1 + ζ ^ (ξ * 4 ^ j)) =
        ∏ j ∈ Finset.range (tBound d), (ζ ^ (ξ * 4 ^ j) + 1) from
        Finset.prod_congr rfl (fun _ _ => add_comm _ _), Finset.prod_add]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
    rw [← zpow_natCast]
    congr 1
    have hms : ∑ i ∈ s, ξ * 4 ^ i = ξ * ∑ i ∈ s, 4 ^ i := (Finset.mul_sum s _ ξ).symm
    exact_mod_cast hms.symm
  -- Bound the non-zero Fourier modes by AM-GM across K blocks of length L
  have hnorm_sum : ∑ ξ ∈ Finset.Ico 1 d,
      ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ < 1 := by
    have hmode : ∀ ξ : ℕ, ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ =
        ∏ b ∈ Finset.range K,
          ∏ j ∈ Finset.range L, |Real.cos (Real.pi * (((ξ * 4 ^ (b * L)) * 4 ^ j : ℕ) : ℝ) / d)| := by
      intro ξ
      rw [norm_prod]
      have hfactor : ∀ j : ℕ,
          ‖(1 + ζ ^ (ξ * 4 ^ j)) / 2‖ = |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)| := by
        intro j
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : ((ξ * 4 ^ j : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) =
            Complex.I * ((2 * Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, norm_one_add_exp_I_div_two]
        congr 1; congr 1; ring
      simp_rw [hfactor]
      rw [ht_eq]
      clear hfactor
      have hblk : ∀ m : ℕ,
          ∏ x ∈ Finset.range (m * L), |Real.cos (Real.pi * ((ξ * 4 ^ x : ℕ) : ℝ) / d)| =
          ∏ b ∈ Finset.range m,
            ∏ j ∈ Finset.range L, |Real.cos (Real.pi * (((ξ * 4 ^ (b * L)) * 4 ^ j : ℕ) : ℝ) / d)| := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, Finset.prod_range_add, Finset.prod_range_succ (n := m), ih]
          congr 1
          apply Finset.prod_congr rfl
          intro j _
          congr 4
          rw [pow_add]; ring
      exact hblk K
    let f : ℕ → ℝ := fun y =>
      ∏ j ∈ Finset.range L, |Real.cos (Real.pi * ((y * 4 ^ j : ℕ) : ℝ) / d)|
    have hf_nn : ∀ y : ℕ, 0 ≤ f y := fun y => Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hf_mod : ∀ y : ℕ, f (y % d) = f y := by
      intro y
      apply Finset.prod_congr rfl
      intro j _
      have hy := (Nat.div_add_mod y d).symm
      have heq : ((y * 4 ^ j : ℕ) : ℝ) / d =
          (((y / d) * 4 ^ j : ℕ) : ℝ) + (((y % d) * 4 ^ j : ℕ) : ℝ) / d := by
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        field_simp [hd_ne]
        exact_mod_cast (by linarith [congrArg (· * 4 ^ j) hy] :
          y * 4 ^ j = d * (y / d * 4 ^ j) + y % d * 4 ^ j)
      rw [show Real.pi * ((y * 4 ^ j : ℕ) : ℝ) / d =
          Real.pi * (((y * 4 ^ j : ℕ) : ℝ) / d) by ring,
        heq, abs_cos_pi_div_add_nat]
      congr 1; congr 1; ring
    have hamgm : ∀ ξ : ℕ, ∏ b ∈ Finset.range K, f (ξ * 4 ^ (b * L)) ≤
        (1 / (K : ℝ)) * ∑ b ∈ Finset.range K, (f (ξ * 4 ^ (b * L))) ^ K := by
      intro ξ
      have hK_r : (0 : ℝ) < K := by exact_mod_cast hK_pos
      have h := Real.geom_mean_le_arith_mean_weighted (Finset.range K)
        (fun _ => (1 / (K : ℝ))) (fun b => (f (ξ * 4 ^ (b * L))) ^ K)
        (fun _ _ => by positivity)
        (by simp [hK_r.ne'])
        (fun b _ => pow_nonneg (hf_nn _) K)
      have hlhs : ∏ b ∈ Finset.range K, ((f (ξ * 4 ^ (b * L))) ^ K) ^ (1 / (K : ℝ)) =
          ∏ b ∈ Finset.range K, f (ξ * 4 ^ (b * L)) := by
        apply Finset.prod_congr rfl
        intro b _
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn _),
          mul_one_div_cancel hK_r.ne', Real.rpow_one]
      rw [hlhs, ← Finset.mul_sum] at h
      exact h
    have hsum1 : ∑ ξ ∈ Finset.Ico 1 d,
        ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ ≤
        ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K := by
      calc
        ∑ ξ ∈ Finset.Ico 1 d,
            ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖
          = ∑ ξ ∈ Finset.Ico 1 d, ∏ b ∈ Finset.range K, f (ξ * 4 ^ (b * L)) := by
              apply Finset.sum_congr rfl; intro ξ _; exact hmode ξ
        _ ≤ ∑ ξ ∈ Finset.Ico 1 d, (1 / (K : ℝ)) *
              ∑ b ∈ Finset.range K, (f (ξ * 4 ^ (b * L))) ^ K :=
              Finset.sum_le_sum (fun ξ _ => hamgm ξ)
        _ = (1 / (K : ℝ)) * ∑ b ∈ Finset.range K,
              ∑ ξ ∈ Finset.Ico 1 d, (f (ξ * 4 ^ (b * L))) ^ K := by
              rw [← Finset.mul_sum]
              refine congrArg ((1 / (K : ℝ)) * ·) ?_
              exact Finset.sum_comm
        _ = (1 / (K : ℝ)) * ∑ _b ∈ Finset.range K,
              ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K := by
              refine congrArg ((1 / (K : ℝ)) * ·) ?_
              apply Finset.sum_congr rfl
              intro b _
              have hcop : Nat.Coprime (4 ^ (b * L)) d := by
                have h2 : Nat.Coprime 2 d :=
                  Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨r, hr⟩ := hd_odd; omega)
                have h4 : Nat.Coprime 4 d := by
                  simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
                exact h4.pow_left _
              refine Finset.sum_nbij (fun ξ => (ξ * 4 ^ (b * L)) % d) ?_ ?_ ?_ ?_
              · intro ξ hξ
                simp only [Finset.mem_Ico] at hξ ⊢
                refine ⟨?_, Nat.mod_lt _ hd_pos⟩
                by_contra h0
                have hdvd : d ∣ ξ * 4 ^ (b * L) := Nat.dvd_of_mod_eq_zero (by omega)
                have hdvd' : d ∣ ξ := hcop.symm.dvd_of_dvd_mul_right hdvd
                have := Nat.le_of_dvd (by omega) hdvd'
                omega
              · intro ξ1 hξ1 ξ2 hξ2 heq
                simp only [Finset.coe_Ico, Set.mem_Ico] at hξ1 hξ2
                have hm : ξ1 * 4 ^ (b * L) ≡ ξ2 * 4 ^ (b * L) [MOD d] := heq
                have hm' : ξ1 ≡ ξ2 [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hm
                exact hm'.eq_of_lt_of_lt hξ1.2 hξ2.2
              · intro y hy
                simp only [Finset.coe_Ico, Set.mem_Ico, Set.mem_image] at hy ⊢
                let inv := Nat.gcdA (4 ^ (b * L)) d
                let x := (((y : ℤ) * inv) % (d : ℤ)).toNat
                have hx_lt : x < d := by
                  have hnn : 0 ≤ ((y : ℤ) * inv) % (d : ℤ) :=
                    Int.emod_nonneg _ (by exact_mod_cast hd_pos.ne')
                  have hlt : ((y : ℤ) * inv) % (d : ℤ) < (d : ℤ) :=
                    Int.emod_lt_of_pos _ (by exact_mod_cast hd_pos)
                  omega
                have hx_mod : (x * 4 ^ (b * L)) % d = y := by
                  have hbez : ((4 ^ (b * L) : ℕ) : ℤ) * inv + (d : ℤ) * Nat.gcdB (4 ^ (b * L)) d = 1 := by
                    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab (4 ^ (b * L)) d).symm
                  have h1 : (((x * 4 ^ (b * L) : ℕ) : ℤ)) ≡ (y : ℤ) [ZMOD (d : ℤ)] := by
                    have hnn : 0 ≤ ((y : ℤ) * inv) % (d : ℤ) :=
                      Int.emod_nonneg _ (by exact_mod_cast hd_pos.ne')
                    have hxc : (x : ℤ) = ((y : ℤ) * inv) % (d : ℤ) := Int.toNat_of_nonneg hnn
                    rw [Nat.cast_mul, hxc]
                    have hstep := Int.mod_modEq ((y : ℤ) * inv) (d : ℤ)
                    have hm := hstep.mul_right ((4 ^ (b * L) : ℕ) : ℤ)
                    refine hm.trans ?_
                    have hinv : (y : ℤ) * inv * ((4 ^ (b * L) : ℕ) : ℤ) =
                        (y : ℤ) - (d : ℤ) * ((y : ℤ) * Nat.gcdB (4 ^ (b * L)) d) := by
                      calc (y : ℤ) * inv * ((4 ^ (b * L) : ℕ) : ℤ)
                          = (y : ℤ) * (((4 ^ (b * L) : ℕ) : ℤ) * inv) := by ring
                        _ = (y : ℤ) * (1 - (d : ℤ) * Nat.gcdB (4 ^ (b * L)) d) := by
                            rw [show ((4 ^ (b * L) : ℕ) : ℤ) * inv =
                              1 - (d : ℤ) * Nat.gcdB (4 ^ (b * L)) d by linarith]
                        _ = (y : ℤ) - (d : ℤ) * ((y : ℤ) * Nat.gcdB (4 ^ (b * L)) d) := by ring
                    rw [hinv]
                    exact Int.modEq_iff_dvd.mpr ⟨(y : ℤ) * Nat.gcdB (4 ^ (b * L)) d, by ring⟩
                  have h2 : (x * 4 ^ (b * L)) % d = y % d := by
                    have := Int.ModEq.eq h1
                    exact_mod_cast this
                  rwa [Nat.mod_eq_of_lt hy.2] at h2
                have hx_pos : 1 ≤ x := by
                  by_contra h0
                  have : x = 0 := by omega
                  rw [this, zero_mul, Nat.zero_mod] at hx_mod
                  omega
                exact ⟨x, ⟨hx_pos, hx_lt⟩, hx_mod⟩
              · intro ξ _
                rw [hf_mod]
        _ = ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K := by
              have hK_r : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
              simp [hK_r]
    -- Bound each term by x ^ actCnt and sum over non-constant base-4 words
    let x : ℝ := (99 / 100 : ℝ) ^ K
    have hx_nn : 0 ≤ x := by positivity
    have hx_le : x ≤ 1 / (64 * (L : ℝ)) := by
      dsimp only [x, K]
      rw [pow_add, pow_mul]
      have h70 : ((99 / 100 : ℝ) ^ 70) ≤ 1 / 2 := by norm_num
      have h420 : ((99 / 100 : ℝ) ^ 420) ≤ 1 / 64 := by
        have : (420 : ℕ) = 70 * 6 := by decide
        rw [this, pow_mul]
        calc
          ((99 / 100 : ℝ) ^ 70) ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := by gcongr
          _ = 1 / 64 := by norm_num
      have hpow : ((99 / 100 : ℝ) ^ 70) ^ (Nat.log 2 L + 1) ≤ (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) := by
        gcongr
      have hL2 : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L) * 2 := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
        rw [pow_succ] at this
        exact_mod_cast this.le
      have hhalf : (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 1 / (L : ℝ) := by
        rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hL2' : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
        linarith
      calc
        ((99 / 100 : ℝ) ^ 70) ^ (Nat.log 2 L + 1) * (99 / 100 : ℝ) ^ 420
          ≤ (1 / (L : ℝ)) * (1 / 64) :=
              mul_le_mul (hpow.trans hhalf) h420 (by positivity) (by positivity)
        _ = 1 / (64 * (L : ℝ)) := by ring
    have hsum2 : ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K ≤
        ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
          w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w := by
      have hterm : ∀ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K ≤ x ^ b4ActCnt L (b4Word d L ξ) := by
        intro ξ _
        have h1 := blockProd_le_pow_actCnt (d := d) (L := L) (ξ := ξ) hd_pos
        calc
          (f ξ) ^ K ≤ ((99 / 100 : ℝ) ^ b4ActCnt L (b4Word d L ξ)) ^ K :=
              pow_le_pow_left₀ (hf_nn ξ) h1 K
          _ = x ^ b4ActCnt L (b4Word d L ξ) := by
              dsimp only [x]; rw [← pow_mul, ← pow_mul, mul_comm]
      calc
        ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K
          ≤ ∑ ξ ∈ Finset.Ico 1 d, x ^ b4ActCnt L (b4Word d L ξ) := Finset.sum_le_sum hterm
        _ = ∑ w ∈ (Finset.Ico 1 d).image (b4Word d L), x ^ b4ActCnt L w := by
            rw [Finset.sum_image (b4Word_inj hd_pos hd_lt_4L)]
        _ ≤ ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
              w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hx_nn _)
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨ξ, hξ, rfl⟩
            simp only [Finset.mem_Ico] at hξ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨b4Word_ne_const_zero hd_pos hd_lt_4L hξ.1 hξ.2,
                   b4Word_ne_const_three hd_pos hd_lt_4L hξ.2⟩
    have hsum3 : ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
        w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w < 1 := by
      have hwb := word_weight_sum_bound (L - 1) (by omega) x hx_nn
      rw [show L - 1 + 1 = L by omega] at hwb
      have hexp1 : (1 + 4 * x) ^ (L - 1) ≤ Real.exp (1 / 16) := by
        calc
          (1 + 4 * x) ^ (L - 1) ≤ (Real.exp (4 * x)) ^ (L - 1) :=
              pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (4 * x)) (L - 1)
          _ = Real.exp ((L - 1 : ℕ) * (4 * x)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (1 / 16) := by
              apply Real.exp_le_exp.mpr
              have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
              have hLm : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
              calc
                ((L - 1 : ℕ) : ℝ) * (4 * x) ≤ (L : ℝ) * (4 * (1 / (64 * (L : ℝ)))) :=
                    mul_le_mul hLm (mul_le_mul_of_nonneg_left hx_le (by norm_num))
                      (by positivity) hL_pos.le
                _ = 1 / 16 := by field_simp [hL_pos.ne']; norm_num
      have hexp2 : Real.exp (1 / 16) < 9 / 8 := by
        have h16 : (Real.exp (1 / 16)) ^ 16 < (9 / 8 : ℝ) ^ 16 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact Real.exp_one_lt_d9.trans (by norm_num)
        by_contra hcon
        push Not at hcon
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 9 / 8) hcon 16
        linarith
      calc
        ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
            w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w
          ≤ (7 / 2 : ℝ) * ((1 + 4 * x) ^ (L - 1) - 1) := hwb
        _ ≤ (7 / 2 : ℝ) * (Real.exp (1 / 16) - 1) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hexp1 1) (by norm_num)
        _ < (7 / 2 : ℝ) * (9 / 8 - 1) :=
            mul_lt_mul_of_pos_left (sub_lt_sub_right hexp2 1) (by norm_num)
        _ < 1 := by norm_num
    exact (hsum1.trans hsum2).trans_lt hsum3
  -- Conclude cnt ≠ 0 from the real part of hfourier / 2^(tBound d)
  have hcnt_pos : 0 < cnt.re := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ tBound d := by positivity
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hdiv : ((d : ℂ) * cnt) / ((2 : ℂ) ^ tBound d) =
        1 + ∑ ξ ∈ Finset.Ico 1 d,
          ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
            ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2) := by
      rw [hfourier, Finset.sum_div]
      have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
        ext ξ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      · simp only [Nat.cast_zero, zero_mul, neg_zero, zpow_zero, one_mul, pow_zero,
          Finset.prod_const, Finset.card_range]
        rw [show (1 + 1 : ℂ) = 2 by norm_num, div_self (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]
      · apply Finset.sum_congr rfl
        intro ξ _
        rw [mul_div_assoc]
        congr 1
        have h2p : (2 : ℂ) ^ tBound d = ∏ _j ∈ Finset.range (tBound d), (2 : ℂ) := by
          simp [Finset.prod_const]
        rw [h2p, ← Finset.prod_div_distrib]
    have hre_eq : (d : ℝ) * cnt.re / (2 : ℝ) ^ tBound d =
        1 + (∑ ξ ∈ Finset.Ico 1 d,
          ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
            ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)).re := by
      have := congrArg Complex.re hdiv
      have hl : (((d : ℂ) * cnt) / ((2 : ℂ) ^ tBound d)).re =
          (d : ℝ) * cnt.re / (2 : ℝ) ^ tBound d := by
        rw [show ((2 : ℂ) ^ tBound d) = (((2 : ℝ) ^ tBound d : ℝ) : ℂ) by push_cast; rfl,
          Complex.div_ofReal_re]
        congr 1
        rw [show (d : ℂ) = ((d : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      rw [hl] at this
      simpa using this
    have hbound_re : |(∑ ξ ∈ Finset.Ico 1 d,
        ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
          ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)).re| < 1 := by
      calc
        |(∑ ξ ∈ Finset.Ico 1 d,
            ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
              ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)).re| ≤
            ‖∑ ξ ∈ Finset.Ico 1 d,
            ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
              ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ∑ ξ ∈ Finset.Ico 1 d,
            ‖ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
              ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ :=
            norm_sum_le _ _
        _ = ∑ ξ ∈ Finset.Ico 1 d,
            ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ := by
            apply Finset.sum_congr rfl
            intro ξ _
            have hζn : ‖ζ‖ = 1 := by
              dsimp only [ζ]
              have : 2 * (Real.pi : ℂ) * Complex.I / (d : ℂ) =
                  ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_zpow, hζn, one_zpow, one_mul]
        _ < 1 := hnorm_sum
    have hpos_div : 0 < (d : ℝ) * cnt.re / (2 : ℝ) ^ tBound d := by
      have := (abs_lt.mp hbound_re).1; linarith
    have hprod_pos : 0 < (d : ℝ) * cnt.re := (div_pos_iff_of_pos_right h2pos).mp hpos_div
    exact (mul_pos_iff_of_pos_left hd_r).mp hprod_pos
  by_contra hnone
  push Not at hnone
  have hzero : cnt = 0 := by
    dsimp only [cnt]
    exact Finset.sum_eq_zero (fun s hs => if_neg (hnone s hs))
  rw [hzero] at hcnt_pos
  simp at hcnt_pos

/-- Explicit step upper bound from the base-4 subset-sum theorem: for every `n ≥ 4`,
`a n ≤ 16 * n^2 * 4^(tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))))`. -/
private theorem step_upper_of_subset_sum {n : ℕ} (hn : 4 ≤ n) :
    a n ≤ 16 * n ^ 2 * 4 ^ tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))) := by
  let d := oddPart (a (n - 2)) * oddPart (a (n - 1))
  have hd_odd : Odd d := (oddPart_odd (a_pos (by omega))).mul (oddPart_odd (a_pos (by omega)))
  have hd_pos : 0 < d := Nat.mul_pos (oddPart_pos (a_pos (by omega))) (oddPart_pos (a_pos (by omega)))
  by_cases hd1 : d = 1
  · -- If d = 1, the first n odd fibbinary numbers below 4^(Nat.log 2 n + 2) suffice.
    let L := Nat.log 2 n + 2
    have hcard_ge : n ≤ 2 ^ (L - 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
      rw [hsub]; omega
    let cand : Finset ℕ := ((Finset.range (L - 1)).powerset).image
      (fun s => 1 + ∑ j ∈ s, 4 ^ (j + 1))
    have hcand_card : cand.card = 2 ^ (L - 1) := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro s1 hs1 s2 hs2 heq
        have heq' : ∑ j ∈ s1, 4 ^ (j + 1) = ∑ j ∈ s2, 4 ^ (j + 1) := by
          dsimp only at heq; omega
        -- Uniqueness of binary/base-4 expansion with digits in {0, 1}
        have huniq : ∀ m : ℕ, ∀ a b : Finset ℕ, (∀ j ∈ a, j < m) → (∀ j ∈ b, j < m) →
            ∑ j ∈ a, 4 ^ j = ∑ j ∈ b, 4 ^ j → a = b := by
          intro m
          induction m with
          | zero =>
            intro a b ha hb _
            have ea : a = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := ha j hj; omega)
            have eb : b = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := hb j hj; omega)
            rw [ea, eb]
          | succ m ih =>
            intro a b ha hb hs
            have hbound : ∀ s : Finset ℕ, (∀ j ∈ s, j < m) → ∑ j ∈ s, 4 ^ j < 4 ^ m := by
              intro s hsm
              calc
                ∑ j ∈ s, 4 ^ j ≤ ∑ j ∈ Finset.range m, 4 ^ j :=
                  Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.mpr (hsm j hj))
                _ < 4 ^ m := by have := repunit_mul_eq m; omega
            have hm_iff : m ∈ a ↔ m ∈ b := by
              constructor <;> intro hm
              · by_contra hnb
                have hb' : ∑ j ∈ b, 4 ^ j < 4 ^ m := hbound b (fun j hj => by
                  have := hb j hj; have : j ≠ m := fun h => hnb (h ▸ hj); omega)
                have ha' : 4 ^ m ≤ ∑ j ∈ a, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
              · by_contra hna
                have ha' : ∑ j ∈ a, 4 ^ j < 4 ^ m := hbound a (fun j hj => by
                  have := ha j hj; have : j ≠ m := fun h => hna (h ▸ hj); omega)
                have hb' : 4 ^ m ≤ ∑ j ∈ b, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
            have her : ∑ j ∈ a.erase m, 4 ^ j = ∑ j ∈ b.erase m, 4 ^ j := by
              by_cases hm : m ∈ a
              · have hmb := hm_iff.mp hm
                have hae := Finset.add_sum_erase a (fun j => 4 ^ j) hm
                have hbe := Finset.add_sum_erase b (fun j => 4 ^ j) hmb
                omega
              · have hmb : m ∉ b := fun h => hm (hm_iff.mpr h)
                rwa [Finset.erase_eq_of_notMem hm, Finset.erase_eq_of_notMem hmb]
            have hea : a.erase m = b.erase m := ih (a.erase m) (b.erase m)
              (fun j hj => by have := ha j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              (fun j hj => by have := hb j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              her
            ext j
            by_cases hjm : j = m
            · subst hjm; exact hm_iff
            · have := congrArg (j ∈ ·) hea; simpa [hjm] using this
        have h4 : ∑ j ∈ s1, 4 ^ j = ∑ j ∈ s2, 4 ^ j := by
          have h1 : ∑ j ∈ s1, 4 ^ (j + 1) = 4 * ∑ j ∈ s1, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          have h2 : ∑ j ∈ s2, 4 ^ (j + 1) = 4 * ∑ j ∈ s2, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          omega
        exact huniq (L - 1) s1 s2
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs1 hj))
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs2 hj)) h4
    have hprev_card : (terms (n - 4)).toFinset.card ≤ n - 1 := by
      calc
        (terms (n - 4)).toFinset.card ≤ (terms (n - 4)).length := List.toFinset_card_le _
        _ = n - 1 := by rw [length_terms]; omega
    obtain ⟨m, hm_cand, hm_free⟩ : ∃ m ∈ cand, m ∉ terms (n - 4) := by
      by_contra hcon; push Not at hcon
      have hsub : cand ⊆ (terms (n - 4)).toFinset :=
        fun m hm => List.mem_toFinset.mpr (hcon m hm)
      have := Finset.card_le_card hsub
      omega
    rcases Finset.mem_image.mp hm_cand with ⟨s, hs, rfl⟩
    have hm_fib : IsFibbinary (1 + ∑ j ∈ s, 4 ^ (j + 1)) := by
      have : 1 + ∑ j ∈ s, 4 ^ (j + 1) = ∑ j ∈ insert 0 (s.image (· + 1)), 4 ^ j := by
        rw [Finset.sum_insert (by simp), pow_zero,
          Finset.sum_image (fun a _ b _ h => by omega)]
      rw [this]
      exact subset_sum_four_fibbinary _
    have hm_compat : IsFibbinary ((1 + ∑ j ∈ s, 4 ^ (j + 1)) *
        (terms (n - 4)).getLastD 0 * (terms (n - 4)).dropLast.getLastD 0) := by
      rw [terms_getLastD, terms_dropLast_getLastD,
        show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega]
      rw [fibbinary_triple_oddPart_iff (by omega) (a_pos (by omega)) (a_pos (by omega))]
      have hmul_d : oddPart (1 + ∑ j ∈ s, 4 ^ (j + 1)) * oddPart (a (n - 1)) *
          oddPart (a (n - 2)) = 1 + ∑ j ∈ s, 4 ^ (j + 1) := by
        have hodd_m : Odd (1 + ∑ j ∈ s, 4 ^ (j + 1)) := by
          have : 2 ∣ ∑ j ∈ s, 4 ^ (j + 1) :=
            Finset.dvd_sum (fun j _ => by rw [pow_succ]; exact ⟨2 * 4 ^ j, by ring⟩)
          rw [Nat.odd_iff]; omega
        rw [oddPart_of_odd hodd_m, mul_assoc, mul_comm (oddPart (a (n - 1))),
          show oddPart (a (n - 2)) * oddPart (a (n - 1)) = d from rfl, hd1, mul_one]
      rwa [hmul_d]
    have hle_m : a n ≤ 1 + ∑ j ∈ s, 4 ^ (j + 1) := by
      rw [a_eq_next hn]
      exact Nat.sInf_le ⟨by omega, hm_free, hm_compat⟩
    have hm_lt : 1 + ∑ j ∈ s, 4 ^ (j + 1) ≤ 4 ^ L := by
      have hsub : 1 + ∑ j ∈ s, 4 ^ (j + 1) ≤ ∑ j ∈ Finset.range L, 4 ^ j := by
        have heq : 1 + ∑ j ∈ s, 4 ^ (j + 1) = ∑ j ∈ insert 0 (s.image (· + 1)), 4 ^ j := by
          rw [Finset.sum_insert (by simp), pow_zero,
            Finset.sum_image (fun a _ b _ h => by omega)]
        rw [heq]
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_range.mpr (by dsimp [L]; omega)
        · rcases Finset.mem_image.mp hj' with ⟨k, hk, rfl⟩
          have := Finset.mem_range.mp (Finset.mem_powerset.mp hs hk)
          exact Finset.mem_range.mpr (by omega)
      have := repunit_mul_eq L
      omega
    have h4L_le : 4 ^ L ≤ 16 * n ^ 2 := by
      have h2L : 2 ^ (L - 1) ≤ 2 * n := by
        have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
        rw [hsub, pow_succ]
        have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        omega
      have hsq : 4 ^ (L - 1) ≤ 4 * n ^ 2 := by
        calc
          4 ^ (L - 1) = (2 ^ (L - 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
          _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2L 2
          _ = 4 * n ^ 2 := by ring
      have : 4 ^ L = 4 * 4 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 from (Nat.sub_add_cancel (by dsimp [L]; omega : 1 ≤ L)).symm, pow_succ]
        ring
      omega
    calc
      a n ≤ 16 * n ^ 2 := hle_m.trans (hm_lt.trans h4L_le)
      _ ≤ 16 * n ^ 2 * 4 ^ tBound d := Nat.le_mul_of_pos_right _ (by positivity)
  · have hd3 : 3 ≤ d := by obtain ⟨r, hr⟩ := hd_odd; omega
    let L := Nat.log 2 n + 2
    have hL_ge : n ≤ 2 ^ (L - 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
      rw [hsub]; omega
    let T := tBound d
    have hchoose : ∀ s ∈ (Finset.range (L - 1)).powerset,
        ∃ t ∈ (Finset.range T).powerset,
          ((1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ t, 4 ^ j) % d = 0 := by
      intro s _
      let low := 1 + ∑ j ∈ s, 4 ^ (j + 1)
      have hcop : Nat.Coprime (4 ^ L) d := by
        have h2 : Nat.Coprime 2 d :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨r, hr⟩ := hd_odd; omega)
        have h4 : Nat.Coprime 4 d := by
          simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
        exact h4.pow_left L
      let inv := Nat.gcdA (4 ^ L) d
      let target := ((-((low : ℤ) * inv)) % (d : ℤ)).toNat
      obtain ⟨t, ht_mem, ht_mod⟩ := base_four_subset_sum hd_odd hd3 target
      refine ⟨t, ht_mem, ?_⟩
      have hbez : ((4 ^ L : ℕ) : ℤ) * inv + (d : ℤ) * Nat.gcdB (4 ^ L) d = 1 := by
        simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab (4 ^ L) d).symm
      have hnn : 0 ≤ (-((low : ℤ) * inv)) % (d : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast hd_pos.ne')
      have htc : (target : ℤ) = (-((low : ℤ) * inv)) % (d : ℤ) := Int.toNat_of_nonneg hnn
      have hsum_z : ((∑ j ∈ t, 4 ^ j : ℕ) : ℤ) ≡ -((low : ℤ) * inv) [ZMOD (d : ℤ)] := by
        have h1 : ((∑ j ∈ t, 4 ^ j : ℕ) : ℤ) ≡ (target : ℤ) [ZMOD (d : ℤ)] := by
          exact_mod_cast ht_mod
        exact h1.trans (htc ▸ Int.mod_modEq _ _)
      have hmul_z := hsum_z.mul_left ((4 ^ L : ℕ) : ℤ)
      have hadd_z : ((low + 4 ^ L * ∑ j ∈ t, 4 ^ j : ℕ) : ℤ) ≡ 0 [ZMOD (d : ℤ)] := by
        rw [Nat.cast_add, Nat.cast_mul]
        refine (hmul_z.add_left (low : ℤ)).trans ?_
        have hcancel : (low : ℤ) + ((4 ^ L : ℕ) : ℤ) * -((low : ℤ) * inv) =
            (d : ℤ) * ((low : ℤ) * Nat.gcdB (4 ^ L) d) := by
          calc (low : ℤ) + ((4 ^ L : ℕ) : ℤ) * -((low : ℤ) * inv)
              = (low : ℤ) * (1 - ((4 ^ L : ℕ) : ℤ) * inv) := by ring
            _ = (low : ℤ) * ((d : ℤ) * Nat.gcdB (4 ^ L) d) := by
                rw [show 1 - ((4 ^ L : ℕ) : ℤ) * inv = (d : ℤ) * Nat.gcdB (4 ^ L) d by linarith]
            _ = (d : ℤ) * ((low : ℤ) * Nat.gcdB (4 ^ L) d) := by ring
        rw [hcancel]
        exact Int.modEq_iff_dvd.mpr ⟨-((low : ℤ) * Nat.gcdB (4 ^ L) d), by ring⟩
      have h0 : ((low + 4 ^ L * ∑ j ∈ t, 4 ^ j) % d : ℕ) = 0 := by
        have := Int.ModEq.eq hadd_z
        exact_mod_cast this
      exact h0
    choose tf htf_mem htf_div using hchoose
    let mkX : Finset ℕ → ℕ := fun s =>
      if hs : s ∈ (Finset.range (L - 1)).powerset then
        (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j
      else 0
    let cand : Finset ℕ := (Finset.range (L - 1)).powerset.image (fun s => mkX s / d)
    have hlow_lt : ∀ s ∈ (Finset.range (L - 1)).powerset, 1 + ∑ j ∈ s, 4 ^ (j + 1) < 4 ^ L := by
      intro s hs
      have hsub : 1 + ∑ j ∈ s, 4 ^ (j + 1) ≤ ∑ j ∈ Finset.range L, 4 ^ j := by
        have heq : 1 + ∑ j ∈ s, 4 ^ (j + 1) = ∑ j ∈ insert 0 (s.image (· + 1)), 4 ^ j := by
          rw [Finset.sum_insert (by simp), pow_zero,
            Finset.sum_image (fun a _ b _ h => by omega)]
        rw [heq]
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_range.mpr (by dsimp [L]; omega)
        · rcases Finset.mem_image.mp hj' with ⟨k, hk, rfl⟩
          have := Finset.mem_range.mp (Finset.mem_powerset.mp hs hk)
          exact Finset.mem_range.mpr (by omega)
      have := repunit_mul_eq L
      omega
    have hcand_card : cand.card = 2 ^ (L - 1) := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro s1 hs1 s2 hs2 heq
        have hs1' : s1 ∈ (Finset.range (L - 1)).powerset := Finset.mem_coe.mp hs1
        have hs2' : s2 ∈ (Finset.range (L - 1)).powerset := Finset.mem_coe.mp hs2
        have hd1' : d ∣ mkX s1 := by
          dsimp only [mkX]; rw [dif_pos hs1']; exact Nat.dvd_of_mod_eq_zero (htf_div s1 hs1')
        have hd2' : d ∣ mkX s2 := by
          dsimp only [mkX]; rw [dif_pos hs2']; exact Nat.dvd_of_mod_eq_zero (htf_div s2 hs2')
        have hdiv_eq : mkX s1 / d = mkX s2 / d := heq
        have hxeq : mkX s1 = mkX s2 := by
          calc
            mkX s1 = d * (mkX s1 / d) := (Nat.mul_div_cancel' hd1').symm
            _ = d * (mkX s2 / d) := by rw [hdiv_eq]
            _ = mkX s2 := Nat.mul_div_cancel' hd2'
        dsimp only [mkX] at hxeq
        rw [dif_pos hs1', dif_pos hs2'] at hxeq
        have hmod := congrArg (· % 4 ^ L) hxeq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hlow_lt s1 hs1), Nat.mod_eq_of_lt (hlow_lt s2 hs2)] at hmod
        have h4 : ∑ j ∈ s1, 4 ^ j = ∑ j ∈ s2, 4 ^ j := by
          have h1 : ∑ j ∈ s1, 4 ^ (j + 1) = 4 * ∑ j ∈ s1, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          have h2 : ∑ j ∈ s2, 4 ^ (j + 1) = 4 * ∑ j ∈ s2, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          omega
        have huniq : ∀ m : ℕ, ∀ a b : Finset ℕ, (∀ j ∈ a, j < m) → (∀ j ∈ b, j < m) →
            ∑ j ∈ a, 4 ^ j = ∑ j ∈ b, 4 ^ j → a = b := by
          intro m
          induction m with
          | zero =>
            intro a b ha hb _
            have ea : a = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := ha j hj; omega)
            have eb : b = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := hb j hj; omega)
            rw [ea, eb]
          | succ m ih =>
            intro a b ha hb hs
            have hbound : ∀ s : Finset ℕ, (∀ j ∈ s, j < m) → ∑ j ∈ s, 4 ^ j < 4 ^ m := by
              intro s hsm
              calc
                ∑ j ∈ s, 4 ^ j ≤ ∑ j ∈ Finset.range m, 4 ^ j :=
                  Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.mpr (hsm j hj))
                _ < 4 ^ m := by have := repunit_mul_eq m; omega
            have hm_iff : m ∈ a ↔ m ∈ b := by
              constructor <;> intro hm
              · by_contra hnb
                have hb' := hbound b (fun j hj => by
                  have := hb j hj; have : j ≠ m := fun h => hnb (h ▸ hj); omega)
                have ha' : 4 ^ m ≤ ∑ j ∈ a, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
              · by_contra hna
                have ha' := hbound a (fun j hj => by
                  have := ha j hj; have : j ≠ m := fun h => hna (h ▸ hj); omega)
                have hb' : 4 ^ m ≤ ∑ j ∈ b, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
            have her : ∑ j ∈ a.erase m, 4 ^ j = ∑ j ∈ b.erase m, 4 ^ j := by
              by_cases hm : m ∈ a
              · have hmb := hm_iff.mp hm
                have hae := Finset.add_sum_erase a (fun j => 4 ^ j) hm
                have hbe := Finset.add_sum_erase b (fun j => 4 ^ j) hmb
                omega
              · have hmb : m ∉ b := fun h => hm (hm_iff.mpr h)
                rwa [Finset.erase_eq_of_notMem hm, Finset.erase_eq_of_notMem hmb]
            have hea : a.erase m = b.erase m := ih (a.erase m) (b.erase m)
              (fun j hj => by have := ha j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              (fun j hj => by have := hb j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              her
            ext j
            by_cases hjm : j = m
            · subst hjm; exact hm_iff
            · have := congrArg (j ∈ ·) hea; simpa [hjm] using this
        exact huniq (L - 1) s1 s2
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs1 hj))
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs2 hj)) h4
    have hprev_card : (terms (n - 4)).toFinset.card ≤ n - 1 := by
      calc
        (terms (n - 4)).toFinset.card ≤ (terms (n - 4)).length := List.toFinset_card_le _
        _ = n - 1 := by rw [length_terms]; omega
    obtain ⟨m, hm_cand, hm_free⟩ : ∃ m ∈ cand, m ∉ terms (n - 4) := by
      by_contra hcon; push Not at hcon
      have hsub : cand ⊆ (terms (n - 4)).toFinset :=
        fun m hm => List.mem_toFinset.mpr (hcon m hm)
      have := Finset.card_le_card hsub
      omega
    rcases Finset.mem_image.mp hm_cand with ⟨s, hs, rfl⟩
    have hd_x : d ∣ mkX s := by
      dsimp only [mkX]; rw [dif_pos hs]; exact Nat.dvd_of_mod_eq_zero (htf_div s hs)
    have hx_eq : (mkX s / d) * d = mkX s := by
      rw [mul_comm]; exact Nat.mul_div_cancel' hd_x
    have hx_pos : 0 < mkX s := by
      dsimp only [mkX]; rw [dif_pos hs]; omega
    have hm_pos : 0 < mkX s / d := by
      by_contra h0
      have hzero : mkX s / d = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero, zero_mul] at hx_eq; omega
    have hx_odd : Odd (mkX s) := by
      dsimp only [mkX]; rw [dif_pos hs]
      have h1 : 2 ∣ ∑ j ∈ s, 4 ^ (j + 1) :=
        Finset.dvd_sum (fun j _ => by rw [pow_succ]; exact ⟨2 * 4 ^ j, by ring⟩)
      have h2 : 2 ∣ 4 ^ L := by
        have : L ≥ 1 := by dsimp [L]; omega
        rw [show L = (L - 1) + 1 by omega, pow_succ]
        exact ⟨2 * 4 ^ (L - 1), by ring⟩
      have h3 : 2 ∣ 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j := dvd_mul_of_dvd_left h2 _
      rw [Nat.odd_iff]; omega
    have hm_odd : Odd (mkX s / d) := by
      rw [← hx_eq] at hx_odd
      exact Nat.odd_mul.mp hx_odd |>.1
    have hx_fib : IsFibbinary (mkX s) := by
      dsimp only [mkX]; rw [dif_pos hs]
      let Sset : Finset ℕ := insert 0 (s.image (· + 1)) ∪ (tf s hs).image (· + L)
      have hdisj : Disjoint (insert 0 (s.image (· + 1))) ((tf s hs).image (· + L)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rcases Finset.mem_image.mp hj2 with ⟨k, _, rfl⟩
        rcases Finset.mem_insert.mp hj1 with h0 | hj1'
        · dsimp [L] at h0; omega
        · rcases Finset.mem_image.mp hj1' with ⟨k', hk', heq⟩
          have := Finset.mem_range.mp (Finset.mem_powerset.mp hs hk')
          omega
      have heq_sum : (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j =
          ∑ j ∈ Sset, 4 ^ j := by
        dsimp only [Sset]
        rw [Finset.sum_union hdisj, Finset.sum_insert (by simp), pow_zero,
          Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]; ring
      rw [heq_sum]
      exact subset_sum_four_fibbinary Sset
    have hm_compat : IsFibbinary ((mkX s / d) *
        (terms (n - 4)).getLastD 0 * (terms (n - 4)).dropLast.getLastD 0) := by
      rw [terms_getLastD, terms_dropLast_getLastD,
        show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega]
      rw [fibbinary_triple_oddPart_iff hm_pos (a_pos (by omega)) (a_pos (by omega)),
        oddPart_of_odd hm_odd, mul_assoc, mul_comm (oddPart (a (n - 1))),
        show oddPart (a (n - 2)) * oddPart (a (n - 1)) = d from rfl, hx_eq]
      exact hx_fib
    have hle_m : a n ≤ mkX s / d := by
      rw [a_eq_next hn]
      exact Nat.sInf_le ⟨hm_pos, hm_free, hm_compat⟩
    have hx_le : mkX s ≤ 4 ^ (L + T) := by
      dsimp only [mkX]; rw [dif_pos hs]
      have h1 := hlow_lt s hs
      have h2 : ∑ j ∈ tf s hs, 4 ^ j < 4 ^ T := by
        calc
          ∑ j ∈ tf s hs, 4 ^ j ≤ ∑ j ∈ Finset.range T, 4 ^ j :=
            Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp (htf_mem s hs))
          _ < 4 ^ T := by have := repunit_mul_eq T; omega
      have h3 : (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j ≤
          4 ^ L * (∑ j ∈ tf s hs, 4 ^ j + 1) := by linarith
      have h4 : 4 ^ L * (∑ j ∈ tf s hs, 4 ^ j + 1) ≤ 4 ^ L * 4 ^ T :=
        Nat.mul_le_mul_left _ h2
      calc
        (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j
          ≤ 4 ^ L * (∑ j ∈ tf s hs, 4 ^ j + 1) := h3
        _ ≤ 4 ^ L * 4 ^ T := h4
        _ = 4 ^ (L + T) := (pow_add 4 L T).symm
    have h4L_le : 4 ^ L ≤ 16 * n ^ 2 := by
      have h2L : 2 ^ (L - 1) ≤ 2 * n := by
        have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
        rw [hsub, pow_succ]
        have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        omega
      have hsq : 4 ^ (L - 1) ≤ 4 * n ^ 2 := by
        calc
          4 ^ (L - 1) = (2 ^ (L - 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
          _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2L 2
          _ = 4 * n ^ 2 := by ring
      have : 4 ^ L = 4 * 4 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 from (Nat.sub_add_cancel (by dsimp [L]; omega : 1 ≤ L)).symm, pow_succ]
        ring
      omega
    calc
      a n ≤ mkX s / d := hle_m
      _ ≤ mkX s := Nat.div_le_self _ _
      _ ≤ 4 ^ (L + T) := hx_le
      _ = 4 ^ L * 4 ^ T := pow_add 4 L T
      _ ≤ 16 * n ^ 2 * 4 ^ T := Nat.mul_le_mul_right _ h4L_le

/-- The maximum odd part congruent to `3 (mod 4)` among `a(1), ..., a(N)`. -/


-- Backward tracing and occupancy bound (adapted from Trace/Occupancy/OddSupply/Lengths).
private noncomputable def c (i : ℕ) := (a i).divMaxPow 2
private noncomputable def e (i : ℕ) := padicValNat 2 (a i)

private def span (x : ℕ) : ℕ :=
  let L := Nat.log 4 x + 2
  L * (70 * (Nat.log 2 L + 1) + 420)

private def cost (u : ℕ) : ℕ := 4 + 2 * Nat.log 2 u + 2 * span (u * u)
private def depth (u : ℕ) : ℕ := Nat.log 2 (cost u)
private def weight (M u : ℕ) := (2 * cost u + 2) * (2 * (depth u - depth M) + 1)
private def digits (u : ℕ) := Nat.log 2 u + 1

private lemma c_spec (i : ℕ) : 2 ^ e i * c i = a i :=
  Nat.pow_padicValNat_mul_divMaxPow 2 (a i)

private lemma c_eq_oddPart {i : ℕ} (hi : 1 ≤ i) : c i = oddPart (a i) := by
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart (a_pos hi)
  exact core_unique hj (oddPart_odd (a_pos hi))

private lemma cost_mono : Monotone cost := by
  intro x y h
  have hspan : span (x * x) ≤ span (y * y) := tBound_mono (Nat.mul_self_le_mul_self h)
  have hlog := Nat.log_mono_right (b := 2) h
  unfold cost
  omega

private lemma depth_mono : Monotone depth :=
  fun _ _ h => Nat.log_mono_right (cost_mono h)

private lemma step_exp {i T : ℕ} (hi : 4 ≤ i) (hit : i ≤ T) (hx : c (i - 2) ≤ T) (hy : c (i - 1) ≤ T) :
    e i < cost T + 2 := by
  have h := step_upper_of_subset_sum hi
  rw [← c_eq_oddPart (by omega), ← c_eq_oddPart (by omega)] at h
  have hd : span (c (i - 2) * c (i - 1)) ≤ span (T * T) := tBound_mono (Nat.mul_le_mul hx hy)
  have hl : 2 ^ e i ≤ a i := Nat.le_of_dvd (a_pos (by omega)) ⟨c i, (c_spec i).symm⟩
  have ht : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlt : 2 ^ e i < 2 ^ (cost T + 2) := by
    calc
      2 ^ e i ≤ 16 * i ^ 2 * 4 ^ (span (c (i - 2) * c (i - 1))) := hl.trans h
      _ < 16 * (2 ^ (Nat.log 2 T + 1)) ^ 2 * 4 ^ (span (T * T)) :=
        Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (hit.trans_lt ht) (by decide)) (by decide))
          (Nat.pow_le_pow_right (by decide) hd) (by positivity)
      _ = 2 ^ (cost T + 2) := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, show (4 : ℕ) = 2 ^ 2 by decide,
            ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        unfold cost
        congr 1
        omega
  by_contra! hh
  exact hlt.not_ge (Nat.pow_le_pow_right (by decide) hh)

private lemma pred_large {i M : ℕ} (hi : 4 ≤ i) (hit : i ≤ M) (hm : M ≤ c i)
    (h : 2 * cost (c i) + 1 < e i) :
    ∃ j, 2 ≤ j ∧ j < i ∧ i ≤ j + 2 ∧ c i ≤ c j ∧ depth (c i) < depth (c j) := by
  let j := if c (i - 2) ≤ c (i - 1) then i - 1 else i - 2
  have hj : 2 ≤ j ∧ j < i ∧ i ≤ j + 2 ∧ c (i - 2) ≤ c j ∧ c (i - 1) ≤ c j := by
    unfold j; split <;> omega
  have hc : c i ≤ c j := by
    by_contra! hlt
    have := step_exp hi (hit.trans hm) (hj.2.2.2.1.trans hlt.le) (hj.2.2.2.2.trans hlt.le)
    omega
  have hs := step_exp hi (hit.trans (hm.trans hc)) hj.2.2.2.1 hj.2.2.2.2
  have he : cost (c i) * 2 ≤ cost (c j) := by omega
  have hlog := Nat.log_mono_right (b := 2) he
  rw [Nat.log_mul_base (by decide) (by unfold cost; omega)] at hlog
  exact ⟨j, hj.1, hj.2.1, hj.2.2.1, hc, hlog⟩

private lemma initial_ge_four {i M : ℕ} (hi : 1 ≤ i) (hm : 4 ≤ M) (hc : M ≤ c i) : 4 ≤ i := by
  have hl : c i ≤ a i := Nat.le_of_dvd (a_pos hi) ⟨2 ^ e i, by rw [mul_comm]; exact (c_spec i).symm⟩
  by_contra! h
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
  · rw [a_one] at hl; omega
  · rw [a_two] at hl; omega
  · rw [a_three] at hl; omega

private lemma trace_back {M : ℕ} (hm : 4 ≤ M) (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ M) (hc : M ≤ c i) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ c i ≤ c j ∧ e j ≤ 2 * cost (c j) + 1 ∧
      i + 2 * depth (c i) ≤ j + 2 * depth (c j) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : e i ≤ 2 * cost (c i) + 1
    · exact ⟨i, hi, le_rfl, le_rfl, h, le_rfl⟩
    obtain ⟨l, hl, hli, hl2, hcl, hd⟩ := pred_large (initial_ge_four hi hm hc) ht hc (by omega)
    obtain ⟨j, hj, hjl, hcj, he, hdepth⟩ := ih l hli (by omega) (hli.le.trans ht) (hc.trans hcl)
    exact ⟨j, hj, hjl.trans hli.le, hcl.trans hcj, he, by omega⟩

private noncomputable def idx (x : ℕ) := sInf {j : ℕ | 1 ≤ j ∧ a j = x}

private lemma idx_at {j : ℕ} (hj : 1 ≤ j) : idx (a j) = j := by
  have hs : {k : ℕ | 1 ≤ k ∧ a k = a j}.Nonempty := ⟨j, hj, rfl⟩
  obtain ⟨hk, he⟩ := Nat.sInf_mem hs
  exact injection _ _ hk hj he

private noncomputable def block (M u : ℕ) :=
  ((Finset.range (2 * cost u + 2)) ×ˢ (Finset.range (2 * (depth u - depth M) + 1))).image
    (fun p : ℕ × ℕ => idx (2 ^ p.1 * u) + p.2)

private lemma block_card (M u : ℕ) : (block M u).card ≤ weight M u := by
  unfold block weight
  exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range, Finset.card_range])

private noncomputable def large (n M : ℕ) :=
  (terms n).toFinset.filter (fun u => Odd u ∧ M ≤ u)

private noncomputable def mass (n M : ℕ) := ∑ u ∈ large n M, weight M u

private noncomputable def visits (n M : ℕ) :=
  (Finset.Icc 1 (n + 3)).filter (fun i => M ≤ c i)

private lemma occupancy {n M : ℕ} (hm : 4 ≤ M) (hn : n + 3 ≤ M) :
    (visits n M).card ≤ mass n M := by
  have hsub : visits n M ⊆ (large n M).biUnion (block M) := by
    intro i h
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hi, hmax⟩ := Finset.mem_Icc.mp hi
    obtain ⟨j, hj, hji, hcj, he, hd⟩ := trace_back hm i hi (hmax.trans hn) hc
    refine Finset.mem_biUnion.mpr ⟨c j, ?_, ?_⟩
    · have hmem_j : a j ∈ terms n := by
        have := mem_index (n := n) (i := j - 1) (by omega)
        rwa [Nat.sub_add_cancel hj] at this
      have hc_mem : c j ∈ terms n := core_mem n (c j) (e j) (core_odd (a_pos hj)).pos
        (by rwa [c_spec])
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc_mem, core_odd (a_pos hj), hc.trans hcj⟩
    · apply Finset.mem_image.mpr
      refine ⟨(e j, i - j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by have := depth_mono hc; dsimp; omega)⟩, ?_⟩
      change idx (2 ^ e j * c j) + (i - j) = i
      rw [c_spec, idx_at hj, Nat.add_sub_of_le hji]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun u _ => block_card M u)))

private lemma room {d : ℕ} (hd : 1 ≤ d) : 11 ^ d + 3 ≤ 16 ^ d := by
  cases d with
  | zero => omega
  | succ d =>
    have h := Nat.pow_le_pow_left (show 11 ≤ 16 by decide) d
    have : 0 < 11 ^ d := by positivity
    rw [pow_succ, pow_succ]
    omega

private lemma pair_bound (d r : ℕ) (hd : 1 ≤ d) (hr : r = 1 ∨ r = 3) :
    11 ^ d / 3 ≤ ((Finset.range (16 ^ d)).filter (fun i =>
      (a (i + 2) * a (i + 3)).divMaxPow 2 < 256 ^ d ∧
      (a (i + 2) * a (i + 3)).divMaxPow 2 % 4 = r)).card + 2 * mass (11 ^ d) (16 ^ d) := by
  let J := Finset.range (11 ^ d / 3)
  let S := visits (11 ^ d) (16 ^ d)
  let g := fun j : ℕ => 3 * j + (if r = 1 then 1 else 2)
  let A := J.filter (fun j => g j + 2 ∉ S)
  let W := A.filter (fun j => g j + 3 ∉ S)
  have hg : Function.Injective g := by intro i j h; unfold g at h; omega
  have h₁ : J.card ≤ A.card + S.card :=
    retain (g := fun j => g j + 2) (fun i j h => hg (Nat.add_right_cancel h))
  have h₂ : A.card ≤ W.card + S.card :=
    retain (g := fun j => g j + 3) (fun i j h => hg (Nat.add_right_cancel h))
  have hs (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 11 ^ d + 3) (h : i ∉ S) :
      (a i).divMaxPow 2 < 16 ^ d :=
    lt_of_not_ge (fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hi'⟩, he⟩))
  have hsize := room hd
  refine le_trans (b := W.card + 2 * mass (11 ^ d) (16 ^ d)) ?_ (Nat.add_le_add_right ?_ _)
  · have hp : 0 < 11 ^ d := by positivity
    have h0 : S.card ≤ mass (11 ^ d) (16 ^ d) := occupancy (by omega) hsize
    unfold J at h₁
    rw [Finset.card_range] at h₁
    omega
  · apply Finset.card_le_card_of_injOn g
    · intro j hj
      obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj, hc⟩ := Finset.mem_filter.mp ha
      have hj' : j < 11 ^ d / 3 := Finset.mem_range.mp hj
      have hgj : g j < 11 ^ d := by unfold g; split <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · rw [core_mul (positive _) (positive (g j + 1))]
        exact (Nat.mul_lt_mul_of_lt_of_lt (hs _ (by omega) (by omega) hc)
          (hs _ (by omega) (by omega) hb)).trans_eq (mul_pow 16 16 d).symm
      · rw [residue]
        unfold g
        split_ifs <;> omega
    · exact hg.injOn

private lemma weight_bound {u d : ℕ} (M : ℕ) (hu : 0 < u) (h : digits u ≤ 16 ^ d) :
    weight M u ≤ 30000 * (d + 2) ^ 2 * digits u := by
  let L := Nat.log 4 (u * u) + 2
  have hp : 1 ≤ digits u := Nat.succ_pos _
  have hlt_u : u < 2 ^ digits u := Nat.lt_pow_succ_log_self (by decide) _
  have hu2 : u * u < 4 ^ digits u := by
    rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt hlt_u hlt_u
  have hlog4 : Nat.log 4 (u * u) < digits u :=
    Nat.log_lt_of_lt_pow (Nat.mul_pos hu hu).ne' hu2
  have hL_le_2dig : L ≤ 2 * digits u := by unfold L; omega
  have h16 : 16 ^ d = 2 ^ (4 * d) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
  have hL_pow : L ≤ 2 ^ (4 * d + 1) := by
    rw [pow_succ, ← h16]
    have : 1 ≤ 2 ^ (4 * d) := Nat.one_le_two_pow
    unfold L; rw [← h16] at *; omega
  have hlogL : Nat.log 2 L ≤ 4 * d + 1 := by
    have := Nat.log_mono_right (b := 2) hL_pow
    rwa [Nat.log_pow (by decide)] at this
  have hspan : span (u * u) ≤ 560 * (d + 2) * digits u := by
    have hf : 70 * (Nat.log 2 L + 1) + 420 ≤ 280 * (d + 2) := by omega
    calc
      span (u * u) = L * (70 * (Nat.log 2 L + 1) + 420) := rfl
      _ ≤ (2 * digits u) * (280 * (d + 2)) := Nat.mul_le_mul hL_le_2dig hf
      _ = 560 * (d + 2) * digits u := by ring
  have hcost : cost u ≤ 1122 * (d + 2) * digits u := by
    have hlog2 : 4 + 2 * Nat.log 2 u ≤ 2 * (d + 2) * digits u := by
      unfold digits at hp ⊢
      nlinarith
    unfold cost
    linarith
  have hd2 : d + 2 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self
  have hcost_pow : cost u ≤ 2 ^ (5 * d + 12) := by
    have hdig2 : digits u ≤ 2 ^ (4 * d) := by rwa [← h16]
    calc
      cost u ≤ 1122 * (d + 2) * digits u := hcost
      _ ≤ 2048 * 2 ^ (d + 1) * 2 ^ (4 * d) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) hd2) hdig2
      _ = 2 ^ (5 * d + 12) := by
        rw [show (2048 : ℕ) = 2 ^ 11 by decide, ← pow_add, ← pow_add]; congr 1; omega
  have hdep : depth u ≤ 5 * d + 12 := by
    have := Nat.log_mono_right (b := 2) hcost_pow
    rwa [Nat.log_pow (by decide)] at this
  have h1 : 1 ≤ (d + 2) * digits u := Nat.mul_pos (Nat.succ_pos _) hp
  have h2 : 2 * cost u + 2 ≤ 2246 * (d + 2) * digits u := by
    nlinarith
  have h3 : 2 * (depth u - depth M) + 1 ≤ 13 * (d + 2) := by omega
  calc
    weight M u = (2 * cost u + 2) * (2 * (depth u - depth M) + 1) := rfl
    _ ≤ (2246 * (d + 2) * digits u) * (13 * (d + 2)) := Nat.mul_le_mul h2 h3
    _ = 29198 * (d + 2) ^ 2 * digits u := by ring
    _ ≤ 30000 * (d + 2) ^ 2 * digits u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

private lemma digits_le_of_lt_256 {u d : ℕ} (hu : 0 < u) (hlt : u < 256 ^ (d + 2)) :
    digits u ≤ 8 * (d + 2) := by
  have h256 : 256 ^ (d + 2) = 2 ^ (8 * (d + 2)) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  rw [h256] at hlt
  have hlog : Nat.log 2 u < 8 * (d + 2) := Nat.log_lt_of_lt_pow hu.ne' hlt
  unfold digits; omega

private lemma eight_mul_le_eleven_pow {d : ℕ} (hd : 2 ≤ d) : 8 * (d + 2) ≤ 11 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d _ ih =>
    rw [pow_succ]
    omega

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1.H1 := by
  intro h₁ h₂ r hr K
  obtain ⟨D, hD⟩ := h₂
  obtain ⟨d, hd, hmod_cnt⟩ := h₁ (D + 60 * K + 100)
  have hd2 : 2 ≤ d := by omega
  have h11_le_16 : 11 ^ d ≤ 16 ^ d := Nat.pow_le_pow_left (by decide) _
  let L := large (11 ^ d) (16 ^ d)
  let Lmod := (terms (11 ^ d)).toFinset.filter (fun u => Odd u ∧ 16 ^ d ≤ u ∧ u < 256 ^ (d + 2))
  let Lext := (terms (11 ^ d)).toFinset.filter (fun u => Odd u ∧ 256 ^ (d + 2) ≤ u)
  have hsub : L ⊆ Lmod ∪ Lext := by
    intro u hu
    obtain ⟨hm, ho, hge⟩ := Finset.mem_filter.mp hu
    rcases lt_or_ge u (256 ^ (d + 2)) with hlt | hge'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, ho, hge, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, ho, hge'⟩)
  have hmass_split : mass (11 ^ d) (16 ^ d) ≤
      (∑ u ∈ Lmod, weight (16 ^ d) u) + (∑ u ∈ Lext, weight (16 ^ d) u) := by
    unfold mass
    have hu := Finset.sum_union_inter (s₁ := Lmod) (s₂ := Lext) (f := weight (16 ^ d))
    exact (Finset.sum_le_sum_of_subset hsub).trans (by omega)
  have hmod_mass : 24 * (∑ u ∈ Lmod, weight (16 ^ d) u) ≤ 11 ^ d := by
    have hsum : ∑ u ∈ Lmod, weight (16 ^ d) u ≤ 240000 * (d + 2) ^ 3 * Lmod.card := by
      calc
        ∑ u ∈ Lmod, weight (16 ^ d) u
          ≤ ∑ _u ∈ Lmod, (240000 * (d + 2) ^ 3) := by
            apply Finset.sum_le_sum
            intro u hu
            obtain ⟨_, ho, _, hlt⟩ := Finset.mem_filter.mp hu
            have hdig := digits_le_of_lt_256 ho.pos hlt
            have hdig16 : digits u ≤ 16 ^ d := hdig.trans ((eight_mul_le_eleven_pow hd2).trans h11_le_16)
            have hw := weight_bound (16 ^ d) ho.pos hdig16
            calc
              weight (16 ^ d) u ≤ 30000 * (d + 2) ^ 2 * digits u := hw
              _ ≤ 30000 * (d + 2) ^ 2 * (8 * (d + 2)) := Nat.mul_le_mul_left _ hdig
              _ = 240000 * (d + 2) ^ 3 := by ring
        _ = 240000 * (d + 2) ^ 3 * Lmod.card := by simp [mul_comm]
    calc
      24 * ∑ u ∈ Lmod, weight (16 ^ d) u
        ≤ 24 * (240000 * (d + 2) ^ 3 * Lmod.card) := Nat.mul_le_mul_left 24 hsum
      _ = 5760000 * (d + 2) ^ 3 * Lmod.card := by ring
      _ ≤ 11 ^ d := hmod_cnt
  have hext_mass : 24 * (∑ u ∈ Lext, weight (16 ^ d) u) ≤ 11 ^ d := by
    have hext_bits := hD d (by omega)
    have hbits_le : ∑ u ∈ Lext, digits u ≤ 11 ^ d :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans hext_bits
    have hsum : ∑ u ∈ Lext, weight (16 ^ d) u ≤
        30000 * (d + 2) ^ 2 * ∑ u ∈ Lext, digits u := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u hu
      have ho : Odd u := (Finset.mem_filter.mp hu).2.1
      have hdu : digits u ≤ 11 ^ d :=
        (Finset.single_le_sum (f := digits) (fun _ _ => Nat.zero_le _) hu).trans hbits_le
      exact weight_bound (16 ^ d) ho.pos (hdu.trans h11_le_16)
    calc
      24 * ∑ u ∈ Lext, weight (16 ^ d) u
        ≤ 24 * (30000 * (d + 2) ^ 2 * ∑ u ∈ Lext, digits u) := Nat.mul_le_mul_left 24 hsum
      _ = 720000 * (d + 2) ^ 2 * ∑ u ∈ Lext, digits u := by ring
      _ ≤ 11 ^ d := hext_bits
  have h12 : 12 * mass (11 ^ d) (16 ^ d) ≤ 11 ^ d := by omega
  have hp := pair_bound d r (by omega) hr
  have hg := (Nat.mul_le_mul_right (10 ^ d) (show 60 * K + 100 ≤ d + 10 by omega)).trans (gap d)
  have hpos : 0 < 10 ^ d := by positivity
  rw [add_mul, mul_assoc] at hg
  refine ⟨d, ?_⟩
  dsimp only
  omega

end OMA.R_oeis_a266191_R1_H1_R1_H1_R2
