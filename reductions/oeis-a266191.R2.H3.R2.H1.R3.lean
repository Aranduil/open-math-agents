import OMAReductions.R_oeis_a266191_R2_H3_R2
import Mathlib

/-!
# A266191. `R2.H3.R2.H1` (`13^d` seen-class supply) from decoupled class-1 and class-3 outlier-immune quantiles

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2_H3_R2.H1` (our merged PR #404015).
License: Apache 2.0.

This two-hypothesis reduction decouples `OMA.R_oeis_a266191_R2_H3_R2.H1` into separate base-free
**outlier-immune `7/10`-quantile bounds** on the two residue classes modulo 4, strictly weaker than
EVERY `L^p` moment (`p > 0`) and 100% immune to arbitrary / super-exponential outliers on up to
`30%` of all terms in each class. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H3_R2_H1_R3

open OMA.S_oeis_a266191
open Classical

/-- Eventual outlier-immune `7/10`-quantile bound on class-1 terms `a (3 * k + 2)`. -/
def H1 : Prop :=
  ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
    10 * ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 2) ^ 13)).card ≤ 3 * m - 1

/-- Cofinal outlier-immune `7/10`-quantile bound on class-3 terms `a (3 * k + 3), a (3 * k + 4)`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    10 * ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 3) ^ 13)).card +
    10 * ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 4) ^ 13)).card ≤ 6 * m

section Helpers

private lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i + 1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

private lemma fib_double (x : ℕ) : IsFibbinary (2 * x) ↔ IsFibbinary x := by
  have h : (2 * x) &&& ((2 * x) >>> 1) = 2 * (x &&& (x >>> 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_shiftRight, Nat.testBit_succ, Nat.add_succ,
        Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.testBit_and, Nat.testBit_shiftRight]
  unfold IsFibbinary
  rw [h]
  simp

private lemma fib_scale (x r : ℕ) : IsFibbinary (x * 2 ^ r) ↔ IsFibbinary x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, mul_comm _ 2, fib_double, ih]

private lemma odd_fib_mod_four {x : ℕ} (ho : Odd x) (hf : IsFibbinary x) : x % 4 = 1 := by
  have h0 := (fib_bits x).mp hf 0
  have hmod : x % 4 = 1 ∨ x % 4 = 3 := by
    have := Nat.odd_iff.mp ho
    omega
  rcases hmod with h1 | h3
  · exact h1
  · exfalso
    have hb0 : x.testBit 0 = true := by
      rw [Nat.testBit_zero]
      have : x % 2 = 1 := by omega
      simp [this]
    have hb1 : x.testBit 1 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one]
      have : (x / 2) % 2 = 1 := by omega
      simp [this]
    rw [hb0, hb1] at h0
    exact Bool.noConfusion h0

private lemma last_append (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getLastD 0 = x ∧ (L ++ [x]).dropLast.getLastD 0 = L.getLastD 0 := by
  constructor
  · cases L <;> simp [List.getLastD]
  · simp

private lemma stable {n m : ℕ} (hle : n ≤ m) : terms n <+: terms m := by
  induction hle with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma len (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma at_index {n i : ℕ} (hi : i < (terms n).length) : a (i + 1) = (terms n)[i] := by
  simp only [a, Nat.add_sub_cancel]
  have hi' : i < (terms i).length := by rw [len]; omega
  rw [List.getD_eq_getElem _ _ hi']
  rcases le_total n i with h | h
  · exact ((stable h).getElem hi).symm
  · exact (stable h).getElem hi'

private lemma occurs {x n : ℕ} (h : x ∈ terms n) : ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp h
  exact ⟨i + 1, by omega, (at_index hi).trans hx⟩

private lemma a_next (n : ℕ) : a (n + 4) = next (terms n) := by
  have hi : n + 3 < (terms (n + 1)).length := by rw [len]; omega
  have h := at_index hi
  refine h.trans ?_
  simp [terms, len]

private lemma one : a 1 = 1 := rfl
private lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide)
private lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide)

private lemma tail_values (n : ℕ) :
    (terms n).getLastD 0 = a (n + 3) ∧ (terms n).dropLast.getLastD 0 = a (n + 2) := by
  induction n with
  | zero => rw [two, three]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [terms, (last_append _ _).1, (last_append _ _).2, ih.1]
    exact ⟨(a_next n).symm, rfl⟩

private lemma mem_index {i n : ℕ} (h : i < n + 3) : a (i + 1) ∈ terms n := by
  have hi : i < (terms n).length := by rwa [len]
  rw [at_index hi]
  exact List.getElem_mem hi

private lemma winner {i k : ℕ} (hk : 0 < k) (hm : k ∉ terms i)
    (hf : IsFibbinary (k * (a (i + 2) * a (i + 3)))) :
    a (i + 4) ∉ terms i ∧ a (i + 4) ≤ k := by
  let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧
    IsFibbinary (v * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}
  have hv : k ∈ S := by
    refine ⟨hk, hm, ?_⟩
    rwa [(tail_values i).1, (tail_values i).2, mul_assoc, mul_comm (a (i + 3))]
  rw [a_next]
  exact ⟨(Nat.sInf_mem (show S.Nonempty from ⟨k, hv⟩)).2.1, Nat.sInf_le hv⟩

private lemma choice_spec (i : ℕ) :
    0 < a (i + 4) ∧ a (i + 4) ∉ terms i ∧
    IsFibbinary (a (i + 4) * a (i + 3) * a (i + 2)) := by
  have exists_base : ∃ b : ℕ, 0 < b ∧ IsFibbinary (b * a (i + 3) * a (i + 2)) := by
    cases i with
    | zero =>
      rw [two, three]
      exact ⟨6, by decide, by unfold IsFibbinary; decide⟩
    | succ j =>
      exact ⟨a (j + 2), by
        cases j with
        | zero => rw [two]; decide
        | succ j =>
          cases j with
          | zero => rw [three]; decide
          | succ j => exact (choice_spec j).1,
        by
          have h := (choice_spec j).2.2
          rwa [show a (j + 2) * a (j + 1 + 3) * a (j + 1 + 2) =
            a (j + 4) * a (j + 3) * a (j + 2) by ring]⟩
  obtain ⟨b, hb, hf⟩ := exists_base
  let e := (terms i).sum + 1
  have hbig : (terms i).sum < b * 2 ^ e := by
    have hp : e < 2 ^ e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans hp) (Nat.le_mul_of_pos_left (2 ^ e) hb)
  have hfree : b * 2 ^ e ∉ terms i := fun hm => hbig.not_ge (List.le_sum_of_mem hm)
  rw [a_next, ← (tail_values i).1, ← (tail_values i).2]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧
    IsFibbinary (m * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}) ?_
  refine ⟨b * 2 ^ e, by positivity, hfree, ?_⟩
  rw [(tail_values i).1, (tail_values i).2,
    show b * 2 ^ e * a (i + 3) * a (i + 2) = b * a (i + 3) * a (i + 2) * 2 ^ e by ring, fib_scale]
  exact hf
termination_by i
decreasing_by all_goals omega

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · rw [one]; decide
    · rw [two]; decide
    · rw [three]; decide
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hge
    exact (choice_spec i).1

private lemma four : a 4 = 6 := by
  have hspec := choice_spec 0
  have h6 : 6 ∈ {m : ℕ | 0 < m ∧ m ∉ terms 0 ∧
      IsFibbinary (m * (terms 0).getLastD 0 * (terms 0).dropLast.getLastD 0)} := by
    refine ⟨by decide, by simp [terms], ?_⟩
    rw [(tail_values 0).1, (tail_values 0).2, two, three]
    unfold IsFibbinary; decide
  have hle : a 4 ≤ 6 := by rw [a_next]; exact Nat.sInf_le h6
  have hpos : 0 < a 4 := hspec.1
  have hnot : a 4 ∉ terms 0 := hspec.2.1
  have hfib : IsFibbinary (a 4 * a 3 * a 2) := hspec.2.2
  rw [two, three] at hfib
  have h123 : a 4 ≠ 1 ∧ a 4 ≠ 2 ∧ a 4 ≠ 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro he <;> apply hnot <;> simp [terms, he]
  have h4 : a 4 ≠ 4 := by
    intro he; rw [he] at hfib; exact absurd hfib (by unfold IsFibbinary; decide)
  have h5 : a 4 ≠ 5 := by
    intro he; rw [he] at hfib; exact absurd hfib (by unfold IsFibbinary; decide)
  omega

private lemma order_ne {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
  by_cases hj : 4 ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    intro he
    have hh : a i ∈ terms k := by
      have hm := mem_index (i := i - 1) (n := k) (by omega)
      rwa [Nat.sub_add_cancel hi] at hm
    exact (choice_spec k).2.1 (he ▸ hh)
  · rcases (show (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [one, two, three]

private lemma injection : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro i j hi hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (order_ne hi h he).elim
  · exact h
  · exact (order_ne hj h he.symm).elim

private lemma divMaxPow_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x * y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  have hv : padicValNat 2 (x * y) = padicValNat 2 x + padicValNat 2 y :=
    padicValNat.mul hx.ne' hy.ne'
  have h1 := Nat.pow_padicValNat_mul_divMaxPow 2 (x * y)
  have h2 := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have h3 := Nat.pow_padicValNat_mul_divMaxPow 2 y
  have hmul : 2 ^ padicValNat 2 (x * y) * (x * y).divMaxPow 2 =
      2 ^ padicValNat 2 (x * y) * (x.divMaxPow 2 * y.divMaxPow 2) := by
    rw [h1, hv, pow_add]
    calc x * y = (2 ^ padicValNat 2 x * x.divMaxPow 2) * (2 ^ padicValNat 2 y * y.divMaxPow 2) := by
            rw [h2, h3]
      _ = 2 ^ padicValNat 2 x * 2 ^ padicValNat 2 y * (x.divMaxPow 2 * y.divMaxPow 2) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma oddPart_odd {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

private lemma oddPart_a_mod_four : ∀ n : ℕ, 2 ≤ n →
    (a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | h5
    · have h2 : (2 : ℕ).divMaxPow 2 = 1 := odd_divMaxPow_pow 1 1 (by decide)
      rw [two, h2]; decide
    · have h3 : (3 : ℕ).divMaxPow 2 = 3 := odd_divMaxPow_pow 0 3 (by decide)
      rw [three, h3]; decide
    · have h6 : (6 : ℕ).divMaxPow 2 = 3 := odd_divMaxPow_pow 1 3 (by decide)
      rw [four, h6]; decide
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
      have hspec := (choice_spec i).2.2
      have hpos4 : 0 < a (i + 4) := a_pos (by omega)
      have hpos3 : 0 < a (i + 3) := a_pos (by omega)
      have hpos2 : 0 < a (i + 2) := a_pos (by omega)
      have hprod_pos : 0 < a (i + 4) * a (i + 3) * a (i + 2) := by positivity
      have hodd_prod : Odd ((a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2) :=
        oddPart_odd hprod_pos
      have hfib_odd : IsFibbinary ((a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2) := by
        have hp := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4) * a (i + 3) * a (i + 2))
        rw [← hp, mul_comm] at hspec
        exact (fib_scale _ _).mp hspec
      have hmod1 : (a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2 % 4 = 1 :=
        odd_fib_mod_four hodd_prod hfib_odd
      rw [divMaxPow_mul (Nat.mul_pos hpos4 hpos3) hpos2, divMaxPow_mul hpos4 hpos3] at hmod1
      have h3 := ih (i + 3) (by omega) (by omega)
      have h2 := ih (i + 2) (by omega) (by omega)
      have h4_odd : (a (i + 4)).divMaxPow 2 % 4 = 1 ∨ (a (i + 4)).divMaxPow 2 % 4 = 3 := by
        have := Nat.odd_iff.mp (oddPart_odd hpos4)
        omega
      have hmul_mod :
          (((a (i + 4)).divMaxPow 2 % 4) * ((a (i + 3)).divMaxPow 2 % 4) *
            ((a (i + 2)).divMaxPow 2 % 4)) % 4 = 1 := by
        simpa only [Nat.mul_mod, Nat.mod_mod] using hmod1
      rw [h3, h2] at hmul_mod
      have hrem : (i + 4) % 3 = 0 ∨ (i + 4) % 3 = 1 ∨ (i + 4) % 3 = 2 := by omega
      rcases hrem with hr | hr | hr
      · have h3m : (i + 3) % 3 = 2 := by omega
        have h2m : (i + 2) % 3 = 1 := by omega
        simp only [hr, h3m, h2m] at hmul_mod ⊢
        rcases h4_odd with h | h <;> rw [h] at hmul_mod ⊢ <;>
          first | exact absurd hmul_mod (by decide) | decide
      · have h3m : (i + 3) % 3 = 0 := by omega
        have h2m : (i + 2) % 3 = 2 := by omega
        simp only [hr, h3m, h2m] at hmul_mod ⊢
        rcases h4_odd with h | h <;> rw [h] at hmul_mod ⊢ <;>
          first | exact absurd hmul_mod (by decide) | decide
      · have h3m : (i + 3) % 3 = 1 := by omega
        have h2m : (i + 2) % 3 = 0 := by omega
        simp only [hr, h3m, h2m] at hmul_mod ⊢
        rcases h4_odd with h | h <;> rw [h] at hmul_mod ⊢ <;>
          first | exact absurd hmul_mod (by decide) | decide

private lemma log_pair_lower {x y d : ℕ} (hge : 256 ^ d ≤ x * y) :
    8 * d - 1 ≤ Nat.log 2 x + Nat.log 2 y := by
  have hx : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have hy : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  have hmul : x * y < 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by
    calc x * y < 2 ^ (Nat.log 2 x + 1) * 2 ^ (Nat.log 2 y + 1) := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by
          rw [← pow_add, show Nat.log 2 x + 1 + (Nat.log 2 y + 1) =
            Nat.log 2 x + Nat.log 2 y + 2 by omega]
  have h256 : 256 ^ d = 2 ^ (8 * d) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  rw [h256] at hge
  have hlt : 2 ^ (8 * d) < 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := lt_of_le_of_lt hge hmul
  have hexp : 8 * d < Nat.log 2 x + Nat.log 2 y + 2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

private lemma bernoulli_eleven_ten (d : ℕ) : (10 + d) * 10 ^ d ≤ 10 * 11 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h10_11 : 10 ^ d ≤ 11 ^ d := Nat.pow_le_pow_left (by decide) d
    calc (10 + (d + 1)) * 10 ^ (d + 1)
        = 10 * ((10 + d) * 10 ^ d) + 10 * 10 ^ d := by rw [pow_succ]; ring
      _ ≤ 10 * (10 * 11 ^ d) + 10 * 11 ^ d := by omega
      _ = 10 * 11 ^ (d + 1) := by rw [pow_succ]; ring

private lemma eleven_lt_sixteen {d : ℕ} (hd : 4 ≤ d) : 11 ^ d + 3 < 16 ^ d := by
  have h4 : 11 ^ 4 + 3 < 16 ^ 4 := by decide
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero => exact h4
  | succ k ih =>
    have heq : k + 1 + 4 = (k + 4) + 1 := by omega
    rw [heq]
    calc 11 ^ ((k + 4) + 1) + 3 = 11 ^ (k + 4) * 11 + 3 := by rw [pow_succ 11 (k + 4)]
      _ < 16 ^ (k + 4) * 16 := by omega
      _ = 16 ^ ((k + 4) + 1) := (pow_succ 16 (k + 4)).symm

private lemma two_mul_le_two_pow {r : ℕ} (hr : 1 ≤ r) : 2 * r ≤ 2 ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : k + 1 + 1 = (k + 1) + 1 := by omega
    rw [h1, pow_succ]
    omega

private lemma two_pow_mul_log_le (L x : ℕ) :
    2 * 2 ^ L * Nat.log 2 x ≤ 2 * L * 2 ^ L + x := by
  by_cases hle : Nat.log 2 x ≤ L
  · calc 2 * 2 ^ L * Nat.log 2 x ≤ 2 * 2 ^ L * L := Nat.mul_le_mul_left _ hle
      _ = 2 * L * 2 ^ L := by ring
      _ ≤ 2 * L * 2 ^ L + x := Nat.le_add_right _ _
  · push Not at hle
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, Nat.log_zero_right] at hle
      omega
    let r := Nat.log 2 x - L
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hlog_eq : Nat.log 2 x = L + r := by dsimp only [r]; omega
    have hpow_le : 2 ^ (L + r) ≤ x := by
      rw [← hlog_eq]
      exact Nat.pow_log_le_self 2 hx_ne
    have h2r : 2 * r ≤ 2 ^ r := two_mul_le_two_pow hr1
    have hstep : 2 * 2 ^ L * r ≤ x := by
      calc 2 * 2 ^ L * r = 2 ^ L * (2 * r) := by ring
        _ ≤ 2 ^ L * 2 ^ r := Nat.mul_le_mul_left _ h2r
        _ = 2 ^ (L + r) := (pow_add 2 L r).symm
        _ ≤ x := hpow_le
    calc 2 * 2 ^ L * Nat.log 2 x
        = 2 * 2 ^ L * (L + r) := by rw [hlog_eq]
      _ = 2 * L * 2 ^ L + 2 * 2 ^ L * r := by ring
      _ ≤ 2 * L * 2 ^ L + x := Nat.add_le_add_left hstep _

private lemma divMaxPow_le (x : ℕ) : x.divMaxPow 2 ≤ x := by
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hp : 1 ≤ 2 ^ padicValNat 2 x := Nat.one_le_pow _ _ (by decide)
  nlinarith

private lemma pair_mod_four (i : ℕ) :
    (a (i + 2) * a (i + 3)).divMaxPow 2 % 4 = if i % 3 = 1 then 1 else 3 := by
  rw [divMaxPow_mul (a_pos (by omega)) (a_pos (by omega)), Nat.mul_mod,
    oddPart_a_mod_four (i + 2) (by omega), oddPart_a_mod_four (i + 3) (by omega)]
  have hrem : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · have h2 : (i + 2) % 3 = 2 := by omega
    have h3 : (i + 3) % 3 = 0 := by omega
    simp [hr, h2, h3]
  · have h2 : (i + 2) % 3 = 0 := by omega
    have h3 : (i + 3) % 3 = 1 := by omega
    simp [hr, h2, h3]
  · have h2 : (i + 2) % 3 = 1 := by omega
    have h3 : (i + 3) % 3 = 2 := by omega
    simp [hr, h2, h3]

private lemma two_pow_mul_13_le_16 {t d : ℕ} (hd : 4 * t ≤ d) :
    2 ^ t * 13 ^ d ≤ 16 ^ d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hbase : 2 * 13 ^ 4 ≤ 16 ^ 4 := by norm_num
  have h1 : 2 ^ t * 13 ^ (4 * t) ≤ 16 ^ (4 * t) := by
    calc 2 ^ t * 13 ^ (4 * t) = (2 * 13 ^ 4) ^ t := by rw [pow_mul, mul_pow]
      _ ≤ (16 ^ 4) ^ t := Nat.pow_le_pow_left hbase t
      _ = 16 ^ (4 * t) := (pow_mul 16 4 t).symm
  have h2 : 13 ^ r ≤ 16 ^ r := Nat.pow_le_pow_left (by decide) r
  calc 2 ^ t * 13 ^ (4 * t + r) = (2 ^ t * 13 ^ (4 * t)) * 13 ^ r := by rw [pow_add, mul_assoc]
    _ ≤ 16 ^ (4 * t) * 16 ^ r := Nat.mul_le_mul h1 h2
    _ = 16 ^ (4 * t + r) := (pow_add 16 _ _).symm

private lemma two_pow_mul_13p14_le_16p13 {t d : ℕ} (hd : 6 * t ≤ d) :
    2 ^ t * 13 ^ (14 * d) ≤ 16 ^ (13 * d) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h87 : 2 * 7 ^ 6 ≤ 8 ^ 6 := by norm_num
  have hbase : 8 * 13 ^ 14 ≤ 7 * 16 ^ 13 := by norm_num
  have h1 : 2 ^ t * 7 ^ (6 * t + r) ≤ 8 ^ (6 * t + r) := by
    calc 2 ^ t * 7 ^ (6 * t + r)
        = (2 * 7 ^ 6) ^ t * 7 ^ r := by rw [pow_add, pow_mul, mul_pow, mul_assoc]
      _ ≤ (8 ^ 6) ^ t * 8 ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h87 t) (Nat.pow_le_pow_left (by decide) r)
      _ = 8 ^ (6 * t + r) := by rw [← pow_mul, ← pow_add]
  have h2 : 7 ^ (6 * t + r) * (2 ^ t * 13 ^ (14 * (6 * t + r))) ≤
      7 ^ (6 * t + r) * 16 ^ (13 * (6 * t + r)) := by
    calc 7 ^ (6 * t + r) * (2 ^ t * 13 ^ (14 * (6 * t + r)))
        = (2 ^ t * 7 ^ (6 * t + r)) * (13 ^ 14) ^ (6 * t + r) := by rw [pow_mul]; ring
      _ ≤ 8 ^ (6 * t + r) * (13 ^ 14) ^ (6 * t + r) := Nat.mul_le_mul_right _ h1
      _ = (8 * 13 ^ 14) ^ (6 * t + r) := (mul_pow 8 (13 ^ 14) _).symm
      _ ≤ (7 * 16 ^ 13) ^ (6 * t + r) := Nat.pow_le_pow_left hbase _
      _ = 7 ^ (6 * t + r) * 16 ^ (13 * (6 * t + r)) := by rw [mul_pow, ← pow_mul]
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

private lemma quantile_of_classes (h₁ : H1) (h₂ : H2) :
    ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
      10 * ((Finset.range N).filter (fun i => N ^ 14 ≤ a (i + 2) ^ 13)).card ≤ 3 * N - 1 := by
  obtain ⟨M₀, hM₀⟩ := h₁
  intro B
  obtain ⟨m, hm, hm3⟩ := h₂ (max 1 (max M₀ B))
  have hm1_pos : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 := hM₀ m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  have hmB : B ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  refine ⟨3 * m, by omega, ?_⟩
  let S0 := ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 2) ^ 13)).image (fun k => 3 * k)
  let S1 := ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 3) ^ 13)).image (fun k => 3 * k + 1)
  let S2 := ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 4) ^ 13)).image (fun k => 3 * k + 2)
  have hsub : (Finset.range (3 * m)).filter (fun i => (3 * m) ^ 14 ≤ a (i + 2) ^ 13) ⊆ S0 ∪ (S1 ∪ S2) := by
    intro i hi
    obtain ⟨hiR, hige⟩ := Finset.mem_filter.mp hi
    have hi_lt : i < 3 * m := Finset.mem_range.mp hiR
    have hrem : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [show 3 * (i / 3) + 2 = i + 2 by omega]
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [show 3 * (i / 3) + 3 = i + 2 by omega]
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨i / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [show 3 * (i / 3) + 4 = i + 2 by omega]
  have hc0 : S0.card ≤ ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 2) ^ 13)).card :=
    Finset.card_image_le
  have hc1 : S1.card ≤ ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 3) ^ 13)).card :=
    Finset.card_image_le
  have hc2 : S2.card ≤ ((Finset.range m).filter (fun k => (3 * m) ^ 14 ≤ a (3 * k + 4) ^ 13)).card :=
    Finset.card_image_le
  have htot : ((Finset.range (3 * m)).filter (fun i => (3 * m) ^ 14 ≤ a (i + 2) ^ 13)).card ≤
      S0.card + (S1.card + S2.card) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

private lemma supply_of_linear (h₁ : ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ 10 * ((Finset.range N).filter (fun i => N ^ 14 ≤ a (i + 2) ^ 13)).card ≤ 3 * N - 1) :
    let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
    ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ K : ℕ, ∃ d : ℕ,
      K * 13 ^ d < ((Finset.range (16 ^ d)).filter
        (fun i => P i < 256 ^ d ∧ P i % 4 = r)).card := by
  dsimp only
  intro r hr K
  let M := 60 * (K + 2)
  have hM_pos : 0 < M := by dsimp only [M]; omega
  let C := (13 * M) ^ 14
  let d₀ := max 1 (max (4 * (13 * M)) (6 * C))
  let B := M * 13 ^ d₀
  obtain ⟨N, hNB, hquant⟩ := h₁ B
  let d := Nat.log 13 (N / M)
  have hd0_le : d₀ ≤ d := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 13)
    have : M * 13 ^ d₀ ≤ N := hNB
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact this)
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd0_le
  have hdM : 4 * (13 * M) ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd0_le
  have hdC : 6 * C ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd0_le
  have hNdiv_ne : N / M ≠ 0 := by
    have hb : 13 ≤ 13 ^ d₀ := by
      calc 13 = 13 ^ 1 := by decide
        _ ≤ 13 ^ d₀ := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have : 13 ^ d₀ ≤ N / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact hNB)
    omega
  have hbd_le : 13 ^ d ≤ N / M := Nat.pow_log_le_self 13 hNdiv_ne
  have hN_lb : M * 13 ^ d ≤ N :=
    (Nat.mul_le_mul_left M hbd_le).trans (Nat.mul_div_le N M)
  have hN_ge8 : 8 ≤ N := by
    have hb : 1 ≤ 13 ^ d := Nat.one_le_pow d 13 (by decide)
    have hM120 : 120 ≤ M := by dsimp only [M]; omega
    nlinarith
  clear hNB hd0_le d₀ B
  have hN_ub : N ≤ (13 * M) * 13 ^ d := by
    have hlt : N / M < 13 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 13) (N / M)
    have hle1 : N / M + 1 ≤ 13 ^ (d + 1) := hlt
    have hNlt : N < M * (N / M + 1) := by
      have := Nat.div_add_mod N M
      have := Nat.mod_lt N hM_pos
      nlinarith
    have hmul : M * (N / M + 1) ≤ M * 13 ^ (d + 1) := Nat.mul_le_mul_left M hle1
    have hpow : M * 13 ^ (d + 1) = (13 * M) * 13 ^ d := by rw [pow_succ]; ring
    omega
  have hN_le16 : N ≤ 16 ^ d := by
    calc N ≤ (13 * M) * 13 ^ d := hN_ub
      _ ≤ 2 ^ (13 * M) * 13 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ 16 ^ d := two_pow_mul_13_le_16 hdM
  let Bad := (Finset.range N).filter (fun i => 16 ^ d ≤ a (i + 2))
  have hBad10 : 10 * Bad.card ≤ 3 * N - 1 := by
    have hNp : N ^ 14 ≤ 16 ^ (13 * d) := by
      calc N ^ 14 ≤ ((13 * M) * 13 ^ d) ^ 14 := Nat.pow_le_pow_left hN_ub 14
        _ = C * 13 ^ (14 * d) := by dsimp only [C]; rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 ^ C * 13 ^ (14 * d) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ ≤ 16 ^ (13 * d) := two_pow_mul_13p14_le_16p13 hdC
    have hsub : Bad ⊆ (Finset.range N).filter (fun i => N ^ 14 ≤ a (i + 2) ^ 13) := by
      intro i hi
      obtain ⟨hiR, hige⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hiR, hNp.trans ?_⟩
      calc 16 ^ (13 * d) = (16 ^ d) ^ 13 := by rw [← pow_mul, mul_comm]
        _ ≤ a (i + 2) ^ 13 := Nat.pow_le_pow_left hige 13
    exact (Nat.mul_le_mul_left 10 (Finset.card_le_card hsub)).trans hquant
  clear C hdC hdM hN_ub hbd_le hNdiv_ne hM_pos
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = r)
  let I := (Finset.range (N - 1)).filter (fun i => P i % 4 = r)
  have hdiff_mem : ∀ i ∈ I \ S, i ∈ Bad ∨ i + 1 ∈ Bad := by
    intro i hi
    obtain ⟨hiI, hiNotS⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hiR, hiMod⟩ := Finset.mem_filter.mp hiI
    have hi_lt : i < N - 1 := Finset.mem_range.mp hiR
    have hPge : 256 ^ d ≤ P i := by
      by_contra! hPlt
      exact hiNotS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPlt, hiMod⟩)
    have hmul_ge : 256 ^ d ≤ a (i + 2) * a (i + 3) := hPge.trans (divMaxPow_le _)
    have hsq : 256 ^ d = 16 ^ d * 16 ^ d := by
      rw [← mul_pow, show (16 : ℕ) * 16 = 256 by decide]
    by_cases h1 : 16 ^ d ≤ a (i + 2)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩)
    · push Not at h1
      have h2 : 16 ^ d ≤ a (i + 3) := by
        by_contra! h2lt
        have : a (i + 2) * a (i + 3) < 16 ^ d * 16 ^ d := Nat.mul_lt_mul'' h1 h2lt
        omega
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩)
  have hI_split : I.card ≤ (I \ S).card + S.card := by
    have hsub : I ⊆ (I \ S) ∪ S := fun x hx => by
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hbd_ge : 13 ≤ 13 ^ d := by
    calc 13 = 13 ^ 1 := by decide
      _ ≤ 13 ^ d := Nat.pow_le_pow_right (by decide) hd1
  have hN_big : 60 * (K * 13 ^ d) + 1560 ≤ N := by
    have hM_eq : M * 13 ^ d = 60 * (K * 13 ^ d) + 120 * 13 ^ d := by dsimp only [M]; ring
    have h120 : 1560 ≤ 120 * 13 ^ d := Nat.mul_le_mul_left 120 hbd_ge
    linarith
  clear hN_lb
  refine ⟨d, ?_⟩
  change K * 13 ^ d < S.card
  rcases hr with rfl | rfl
  · let m := (N - 2) / 3
    let A := (Finset.range m).image (fun k => 3 * k + 1)
    have hAc : A.card = m := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
    have hsub : A ⊆ I := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hk' := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [P]
      rw [pair_mod_four, if_pos (by omega)]
    have hI_ge : m ≤ I.card := by rw [← hAc]; exact Finset.card_le_card hsub
    have hdiff_le : (I \ S).card ≤ Bad.card := by
      apply Finset.card_le_card_of_injOn (fun i => if i ∈ Bad then i else i + 1)
      · intro i hi
        rcases hdiff_mem i hi with h1 | h2
        · simp [h1]
        · by_cases h1 : i ∈ Bad
          · simp [h1]
          · simp [h1, h2]
      · intro i hi j hj heq
        have hiI := (Finset.mem_sdiff.mp hi).1
        have hjI := (Finset.mem_sdiff.mp hj).1
        have hi_mod : i % 3 = 1 := by
          have hm := (Finset.mem_filter.mp hiI).2
          dsimp only [P] at hm; rw [pair_mod_four] at hm
          by_contra hne; rw [if_neg hne] at hm; omega
        have hj_mod : j % 3 = 1 := by
          have hm := (Finset.mem_filter.mp hjI).2
          dsimp only [P] at hm; rw [pair_mod_four] at hm
          by_contra hne; rw [if_neg hne] at hm; omega
        dsimp only at heq
        split_ifs at heq <;> omega
    omega
  · let m := (N - 2) / 3
    let A0 := (Finset.range m).image (fun k => 3 * k)
    let A2 := (Finset.range m).image (fun k => 3 * k + 2)
    have hA0c : A0.card = m := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
    have hA2c : A2.card = m := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => by omega), Finset.card_range]
    have hdisj : Disjoint A0 A2 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx2
      obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hx0
      obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp hx2
      omega
    have hsub : A0 ∪ A2 ⊆ I := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi0 | hi2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi0
        have hk' := Finset.mem_range.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [P]; rw [pair_mod_four, if_neg (by omega)]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi2
        have hk' := Finset.mem_range.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [P]; rw [pair_mod_four, if_neg (by omega)]
    have hI_ge : 2 * m ≤ I.card := by
      have hu : (A0 ∪ A2).card = 2 * m := by rw [Finset.card_union_of_disjoint hdisj, hA0c, hA2c]; omega
      rw [← hu]; exact Finset.card_le_card hsub
    let BadShift := (Finset.range (N - 1)).filter (fun i => i + 1 ∈ Bad)
    have hBS_le : BadShift.card ≤ Bad.card := by
      apply Finset.card_le_card_of_injOn (fun i => i + 1)
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro x _ y _ h; dsimp only at h; omega
    have hdiff_sub : I \ S ⊆ Bad ∪ BadShift := by
      intro i hi
      have hiR := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      rcases hdiff_mem i hi with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiR, h2⟩)
    have hdiff_le : (I \ S).card ≤ 2 * Bad.card := by
      have := (Finset.card_le_card hdiff_sub).trans (Finset.card_union_le _ _)
      omega
    omega

end Helpers

/-- `H1` and `H2` directly imply `OMA.R_oeis_a266191_R2_H3_R2.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R2_H3_R2.H1 := by
  intro h₁ h₂
  have hsup := supply_of_linear (quantile_of_classes h₁ h₂)
  dsimp only [OMA.R_oeis_a266191_R2_H3_R2.H1]
  intro u _ hu _ K
  have hmod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu; omega
  exact hsup (u % 4) hmod K

end OMA.R_oeis_a266191_R2_H3_R2_H1_R3
