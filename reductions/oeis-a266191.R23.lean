import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# A266191. Golden-floor `6^d`-base two-hypothesis outlier-immune `N^(3/2)` quantile and `1/5` 1-bit `11`-collision root reduction

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.S_oeis_a266191.main` (the full permutation conjecture).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571), R1.H1.R1.H1.R1 (#400372), and R2.H3.R1 (#400074).
License: Apache 2.0.

This standalone pure-`ℕ` root reduction proves the **entire** OEIS A266191 permutation
conjecture (`OMA.S_oeis_a266191.main`) from just **TWO** elementary hypotheses at the smallest
integer survival base `6` above the Fibonacci-theoretic golden floor `(2 / φ)^8 ≈ 5.4495`:
- `H1` (Outlier-immune `7/10`-quantile bound at `N^(3/2)`): On arbitrarily large `N : ℕ`, at most
  `3/10` (`30%`) of the first `N` terms satisfy `a (i + 2) ^ 2 ≥ N ^ 3` (i.e. `a (i + 2) ≥ N ^ 1.5`).
  No upper bound of ANY kind is assumed on the remaining `30%` of terms (they may grow
  arbitrarily fast, even super-exponentially!). Empirically `0 / 49998 = 0.000%` exceed `N ^ 1.5`.
- `H2`: Single 1-bit forbidden-`11` collision bound (`≤ 1/3` at `r = 3`, `≤ 11/50` at `r = 5`,
  `≤ 1/5` for all other `r ≥ 4`) over period-3 index classes (`i % 3 = 1` when `u % 4 = 1`,
  `i % 3 ≠ 1` when `u % 4 = 3`), with `C * 5^(d - (r - 2) / 8)` additive error.
Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R23

open OMA.S_oeis_a266191
open Classical

/-- Base-free outlier-immune `7/10`-quantile bound: on arbitrarily large `N`, at most `3/10` of
the first `N` terms satisfy `a (i + 2) ≥ N ^ (3 / 2)` (strictly weaker than every `L^p` moment
`p > 0`). -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    10 * ((Finset.range N).filter (fun i => N ^ 3 ≤ a (i + 2) ^ 2)).card ≤ 3 * N - 1

/-- Single 1-bit forbidden-`11` collision bound (`≤ 1/3` at `r = 3`, `≤ 11/50` at `r = 5`,
`≤ 1/5` otherwise) over period-3 index congruences (`i % 3 = 1` vs `i % 3 ≠ 1`), with
`C * 5^(d - (r - 2) / 8)` additive error. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d r : ℕ,
    3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter
      (fun i => P i < 256 ^ d ∧ (if u % 4 = 1 then i % 3 = 1 else i % 3 ≠ 1))
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
    if r = 3 then 3 * B.card ≤ T.card + C * 5 ^ d
    else if r = 5 then 50 * B.card ≤ 11 * T.card + C * 5 ^ d
    else 5 * B.card ≤ T.card + C * 5 ^ (d - (r - 2) / 8)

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

private lemma two_pow_mul_six_le_sixteen {t d : ℕ} (hd : t ≤ d) :
    2 ^ t * 6 ^ d ≤ 16 ^ d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h1 : 2 ^ t * 6 ^ t ≤ 16 ^ t := by
    calc 2 ^ t * 6 ^ t = 12 ^ t := by rw [← mul_pow, show (2 : ℕ) * 6 = 12 by decide]
      _ ≤ 16 ^ t := Nat.pow_le_pow_left (by decide) t
  have h2 : 6 ^ r ≤ 16 ^ r := Nat.pow_le_pow_left (by decide) r
  calc 2 ^ t * 6 ^ (t + r) = (2 ^ t * 6 ^ t) * 6 ^ r := by rw [pow_add, mul_assoc]
    _ ≤ 16 ^ t * 16 ^ r := Nat.mul_le_mul h1 h2
    _ = 16 ^ (t + r) := (pow_add 16 _ _).symm

private lemma two_pow_mul_six3_le_sixteen2 {t d : ℕ} (hd : 5 * t ≤ d) :
    2 ^ t * 6 ^ (3 * d) ≤ 16 ^ (2 * d) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h76 : 2 * 6 ^ 5 ≤ 7 ^ 5 := by norm_num
  have hbase : 7 * 6 ^ 3 ≤ 6 * 16 ^ 2 := by norm_num
  have h1 : 2 ^ t * 6 ^ (5 * t + r) ≤ 7 ^ (5 * t + r) := by
    calc 2 ^ t * 6 ^ (5 * t + r)
        = (2 * 6 ^ 5) ^ t * 6 ^ r := by rw [pow_add, pow_mul, mul_pow, mul_assoc]
      _ ≤ (7 ^ 5) ^ t * 7 ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h76 t) (Nat.pow_le_pow_left (by decide) r)
      _ = 7 ^ (5 * t + r) := by rw [← pow_mul, ← pow_add]
  have h2 : 6 ^ (5 * t + r) * (2 ^ t * 6 ^ (3 * (5 * t + r))) ≤
      6 ^ (5 * t + r) * 16 ^ (2 * (5 * t + r)) := by
    calc 6 ^ (5 * t + r) * (2 ^ t * 6 ^ (3 * (5 * t + r)))
        = (2 ^ t * 6 ^ (5 * t + r)) * (6 ^ 3) ^ (5 * t + r) := by rw [pow_mul]; ring
      _ ≤ 7 ^ (5 * t + r) * (6 ^ 3) ^ (5 * t + r) := Nat.mul_le_mul_right _ h1
      _ = (7 * 6 ^ 3) ^ (5 * t + r) := (mul_pow 7 (6 ^ 3) _).symm
      _ ≤ (6 * 16 ^ 2) ^ (5 * t + r) := Nat.pow_le_pow_left hbase _
      _ = 6 ^ (5 * t + r) * 16 ^ (2 * (5 * t + r)) := by rw [mul_pow, ← pow_mul]
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

private lemma supply_of_linear (h₁ : H1) :
    let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
    ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ K : ℕ, ∃ d : ℕ,
      K * 6 ^ d < ((Finset.range (16 ^ d)).filter
        (fun i => P i < 256 ^ d ∧ P i % 4 = r)).card := by
  dsimp only
  intro r hr K
  let M := 60 * (K + 2)
  have hM_pos : 0 < M := by dsimp only [M]; omega
  let C := (6 * M) ^ 3
  let d₀ := max 1 (max (1 * (6 * M)) (5 * C))
  let B := M * 6 ^ d₀
  obtain ⟨N, hNB, hquant⟩ := h₁ B
  let d := Nat.log 6 (N / M)
  have hd0_le : d₀ ≤ d := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 6)
    have : M * 6 ^ d₀ ≤ N := hNB
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact this)
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd0_le
  have hdM : 1 * (6 * M) ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd0_le
  have hdC : 5 * C ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd0_le
  have hNdiv_ne : N / M ≠ 0 := by
    have hb : 6 ≤ 6 ^ d₀ := by
      calc 6 = 6 ^ 1 := by decide
        _ ≤ 6 ^ d₀ := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have : 6 ^ d₀ ≤ N / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact hNB)
    omega
  have hbd_le : 6 ^ d ≤ N / M := Nat.pow_log_le_self 6 hNdiv_ne
  have hN_lb : M * 6 ^ d ≤ N :=
    (Nat.mul_le_mul_left M hbd_le).trans (Nat.mul_div_le N M)
  have hN_ge8 : 8 ≤ N := by
    have hb : 1 ≤ 6 ^ d := Nat.one_le_pow d 6 (by decide)
    have hM120 : 120 ≤ M := by dsimp only [M]; omega
    nlinarith
  clear hNB hd0_le d₀ B
  have hN_ub : N ≤ (6 * M) * 6 ^ d := by
    have hlt : N / M < 6 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 6) (N / M)
    have hle1 : N / M + 1 ≤ 6 ^ (d + 1) := hlt
    have hNlt : N < M * (N / M + 1) := by
      have := Nat.div_add_mod N M
      have := Nat.mod_lt N hM_pos
      nlinarith
    have hmul : M * (N / M + 1) ≤ M * 6 ^ (d + 1) := Nat.mul_le_mul_left M hle1
    have hpow : M * 6 ^ (d + 1) = (6 * M) * 6 ^ d := by rw [pow_succ]; ring
    omega
  have hN_le16 : N ≤ 16 ^ d := by
    calc N ≤ (6 * M) * 6 ^ d := hN_ub
      _ ≤ 2 ^ (6 * M) * 6 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ 16 ^ d := two_pow_mul_six_le_sixteen (by simpa only [one_mul] using hdM)
  let Bad := (Finset.range N).filter (fun i => 16 ^ d ≤ a (i + 2))
  have hBad10 : 10 * Bad.card ≤ 3 * N - 1 := by
    have hNp : N ^ 3 ≤ 16 ^ (2 * d) := by
      calc N ^ 3 ≤ ((6 * M) * 6 ^ d) ^ 3 := Nat.pow_le_pow_left hN_ub 3
        _ = C * 6 ^ (3 * d) := by dsimp only [C]; rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 ^ C * 6 ^ (3 * d) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ ≤ 16 ^ (2 * d) := two_pow_mul_six3_le_sixteen2 hdC
    have hsub : Bad ⊆ (Finset.range N).filter (fun i => N ^ 3 ≤ a (i + 2) ^ 2) := by
      intro i hi
      obtain ⟨hiR, hige⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hiR, hNp.trans ?_⟩
      calc 16 ^ (2 * d) = (16 ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ a (i + 2) ^ 2 := Nat.pow_le_pow_left hige 2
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
  have hbd_ge : 6 ≤ 6 ^ d := by
    calc 6 = 6 ^ 1 := by decide
      _ ≤ 6 ^ d := Nat.pow_le_pow_right (by decide) hd1
  have hN_big : 60 * (K * 6 ^ d) + 720 ≤ N := by
    have hM_eq : M * 6 ^ d = 60 * (K * 6 ^ d) + 120 * 6 ^ d := by dsimp only [M]; ring
    have h120 : 720 ≤ 120 * 6 ^ d := Nat.mul_le_mul_left 120 hbd_ge
    linarith
  clear hN_lb
  refine ⟨d, ?_⟩
  change K * 6 ^ d < S.card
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

private lemma force_hit {N k : ℕ} (hk : 0 < k)
    (h : k < ((Finset.range N).filter (fun i =>
      IsFibbinary (k * (a (i + 2) * a (i + 3))))).card) : k ∈ terms N := by
  by_contra hmiss
  let S := (Finset.range N).filter (fun i =>
    IsFibbinary (k * (a (i + 2) * a (i + 3))))
  have small (i : ℕ) (hi : i ∈ S) : a (i + 4) ∉ terms i ∧ a (i + 4) < k := by
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hi
    have ht := Finset.mem_range.mp hi
    obtain ⟨h₁, h₂⟩ := winner hk (fun hm => hmiss ((stable ht.le).subset hm)) hf
    exact ⟨h₁, lt_of_le_of_ne h₂ (fun e => hmiss (e ▸ mem_index (i := i + 3) (by omega)))⟩
  have hb : S.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun i => a (i + 4))
    · intro i hi
      exact Finset.mem_range.mpr (small i hi).2
    · intro i hi j hj he
      change a (i + 4) = a (j + 4) at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact (small j hj).1 (he ▸ mem_index (i := i + 3) (by omega))
      · exact (small i hi).1 (he.symm ▸ mem_index (i := j + 3) (by omega))
  rw [Finset.card_range] at hb
  exact h.not_ge hb

private lemma fib_split_iff {x y r : ℕ} (hr : 1 ≤ r) (hx : x < 2 ^ r) :
    IsFibbinary (x + 2 ^ r * y) ↔
      IsFibbinary x ∧ IsFibbinary y ∧ (x.testBit (r - 1) && y.testBit 0) = false := by
  have low (i : ℕ) (hi : i < r) : (x + 2 ^ r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2 ^ r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2 ^ r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hx, zero_add]
  constructor
  · intro hf
    have hb := (fib_bits _).mp hf
    refine ⟨(fib_bits _).mpr fun i => ?_, (fib_bits _).mpr fun i => ?_, ?_⟩
    · by_cases hi : i + 1 < r
      · have := hb i
        rwa [low i (by omega), low (i + 1) hi] at this
      · have hbit : x.testBit (i + 1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hbit]
        simp
    · have := hb (i + r)
      rwa [show i + r + 1 = i + 1 + r by omega, high i, high (i + 1)] at this
    · have := hb (r - 1)
      rw [show r - 1 + 1 = 0 + r by omega, low (r - 1) (by omega), high 0] at this
      exact this
  · rintro ⟨hx', hy', hseam⟩
    apply (fib_bits _).mpr
    intro i
    rcases lt_trichotomy (i + 1) r with hlt | heq | hgt
    · rw [low i (by omega), low (i + 1) hlt]
      exact (fib_bits _).mp hx' i
    · have hi : i = r - 1 := by omega
      rw [hi, low (r - 1) (by omega), show r - 1 + 1 = 0 + r by omega, high 0]
      exact hseam
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
      rw [hj, show j + r + 1 = j + 1 + r by omega, high j, high (j + 1)]
      exact (fib_bits _).mp hy' j

private lemma fib_mod_succ_iff {x r : ℕ} (hr : 1 ≤ r) :
    IsFibbinary (x % 2 ^ (r + 1)) ↔
      IsFibbinary (x % 2 ^ r) ∧ (x.testBit (r - 1) && x.testBit r) = false := by
  let b := (x / 2 ^ r) % 2
  have hb_lt : b < 2 := Nat.mod_lt _ (by decide)
  have hsplit : x % 2 ^ (r + 1) = x % 2 ^ r + 2 ^ r * b := by
    have hdiv : x = x % 2 ^ r + 2 ^ r * b + 2 ^ (r + 1) * (x / 2 ^ r / 2) := by
      have h1 := (Nat.mod_add_div x (2 ^ r)).symm
      have h2 := (Nat.mod_add_div (x / 2 ^ r) 2).symm
      have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
      calc x = x % 2 ^ r + 2 ^ r * (x / 2 ^ r) := h1
        _ = x % 2 ^ r + 2 ^ r * (b + 2 * (x / 2 ^ r / 2)) := by rw [← h2]
        _ = x % 2 ^ r + 2 ^ r * b + 2 ^ (r + 1) * (x / 2 ^ r / 2) := by rw [hpow]; ring
    have hlt : x % 2 ^ r + 2 ^ r * b < 2 ^ (r + 1) := by
      have h1 : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
      have h2 : 2 ^ r * b ≤ 2 ^ r := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ r) (show b ≤ 1 by omega)
      rw [pow_succ]
      omega
    conv_lhs => rw [hdiv]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hbfib : IsFibbinary b := by
    rcases (show b = 0 ∨ b = 1 by omega) with hb0 | hb1
    · rw [hb0]; unfold IsFibbinary; decide
    · rw [hb1]; unfold IsFibbinary; decide
  have hb0 : b.testBit 0 = x.testBit r := by
    rw [Nat.testBit_zero]
    have htr : x.testBit r = decide ((x / 2 ^ r) % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hlt2 : (x / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (show (x / 2 ^ r) % 2 = 0 ∨ (x / 2 ^ r) % 2 = 1 by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htr]
    dsimp only [b]
    have hlt2 : (x / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show (x / 2 ^ r) % 2 = 0 ∨ (x / 2 ^ r) % 2 = 1 by omega) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hlow : (x % 2 ^ r).testBit (r - 1) = x.testBit (r - 1) := by
    rw [Nat.testBit_mod_two_pow]
    have hlt : r - 1 < r := by omega
    simp [hlt]
  rw [hsplit, fib_split_iff hr (Nat.mod_lt _ (by positivity)), hlow, hb0]
  simp only [hbfib, true_and]

private lemma collision_split (S : Finset ℕ) (P : ℕ → ℕ) (u r : ℕ) (hr : 1 ≤ r) :
    (S.filter (fun i => IsFibbinary (u * P i % 2 ^ (r + 1)))).card +
      ((S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
        (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)).card =
      (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).card := by
  have hunion :
      S.filter (fun i => IsFibbinary (u * P i % 2 ^ (r + 1))) ∪
      (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
        (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true) =
      S.filter (fun i => IsFibbinary (u * P i % 2 ^ r)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, fib_mod_succ_iff hr]
    cases (u * P i).testBit (r - 1) <;> cases (u * P i).testBit r <;> simp
  have hdisj : Disjoint
      (S.filter (fun i => IsFibbinary (u * P i % 2 ^ (r + 1))))
      ((S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
        (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := ((fib_mod_succ_iff hr).mp (Finset.mem_filter.mp hi1).2).2
    have h2 := (Finset.mem_filter.mp hi2).2
    rw [h2.1, h2.2] at h1
    exact Bool.noConfusion h1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma iterate_fifth {f : ℕ → ℕ} {k E : ℕ}
    (hstep : ∀ t : ℕ, t < 8 → 4 * f (k + t) ≤ 5 * f (k + t + 1) + E) :
    f k ≤ 6 * f (k + 8) + 5 * E := by
  have hind : ∀ m : ℕ, m ≤ 8 →
      4 ^ m * f k + 4 ^ m * E ≤ 5 ^ m * f (k + m) + 5 ^ m * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := Nat.mul_le_mul_left 4 (ih (by omega))
      have h2 := Nat.mul_le_mul_left (5 ^ m) (hstep m (by omega))
      rw [show k + (m + 1) = k + m + 1 by omega, pow_succ, pow_succ]
      linarith
  have h8 := hind 8 le_rfl
  norm_num at h8
  omega

private lemma iterate_first_byte {f : ℕ → ℕ} {E : ℕ}
    (h3 : 2 * f 3 ≤ 3 * f 4 + E)
    (h4 : 4 * f 4 ≤ 5 * f 5 + E)
    (h5 : 39 * f 5 ≤ 50 * f 6 + E)
    (hrest : ∀ t : ℕ, t < 4 → 4 * f (6 + t) ≤ 5 * f (6 + t + 1) + E) :
    f 3 ≤ 6 * f 10 + 5 * E := by
  have hind : ∀ m : ℕ, m ≤ 4 →
      4 ^ m * f 6 + 4 ^ m * E ≤ 5 ^ m * f (6 + m) + 5 ^ m * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := Nat.mul_le_mul_left 4 (ih (by omega))
      have h2 := Nat.mul_le_mul_left (5 ^ m) (hrest m (by omega))
      rw [show 6 + (m + 1) = 6 + m + 1 by omega, pow_succ, pow_succ]
      linarith
  have h6 := hind 4 le_rfl
  norm_num at h6
  omega

private lemma start_fib {v P : ℕ} (hv : Odd v) (hmod : P % 4 = v % 4) :
    IsFibbinary (v * P % 4) ∧ IsFibbinary (v * P % 8) := by
  have hvm : v % 4 = 1 ∨ v % 4 = 3 := by
    have := Nat.odd_iff.mp hv
    omega
  have hprod : (v * P) % 4 = 1 := by
    rw [Nat.mul_mod, hmod]
    rcases hvm with h | h
    · rw [h]
    · rw [h]
  have h4 : IsFibbinary (v * P % 4) := by rw [hprod]; unfold IsFibbinary; decide
  have h8 : IsFibbinary (v * P % 8) := by
    have hmod8 : v * P % 8 = 1 ∨ v * P % 8 = 5 := by omega
    rcases hmod8 with h | h <;> (rw [h]; unfold IsFibbinary; decide)
  exact ⟨h4, h8⟩

private lemma geom_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range k, 6 ^ j * 5 ^ (k - j) ≤ 5 * 6 ^ k := by
  have hid : (∑ j ∈ Finset.range k, 6 ^ j * 5 ^ (k - j)) + 5 * 5 ^ k = 5 * 6 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul]
      simp_rw [show ∀ j : ℕ, 6 ^ (j + 1) * 5 ^ (k - j) = 6 * (6 ^ j * 5 ^ (k - j)) from
        fun j => by rw [pow_succ']; ring]
      rw [← Finset.mul_sum, pow_succ, pow_succ]
      nlinarith only [congrArg (6 * ·) ih]
  omega

private lemma pow_six_sum_le (L : ℕ) :
    ∑ t ∈ Finset.range L, 6 ^ t ≤ 6 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma telescope {f g : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ j : ℕ, j < M → f (8 * j + 2) ≤ 6 * f (8 * (j + 1) + 2) + g j) :
    ∀ m : ℕ, m ≤ M → f 2 ≤ 6 ^ m * f (8 * m + 2) + ∑ j ∈ Finset.range m, 6 ^ j * g j := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (6 ^ m) (hstep m (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    linarith

end Helpers

/-- `H1` and `H2` imply the full A266191 permutation conjecture. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266191.main := by
  intro h₁ h₂
  have hsup := supply_of_linear h₁
  refine ⟨injection, fun k hk => ?_⟩
  let u := k.divMaxPow 2
  have hu_odd : Odd u := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega : k ≠ 0)
    omega)
  have hu_mod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu_odd
    omega
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  let L := Nat.log 256 u + 1
  obtain ⟨C, hC_raw⟩ := h₂ u hu_odd
  have hC : ∀ d r : ℕ, 3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
      let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
      let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
      let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
      if r = 3 then 3 * B.card ≤ T.card + C * 5 ^ d
      else if r = 5 then 50 * B.card ≤ 11 * T.card + C * 5 ^ d
      else 5 * B.card ≤ T.card + C * 5 ^ (d - (r - 2) / 8) := by
    intro d r hrlo hrhi
    have hS_eq :
        (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4) =
        (Finset.range (16 ^ d)).filter
          (fun i => P i < 256 ^ d ∧ (if u % 4 = 1 then i % 3 = 1 else i % 3 ≠ 1)) := by
      ext i
      simp only [Finset.mem_filter, P, pair_mod_four]
      rcases hu_mod with hu1 | hu3
      · by_cases hi1 : i % 3 = 1 <;> simp [hu1, hi1]
      · by_cases hi1 : i % 3 = 1 <;> simp [hu3, hi1]
    dsimp only
    rw [hS_eq]
    exact hC_raw d r hrlo hrhi
  let K := k * 6 ^ L + 5 * C * (5 + 6 ^ L) + 1
  obtain ⟨d, hd⟩ := hsup (u % 4) hu_mod K
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
  change K * 6 ^ d < S.card at hd
  let f : ℕ → ℕ := fun r => (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).card
  have hf2 : f 2 = S.card := by
    unfold f
    rw [Finset.filter_true_of_mem]
    intro i hi
    have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (start_fib hu_odd hmod).1
  have hf3 : f 3 = S.card := by
    unfold f
    rw [Finset.filter_true_of_mem]
    intro i hi
    have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using (start_fib hu_odd hmod).2
  have hbyte : ∀ j : ℕ, j < d + L →
      f (8 * j + 2) ≤ 6 * f (8 * (j + 1) + 2) + 5 * C * 5 ^ (d - j) := by
    intro j hj
    let E := C * 5 ^ (d - j)
    have hE_eq : 5 * C * 5 ^ (d - j) = 5 * E := by dsimp [E]; ring
    by_cases hj0 : j = 0
    · subst hj0
      have h3_step : 2 * f 3 ≤ 3 * f 4 + E := by
        have hcoll := hC d 3 (by decide) (by omega)
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ 3))).filter
          (fun i => (u * P i).testBit (3 - 1) = true ∧ (u * P i).testBit 3 = true)
        change (if (3 : ℕ) = 3 then 3 * B.card ≤ f 3 + C * 5 ^ d
          else if (3 : ℕ) = 5 then 50 * B.card ≤ 11 * f 3 + C * 5 ^ d
          else 5 * B.card ≤ f 3 + C * 5 ^ (d - (3 - 2) / 8)) at hcoll
        rw [if_pos rfl] at hcoll
        have hspl := collision_split S P u 3 (by decide)
        change f 4 + B.card = f 3 at hspl
        dsimp only [E]; rw [Nat.sub_zero]; omega
      have h4_step : 4 * f 4 ≤ 5 * f 5 + E := by
        have hcoll := hC d 4 (by decide) (by omega)
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ 4))).filter
          (fun i => (u * P i).testBit (4 - 1) = true ∧ (u * P i).testBit 4 = true)
        change (if (4 : ℕ) = 3 then 3 * B.card ≤ f 4 + C * 5 ^ d
          else if (4 : ℕ) = 5 then 50 * B.card ≤ 11 * f 4 + C * 5 ^ d
          else 5 * B.card ≤ f 4 + C * 5 ^ (d - (4 - 2) / 8)) at hcoll
        rw [if_neg (by decide), if_neg (by decide), show (4 - 2) / 8 = 0 by decide] at hcoll
        have hspl := collision_split S P u 4 (by decide)
        change f 5 + B.card = f 4 at hspl
        dsimp only [E]; omega
      have h5_step : 39 * f 5 ≤ 50 * f 6 + E := by
        have hcoll := hC d 5 (by decide) (by omega)
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ 5))).filter
          (fun i => (u * P i).testBit (5 - 1) = true ∧ (u * P i).testBit 5 = true)
        change (if (5 : ℕ) = 3 then 3 * B.card ≤ f 5 + C * 5 ^ d
          else if (5 : ℕ) = 5 then 50 * B.card ≤ 11 * f 5 + C * 5 ^ d
          else 5 * B.card ≤ f 5 + C * 5 ^ (d - (5 - 2) / 8)) at hcoll
        rw [if_neg (by decide), if_pos rfl] at hcoll
        have hspl := collision_split S P u 5 (by decide)
        change f 6 + B.card = f 5 at hspl
        dsimp only [E]; rw [Nat.sub_zero]; omega
      have hrest : ∀ t : ℕ, t < 4 → 4 * f (6 + t) ≤ 5 * f (6 + t + 1) + E := by
        intro t ht
        let r := 6 + t
        have hrlo : 3 ≤ r := by dsimp [r]; omega
        have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, L]; omega
        have hne3 : r ≠ 3 := by dsimp [r]; omega
        have hne5 : r ≠ 5 := by dsimp [r]; omega
        have hdiv : (r - 2) / 8 = 0 := by dsimp [r]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 3 * B.card ≤ f r + C * 5 ^ d
          else if r = 5 then 50 * B.card ≤ 11 * f r + C * 5 ^ d
          else 5 * B.card ≤ f r + C * 5 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, if_neg hne5, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change f (r + 1) + B.card = f r at hspl
        change 4 * f r ≤ 5 * f (r + 1) + E
        omega
      have hiter := iterate_first_byte h3_step h4_step h5_step hrest
      rw [show 8 * 0 + 2 = 2 by decide, show 8 * (0 + 1) + 2 = 10 by decide, hf2, ← hf3, hE_eq]
      exact hiter
    · let k0 := 8 * j + 2
      have hstep : ∀ t : ℕ, t < 8 → 4 * f (k0 + t) ≤ 5 * f (k0 + t + 1) + E := by
        intro t ht
        let r := k0 + t
        have hrlo : 3 ≤ r := by dsimp [r, k0]; omega
        have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, k0]; omega
        have hne3 : r ≠ 3 := by dsimp [r, k0]; omega
        have hne5 : r ≠ 5 := by dsimp [r, k0]; omega
        have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 3 * B.card ≤ f r + C * 5 ^ d
          else if r = 5 then 50 * B.card ≤ 11 * f r + C * 5 ^ d
          else 5 * B.card ≤ f r + C * 5 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, if_neg hne5, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change f (r + 1) + B.card = f r at hspl
        change 4 * f r ≤ 5 * f (r + 1) + E
        omega
      have hiter := iterate_fifth hstep
      rw [show k0 + 8 = 8 * (j + 1) + 2 by dsimp [k0]; omega] at hiter
      dsimp only [k0] at hiter
      rw [hE_eq]
      exact hiter
  have htele := telescope hbyte (d + L) le_rfl
  have hsum_err : ∑ j ∈ Finset.range (d + L), 6 ^ j * (5 * C * 5 ^ (d - j)) ≤
      5 * C * (5 + 6 ^ L) * 6 ^ d := by
    rw [Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range d, 6 ^ j * (5 * C * 5 ^ (d - j)) ≤
        5 * C * 5 * 6 ^ d := by
      have hfac : ∑ j ∈ Finset.range d, 6 ^ j * (5 * C * 5 ^ (d - j)) =
          5 * C * ∑ j ∈ Finset.range d, 6 ^ j * 5 ^ (d - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      calc 5 * C * ∑ j ∈ Finset.range d, 6 ^ j * 5 ^ (d - j)
          ≤ 5 * C * (5 * 6 ^ d) := Nat.mul_le_mul_left _ (geom_sum_le d)
        _ = 5 * C * 5 * 6 ^ d := by ring
    have hhigh : ∑ t ∈ Finset.range L, 6 ^ (d + t) * (5 * C * 5 ^ (d - (d + t))) ≤
        5 * C * 6 ^ L * 6 ^ d := by
      have hfac : ∑ t ∈ Finset.range L, 6 ^ (d + t) * (5 * C * 5 ^ (d - (d + t))) =
          5 * C * 6 ^ d * ∑ t ∈ Finset.range L, 6 ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.sub_eq_zero_of_le (Nat.le_add_right d t), pow_zero, mul_one, pow_add]
        ring
      rw [hfac]
      calc 5 * C * 6 ^ d * ∑ t ∈ Finset.range L, 6 ^ t
          ≤ 5 * C * 6 ^ d * 6 ^ L := Nat.mul_le_mul_left _ (pow_six_sum_le L)
        _ = 5 * C * 6 ^ L * 6 ^ d := by ring
    linarith
  let M := 8 * (d + L) + 2
  let Hits := S.filter (fun i => IsFibbinary (u * P i))
  have htop_eq : f M = Hits.card := by
    unfold f Hits
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hf⟩
      have hPi : P i < 256 ^ d := (Finset.mem_filter.mp hi).2.1
      have hu_lt : u < 256 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 256) u
      have hmul : u * P i < 256 ^ (d + L) := by
        rw [pow_add, mul_comm (256 ^ d)]
        exact Nat.mul_lt_mul'' hu_lt hPi
      have hpow : 2 ^ M = 4 * 256 ^ (d + L) := by
        dsimp only [M]
        rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
        ring
      rw [Nat.mod_eq_of_lt (by omega)] at hf
      exact ⟨hi, hf⟩
    · rintro ⟨hi, hf⟩
      have hPi : P i < 256 ^ d := (Finset.mem_filter.mp hi).2.1
      have hu_lt : u < 256 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 256) u
      have hmul : u * P i < 256 ^ (d + L) := by
        rw [pow_add, mul_comm (256 ^ d)]
        exact Nat.mul_lt_mul'' hu_lt hPi
      have hpow : 2 ^ M = 4 * 256 ^ (d + L) := by
        dsimp only [M]
        rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
        ring
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨hi, hf⟩
  have hmain : S.card ≤ 6 ^ (d + L) * Hits.card + 5 * C * (5 + 6 ^ L) * 6 ^ d := by
    have h1 := htele.trans (Nat.add_le_add_left hsum_err _)
    rw [hf2] at h1
    change S.card ≤ 6 ^ (d + L) * f M + _ at h1
    rwa [htop_eq] at h1
  have hk_lt : k < Hits.card := by
    by_contra! hle
    have h1 : 6 ^ (d + L) * Hits.card ≤ 6 ^ (d + L) * k := Nat.mul_le_mul_left _ hle
    have hpow : 6 ^ (d + L) = 6 ^ d * 6 ^ L := pow_add 6 d L
    have hbound : S.card ≤ K * 6 ^ d := by
      calc S.card
          ≤ 6 ^ (d + L) * k + 5 * C * (5 + 6 ^ L) * 6 ^ d := by omega
        _ = (k * 6 ^ L + 5 * C * (5 + 6 ^ L)) * 6 ^ d := by rw [hpow]; ring
        _ ≤ (k * 6 ^ L + 5 * C * (5 + 6 ^ L) + 1) * 6 ^ d :=
            Nat.mul_le_mul_right _ (by omega)
        _ = K * 6 ^ d := rfl
    omega
  have hsub : Hits ⊆ (Finset.range (16 ^ d)).filter
      (fun i => IsFibbinary (k * (a (i + 2) * a (i + 3)))) := by
    intro i hi
    obtain ⟨hiS, hfib⟩ := Finset.mem_filter.mp hi
    have hiR := (Finset.mem_filter.mp hiS).1
    refine Finset.mem_filter.mpr ⟨hiR, ?_⟩
    have hspec_k := Nat.pow_padicValNat_mul_divMaxPow 2 k
    have hspec_p := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2) * a (i + 3))
    have heq : k * (a (i + 2) * a (i + 3)) =
        (u * P i) * 2 ^ (padicValNat 2 k + padicValNat 2 (a (i + 2) * a (i + 3))) := by
      calc k * (a (i + 2) * a (i + 3))
          = (2 ^ padicValNat 2 k * u) *
              (2 ^ padicValNat 2 (a (i + 2) * a (i + 3)) * P i) := by
              rw [hspec_k, hspec_p]
        _ = (u * P i) * (2 ^ padicValNat 2 k *
              2 ^ padicValNat 2 (a (i + 2) * a (i + 3))) := by ring
        _ = (u * P i) * 2 ^ (padicValNat 2 k + padicValNat 2 (a (i + 2) * a (i + 3))) := by
              rw [pow_add]
    rw [heq, fib_scale]
    exact hfib
  have hcard : k < ((Finset.range (16 ^ d)).filter
      (fun i => IsFibbinary (k * (a (i + 2) * a (i + 3))))).card :=
    lt_of_lt_of_le hk_lt (Finset.card_le_card hsub)
  exact occurs (force_hit (by omega) hcard)

end OMA.R_oeis_a266191_R23
