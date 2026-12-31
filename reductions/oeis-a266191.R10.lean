import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# A266191. Factorized three-hypothesis root reduction: linear sum + 5/11 × 11/20 single-bit caps

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.S_oeis_a266191.main` (the full permutation conjecture).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571), R1.H1.R1.H1.R1 (#400372), and R2.H3.R1 (#400074).
License: Apache 2.0.

This standalone pure-`ℕ` root reduction proves the **entire** OEIS A266191 permutation
conjecture (injectivity together with both odd and even surjectivity) from three ultra-clean
single-event hypotheses — completely eliminating ALL 2-bit joint collision events, ALL
`0`-ending next-bit conditions, ALL `Nat.log 2`/`divMaxPow 2` growth hypotheses, ALL
`P i % 4` congruences, and ALL `∀ d ≥ D` eventual quantifiers, while achieving **≥ 5 percentage
points of safety margin above uniform** on every single bit condition:
- `H1`: On arbitrarily large scales `d`, the plain linear sum of the first `11^d` terms
  satisfies `2 * ∑_{i < 11^d} a (i + 2) ≤ d * (11^d / 3) * 2^(7 * d / 2)`.
- `H2` (1-ending prefix cap — independent of bit `r`): over period-3 index classes
  (`i % 3 = 1` vs `i % 3 ≠ 1`), the fraction of fibbinary prefixes `u * P i % 2^r` ending in
  bit `r - 1 = 1` is at most `8/11 ≈ 72.7%` at `r = 3` (uniform `50%`) and at most `5/11 ≈ 45.45%`
  for `r ≥ 4` (uniform `≤ 40%`, limit `(3 - √5)/2 ≈ 38.20%`).
- `H3` (Uniform `+5%`-slack conditional next-bit cap — NO `if r = 3` split, NO `0`-ending cap):
  among `1`-ended fibbinary prefixes `T1`, at most `11/20 = 55%` have next bit `r = 1`
  (uniform `50%`, five times the `+1%` margin of earlier `51%` reductions!).

By `(8/11) * (11/20) = 2/5` (`r = 3`) and `(5/11) * (11/20) = 1/4` (`r ≥ 4`), `H2` and `H3`
multiply cleanly to the exact `40%`/`25%` collision bounds, while `H1` via the tangent-line
inequality produces `> K * 10^d` small products in both residue classes. All three hypotheses
remain open.
-/

namespace OMA.R_oeis_a266191_R10

open OMA.S_oeis_a266191
open Classical

/-- Cofinal plain linear first-moment bound directly on `a (i + 2)` over `11^d` terms. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    2 * (∑ i ∈ Finset.range (11 ^ d), a (i + 2)) ≤ d * (11 ^ d / 3) * 2 ^ (7 * d / 2)

/-- 1-ending prefix cap over period-3 index classes (`≤ 8/11` at `r = 3`, `≤ 5/11` for `r ≥ 4`),
independent of bit `r`. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d r : ℕ,
    3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter
      (fun i => P i < 256 ^ d ∧ (if u % 4 = 1 then i % 3 = 1 else i % 3 ≠ 1))
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let T1 := T.filter (fun i => (u * P i).testBit (r - 1) = true)
    if r = 3 then 11 * T1.card ≤ 8 * T.card + C * 9 ^ d
    else 11 * T1.card ≤ 5 * T.card + C * 9 ^ (d - (r - 2) / 8)

/-- Uniform `+5%`-slack conditional next-bit cap (`≤ 11/20 = 55%` vs uniform `50%`) among
`1`-ended fibbinary prefixes `T1`, with no `r = 3` case split and no `0`-ending condition. -/
def H3 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d r : ℕ,
    3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter
      (fun i => P i < 256 ^ d ∧ (if u % 4 = 1 then i % 3 = 1 else i % 3 ≠ 1))
    let T1 := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)
    let B := T1.filter (fun i => (u * P i).testBit r = true)
    20 * B.card ≤ 11 * T1.card + C * 9 ^ (d - (r - 2) / 8)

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

private lemma cesaro_of_linear {d : ℕ}
    (hlin : 2 * (∑ i ∈ Finset.range (11 ^ d), a (i + 2)) ≤ d * (11 ^ d / 3) * 2 ^ (7 * d / 2)) :
    4 * (∑ k ∈ Finset.range (11 ^ d / 3), Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤
      15 * d * (11 ^ d / 3) ∧
    4 * (∑ k ∈ Finset.range (11 ^ d / 3),
      (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤
      30 * d * (11 ^ d / 3) := by
  let M := 11 ^ d / 3
  let L := 7 * d / 2
  have h2L : 2 * L ≤ 7 * d := by dsimp only [L]; omega
  have hsum1_le : ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 ≤
      ∑ i ∈ Finset.range (11 ^ d), a (i + 2) := by
    calc ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2
        ≤ ∑ k ∈ Finset.range M, a (3 * k + 2) :=
          Finset.sum_le_sum fun k _ => divMaxPow_le _
      _ = ∑ i ∈ (Finset.range M).image (fun k => 3 * k), a (i + 2) := by
          rw [Finset.sum_image (fun x _ y _ h => by omega)]
      _ ≤ ∑ i ∈ Finset.range (11 ^ d), a (i + 2) :=
          Finset.sum_le_sum_of_subset fun i hi => by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
            have hk' := Finset.mem_range.mp hk
            exact Finset.mem_range.mpr (by dsimp only [M] at hk'; omega)
  have hsum3_le : ∑ k ∈ Finset.range M,
      ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) ≤
      ∑ i ∈ Finset.range (11 ^ d), a (i + 2) := by
    let A := (Finset.range M).image (fun k => 3 * k + 1)
    let B := (Finset.range M).image (fun k => 3 * k + 2)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hiA
      obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp hiB
      omega
    have hsub : A ∪ B ⊆ Finset.range (11 ^ d) := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiA | hiB
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hiA
        have hk' := Finset.mem_range.mp hk
        exact Finset.mem_range.mpr (by dsimp only [M] at hk'; omega)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hiB
        have hk' := Finset.mem_range.mp hk
        exact Finset.mem_range.mpr (by dsimp only [M] at hk'; omega)
    calc ∑ k ∈ Finset.range M, ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2)
        ≤ ∑ k ∈ Finset.range M, (a (3 * k + 3) + a (3 * k + 4)) :=
          Finset.sum_le_sum fun k _ => Nat.add_le_add (divMaxPow_le _) (divMaxPow_le _)
      _ = (∑ k ∈ Finset.range M, a (3 * k + 3)) + (∑ k ∈ Finset.range M, a (3 * k + 4)) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ A, a (i + 2)) + (∑ i ∈ B, a (i + 2)) := by
          congr 1
          · rw [Finset.sum_image (fun x _ y _ h => by omega)]
          · rw [Finset.sum_image (fun x _ y _ h => by omega)]
      _ = ∑ i ∈ A ∪ B, a (i + 2) := (Finset.sum_union hdisj).symm
      _ ≤ ∑ i ∈ Finset.range (11 ^ d), a (i + 2) := Finset.sum_le_sum_of_subset hsub
  have h1_log : 2 * 2 ^ L * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤
      2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range M, 2 * 2 ^ L * Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)
        ≤ ∑ k ∈ Finset.range M, (2 * L * 2 ^ L + (a (3 * k + 2)).divMaxPow 2) :=
          Finset.sum_le_sum fun k _ => two_pow_mul_log_le L _
      _ = (∑ _k ∈ Finset.range M, 2 * L * 2 ^ L) +
            ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := Finset.sum_add_distrib
      _ = 2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm M]
  have h3_log : 2 * 2 ^ L * (∑ k ∈ Finset.range M,
      (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤
      4 * L * 2 ^ L * M + ∑ k ∈ Finset.range M,
        ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range M, 2 * 2 ^ L *
          (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))
        ≤ ∑ k ∈ Finset.range M,
            (4 * L * 2 ^ L + ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have ha := two_pow_mul_log_le L ((a (3 * k + 3)).divMaxPow 2)
          have hb := two_pow_mul_log_le L ((a (3 * k + 4)).divMaxPow 2)
          linarith
      _ = (∑ _k ∈ Finset.range M, 4 * L * 2 ^ L) +
            ∑ k ∈ Finset.range M, ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) :=
          Finset.sum_add_distrib
      _ = 4 * L * 2 ^ L * M +
            ∑ k ∈ Finset.range M, ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm M]
  have h2L_M : 4 * L * 2 ^ L * M ≤ 14 * (d * M * 2 ^ L) := by
    calc 4 * L * 2 ^ L * M = (2 * L) * (2 * M * 2 ^ L) := by ring
      _ ≤ (7 * d) * (2 * M * 2 ^ L) := Nat.mul_le_mul_right _ h2L
      _ = 14 * (d * M * 2 ^ L) := by ring
  have hpow_pos : 0 < 2 ^ L := by positivity
  constructor
  · have hcomb : 2 ^ L * (4 * ∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤
        2 ^ L * (15 * d * M) := by
      have hlin' : 2 * ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 ≤ d * M * 2 ^ L :=
        (Nat.mul_le_mul_left 2 hsum1_le).trans hlin
      have hL1 : 2 ^ L * (4 * ∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) =
          2 * (2 * 2 ^ L * ∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) := by ring
      have hR1 : 2 ^ L * (15 * d * M) = 15 * (d * M * 2 ^ L) := by ring
      have h4L1 : 2 * (2 * L * 2 ^ L * M) = 4 * L * 2 ^ L * M := by ring
      rw [hL1, hR1]
      linarith
    exact Nat.le_of_mul_le_mul_left hcomb hpow_pos
  · have hcomb : 2 ^ L * (4 * ∑ k ∈ Finset.range M,
        (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤
        2 ^ L * (30 * d * M) := by
      have hlin' : 2 * ∑ k ∈ Finset.range M,
          ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) ≤ d * M * 2 ^ L :=
        (Nat.mul_le_mul_left 2 hsum3_le).trans hlin
      have hL3 : 2 ^ L * (4 * ∑ k ∈ Finset.range M,
            (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) =
          2 * (2 * 2 ^ L * ∑ k ∈ Finset.range M,
            (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) := by ring
      have hR3 : 2 ^ L * (30 * d * M) = 30 * (d * M * 2 ^ L) := by ring
      rw [hL3, hR3]
      linarith [Nat.zero_le (d * M * 2 ^ L)]
    exact Nat.le_of_mul_le_mul_left hcomb hpow_pos

private lemma supply_of_linear (h₁ : H1) :
    let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
    ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ K : ℕ, ∃ d : ℕ,
      K * 10 ^ d < ((Finset.range (16 ^ d)).filter
        (fun i => P i < 256 ^ d ∧ P i % 4 = r)).card := by
  dsimp only
  intro r hr K
  let B := max 4 (1000 * K + 20)
  obtain ⟨d, hdB, hlin⟩ := h₁ B
  have hd4 : 4 ≤ d := le_trans (le_max_left _ _) hdB
  have hdK : 1000 * K + 20 ≤ d := le_trans (le_max_right _ _) hdB
  obtain ⟨hsum1, hsum3⟩ := cesaro_of_linear hlin
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = r)
  let M := 11 ^ d / 3
  have hM_ge : 4880 ≤ M := by
    have h11 : 14641 ≤ 11 ^ d := by
      calc 14641 = 11 ^ 4 := by decide
        _ ≤ 11 ^ d := Nat.pow_le_pow_right (by decide) hd4
    dsimp only [M]; omega
  have h3M : 11 ^ d ≤ 3 * M + 2 := by dsimp only [M]; omega
  have h11_big : 96 * (K * 10 ^ d) + 6 < 11 ^ d := by
    have hbern := bernoulli_eleven_ten d
    have h10pos : 10 ≤ 10 ^ d := by
      calc 10 = 10 ^ 1 := by decide
        _ ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : (1000 * K + 30) * 10 ^ d ≤ 10 * 11 ^ d := by
      calc (1000 * K + 30) * 10 ^ d ≤ (10 + d) * 10 ^ d := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 10 * 11 ^ d := hbern
    have hlt10 : 10 * (96 * (K * 10 ^ d) + 6) < (1000 * K + 30) * 10 ^ d := by
      nlinarith
    omega
  have h11_16 : 11 ^ d + 3 < 16 ^ d := eleven_lt_sixteen hd4
  have hP_eq : ∀ i : ℕ, P i = (a (i + 2)).divMaxPow 2 * (a (i + 3)).divMaxPow 2 := fun i =>
    divMaxPow_mul (a_pos (by omega)) (a_pos (by omega))
  refine ⟨d, ?_⟩
  change K * 10 ^ d < S.card
  rcases hr with rfl | rfl
  · let Good := (Finset.range M).filter (fun k => P (3 * k + 1) < 256 ^ d)
    let Bad := (Finset.range M).filter (fun k => ¬ P (3 * k + 1) < 256 ^ d)
    have hsplit : Good.card + Bad.card = M := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hsub : Good.image (fun k => 3 * k + 1) ⊆ S := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hkM, hPlt⟩ := Finset.mem_filter.mp hk
      have hkM' : k < M := Finset.mem_range.mp hkM
      have hi16 : 3 * k + 1 < 16 ^ d := by dsimp only [M] at hkM'; omega
      have hmod1 : P (3 * k + 1) % 4 = 1 := by
        rw [hP_eq, Nat.mul_mod,
          oddPart_a_mod_four (3 * k + 1 + 2) (by omega),
          oddPart_a_mod_four (3 * k + 1 + 3) (by omega)]
        have hm1 : (3 * k + 1 + 2) % 3 = 0 := by omega
        have hm2 : (3 * k + 1 + 3) % 3 = 1 := by omega
        simp [hm1, hm2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi16, hPlt, hmod1⟩
    have hGood_le : Good.card ≤ S.card := by
      have hinj : Set.InjOn (fun k => 3 * k + 1) (Good : Set ℕ) := fun x _ y _ h => by
        dsimp only at h; omega
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hBad_sum : (8 * d - 1) * Bad.card ≤
        ∑ k ∈ Finset.range M,
          (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)) := by
      calc (8 * d - 1) * Bad.card
          = ∑ _k ∈ Bad, (8 * d - 1) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ Bad,
              (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)) := by
              apply Finset.sum_le_sum
              intro k hk
              have hge : 256 ^ d ≤ P (3 * k + 1) := by
                have := (Finset.mem_filter.mp hk).2
                omega
              rw [hP_eq] at hge
              exact log_pair_lower hge
        _ ≤ ∑ k ∈ Finset.range M,
              (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h4Bad : (32 * d - 4) * Bad.card ≤ 30 * d * M := by
      have h1 : 4 * ((8 * d - 1) * Bad.card) ≤ 30 * d * M :=
        (Nat.mul_le_mul_left 4 hBad_sum).trans hsum3
      have h4eq : 4 * ((8 * d - 1) * Bad.card) = (32 * d - 4) * Bad.card := by
        rw [← mul_assoc]
        congr 1
        omega
      rwa [h4eq] at h1
    have h32Good : M ≤ 32 * Good.card := by
      have hmul : (32 * d - 4) * Good.card + (32 * d - 4) * Bad.card = (32 * d - 4) * M := by
        rw [← mul_add, hsplit]
      have hstep : d * M ≤ 32 * d * Good.card := by
        have h1 : (2 * d - 4) * M ≤ (32 * d - 4) * Good.card := by
          have : (2 * d - 4) * M + 30 * d * M = (32 * d - 4) * M := by
            rw [← add_mul]; congr 1; omega
          omega
        have h2 : d * M ≤ (2 * d - 4) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (32 * d - 4) * Good.card ≤ 32 * d * Good.card :=
          Nat.mul_le_mul_right Good.card (by omega)
        omega
      exact Nat.le_of_mul_le_mul_left (show d * M ≤ d * (32 * Good.card) by linarith) (by omega)
    omega
  · let GoodA := (Finset.range (M - 1)).filter (fun k => P (3 * k) < 256 ^ d)
    let BadA := (Finset.range (M - 1)).filter (fun k => ¬ P (3 * k) < 256 ^ d)
    let GoodB := (Finset.range (M - 1)).filter (fun k => P (3 * k + 2) < 256 ^ d)
    let BadB := (Finset.range (M - 1)).filter (fun k => ¬ P (3 * k + 2) < 256 ^ d)
    have hsplitA : GoodA.card + BadA.card = M - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hsplitB : GoodB.card + BadB.card = M - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
    have hsubA : GoodA.image (fun k => 3 * k) ⊆ S := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hkM, hPlt⟩ := Finset.mem_filter.mp hk
      have hkM' : k < M - 1 := Finset.mem_range.mp hkM
      have hi16 : 3 * k < 16 ^ d := by dsimp only [M] at hkM'; omega
      have hmod3 : P (3 * k) % 4 = 3 := by
        rw [hP_eq, Nat.mul_mod,
          oddPart_a_mod_four (3 * k + 2) (by omega),
          oddPart_a_mod_four (3 * k + 3) (by omega)]
        have hm1 : (3 * k + 2) % 3 = 2 := by omega
        have hm2 : (3 * k + 3) % 3 = 0 := by omega
        simp [hm1, hm2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi16, hPlt, hmod3⟩
    have hsubB : GoodB.image (fun k => 3 * k + 2) ⊆ S := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hkM, hPlt⟩ := Finset.mem_filter.mp hk
      have hkM' : k < M - 1 := Finset.mem_range.mp hkM
      have hi16 : 3 * k + 2 < 16 ^ d := by dsimp only [M] at hkM'; omega
      have hmod3 : P (3 * k + 2) % 4 = 3 := by
        rw [hP_eq, Nat.mul_mod,
          oddPart_a_mod_four (3 * k + 2 + 2) (by omega),
          oddPart_a_mod_four (3 * k + 2 + 3) (by omega)]
        have hm1 : (3 * k + 2 + 2) % 3 = 1 := by omega
        have hm2 : (3 * k + 2 + 3) % 3 = 2 := by omega
        simp [hm1, hm2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi16, hPlt, hmod3⟩
    have hdisj : Disjoint (GoodA.image (fun k => 3 * k)) (GoodB.image (fun k => 3 * k + 2)) := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hiA
      obtain ⟨k2, _, heq⟩ := Finset.mem_image.mp hiB
      omega
    have hGood_le : GoodA.card + GoodB.card ≤ S.card := by
      have hinjA : Set.InjOn (fun k => 3 * k) (GoodA : Set ℕ) := fun x _ y _ h => by
        dsimp only at h; omega
      have hinjB : Set.InjOn (fun k => 3 * k + 2) (GoodB : Set ℕ) := fun x _ y _ h => by
        dsimp only at h; omega
      rw [← Finset.card_image_of_injOn hinjA, ← Finset.card_image_of_injOn hinjB,
        ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsubA hsubB)
    let L1 : ℕ → ℕ := fun k => Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)
    let L3a : ℕ → ℕ := fun k => Nat.log 2 ((a (3 * k + 3)).divMaxPow 2)
    let L3b : ℕ → ℕ := fun k => Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)
    have hBadA_sum : (8 * d - 1) * BadA.card ≤ ∑ k ∈ Finset.range (M - 1), (L1 k + L3a k) := by
      calc (8 * d - 1) * BadA.card
          = ∑ _k ∈ BadA, (8 * d - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ BadA, (L1 k + L3a k) := by
              apply Finset.sum_le_sum
              intro k hk
              have hge : 256 ^ d ≤ P (3 * k) := by
                have := (Finset.mem_filter.mp hk).2
                omega
              rw [hP_eq] at hge
              exact log_pair_lower hge
        _ ≤ ∑ k ∈ Finset.range (M - 1), (L1 k + L3a k) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hBadB_sum : (8 * d - 1) * BadB.card ≤ ∑ k ∈ Finset.range (M - 1), (L3b k + L1 (k + 1)) := by
      calc (8 * d - 1) * BadB.card
          = ∑ _k ∈ BadB, (8 * d - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ BadB, (L3b k + L1 (k + 1)) := by
              apply Finset.sum_le_sum
              intro k hk
              have hge : 256 ^ d ≤ P (3 * k + 2) := by
                have := (Finset.mem_filter.mp hk).2
                omega
              rw [hP_eq] at hge
              simpa only [L3b, L1, show 3 * k + 2 + 2 = 3 * k + 4 by omega,
                show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega] using log_pair_lower hge
        _ ≤ ∑ k ∈ Finset.range (M - 1), (L3b k + L1 (k + 1)) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hL1_lo : ∑ k ∈ Finset.range (M - 1), L1 k ≤ ∑ k ∈ Finset.range M, L1 k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hL1_hi : ∑ k ∈ Finset.range (M - 1), L1 (k + 1) ≤ ∑ k ∈ Finset.range M, L1 k := by
      have hMsucc : M = (M - 1) + 1 := by omega
      conv_rhs => rw [hMsucc, Finset.sum_range_succ']
      omega
    have hL3_sub : ∑ k ∈ Finset.range (M - 1), (L3a k + L3b k) ≤
        ∑ k ∈ Finset.range M, (L3a k + L3b k) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hBadAB_sum : (8 * d - 1) * (BadA.card + BadB.card) ≤
        2 * (∑ k ∈ Finset.range M, L1 k) + ∑ k ∈ Finset.range M, (L3a k + L3b k) := by
      have hadd := Nat.add_le_add hBadA_sum hBadB_sum
      rw [← mul_add, ← Finset.sum_add_distrib] at hadd
      have hrearr :
          ∑ k ∈ Finset.range (M - 1), (L1 k + L3a k + (L3b k + L1 (k + 1))) =
          (∑ k ∈ Finset.range (M - 1), L1 k) + (∑ k ∈ Finset.range (M - 1), L1 (k + 1)) +
            ∑ k ∈ Finset.range (M - 1), (L3a k + L3b k) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by omega
      rw [hrearr] at hadd
      omega
    have h4Bad : (32 * d - 4) * (BadA.card + BadB.card) ≤ 60 * d * M := by
      have h1 : 4 * ((8 * d - 1) * (BadA.card + BadB.card)) ≤ 60 * d * M := by
        have hmul := Nat.mul_le_mul_left 4 hBadAB_sum
        change 4 * (∑ k ∈ Finset.range M, L1 k) ≤ 15 * d * M at hsum1
        change 4 * (∑ k ∈ Finset.range M, (L3a k + L3b k)) ≤ 30 * d * M at hsum3
        linarith
      have h4eq : 4 * ((8 * d - 1) * (BadA.card + BadB.card)) =
          (32 * d - 4) * (BadA.card + BadB.card) := by
        rw [← mul_assoc]
        congr 1
        omega
      rwa [h4eq] at h1
    have h32Good : M ≤ 32 * (GoodA.card + GoodB.card) := by
      have hmul : (32 * d - 4) * (GoodA.card + GoodB.card) +
          (32 * d - 4) * (BadA.card + BadB.card) = (32 * d - 4) * (2 * (M - 1)) := by
        rw [← mul_add]
        congr 1
        omega
      have h64M : 64 * d ≤ d * M := by
        rw [mul_comm d M]
        exact Nat.mul_le_mul_right d (show 64 ≤ M by omega)
      have hstep : d * M ≤ 32 * d * (GoodA.card + GoodB.card) := by
        have h1 : (32 * d - 4) * (2 * (M - 1)) + (64 * d - 8) = (64 * d - 8) * M := by
          have h2M : 2 * (M - 1) + 2 = 2 * M := by omega
          have hA : (32 * d - 4) * 2 = 64 * d - 8 := by omega
          calc (32 * d - 4) * (2 * (M - 1)) + (64 * d - 8)
              = (32 * d - 4) * (2 * (M - 1) + 2) := by rw [mul_add, hA]
            _ = (32 * d - 4) * (2 * M) := by rw [h2M]
            _ = (64 * d - 8) * M := by rw [← mul_assoc, hA]
        have h2 : (32 * d - 4) * (GoodA.card + GoodB.card) ≤
            32 * d * (GoodA.card + GoodB.card) :=
          Nat.mul_le_mul_right _ (by omega)
        have h64 : (64 * d - 8) * M + 8 * M = 64 * d * M := by
          rw [← add_mul]; congr 1; omega
        have h8M : 8 * M ≤ 2 * d * M := by
          exact Nat.mul_le_mul_right M (show 8 ≤ 2 * d by omega)
        have h64sub : 64 * d - 8 ≤ 64 * d := by omega
        have hdm : 60 * d * M + d * M + 2 * d * M + d * M = 64 * d * M := by ring
        linarith
      exact Nat.le_of_mul_le_mul_left
        (show d * M ≤ d * (32 * (GoodA.card + GoodB.card)) by linarith) (by omega)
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

private lemma iterate_quarter {f : ℕ → ℕ} {k E : ℕ}
    (hstep : ∀ t : ℕ, t < 8 → 3 * f (k + t) ≤ 4 * f (k + t + 1) + E) :
    f k ≤ 10 * f (k + 8) + 9 * E := by
  have hind : ∀ m : ℕ, m ≤ 8 →
      3 ^ m * f k + 3 ^ m * E ≤ 4 ^ m * f (k + m) + 4 ^ m * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := Nat.mul_le_mul_left 3 (ih (by omega))
      have h2 := Nat.mul_le_mul_left (4 ^ m) (hstep m (by omega))
      rw [show k + (m + 1) = k + m + 1 by omega, pow_succ, pow_succ]
      linarith
  have h8 := hind 8 le_rfl
  norm_num at h8
  omega

private lemma iterate_first_byte {f : ℕ → ℕ} {E : ℕ}
    (h3 : 3 * f 3 ≤ 5 * f 4 + E)
    (hrest : ∀ t : ℕ, t < 6 → 3 * f (4 + t) ≤ 4 * f (4 + t + 1) + E) :
    f 3 ≤ 10 * f 10 + 9 * E := by
  have hind : ∀ m : ℕ, m ≤ 6 →
      3 ^ m * f 4 + 3 ^ m * E ≤ 4 ^ m * f (4 + m) + 4 ^ m * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := Nat.mul_le_mul_left 3 (ih (by omega))
      have h2 := Nat.mul_le_mul_left (4 ^ m) (hrest m (by omega))
      rw [show 4 + (m + 1) = 4 + m + 1 by omega, pow_succ, pow_succ]
      linarith
  have h6 := hind 6 le_rfl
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
    ∑ j ∈ Finset.range k, 10 ^ j * 9 ^ (k - j) ≤ 9 * 10 ^ k := by
  have hid : (∑ j ∈ Finset.range k, 10 ^ j * 9 ^ (k - j)) + 9 * 9 ^ k = 9 * 10 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul]
      simp_rw [show ∀ j : ℕ, 10 ^ (j + 1) * 9 ^ (k - j) = 10 * (10 ^ j * 9 ^ (k - j)) from
        fun j => by rw [pow_succ']; ring]
      rw [← Finset.mul_sum, pow_succ, pow_succ]
      nlinarith only [congrArg (10 * ·) ih]
  omega

private lemma pow_ten_sum_le (L : ℕ) :
    ∑ t ∈ Finset.range L, 10 ^ t ≤ 10 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma telescope {f g : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ j : ℕ, j < M → f (8 * j + 2) ≤ 10 * f (8 * (j + 1) + 2) + g j) :
    ∀ m : ℕ, m ≤ M → f 2 ≤ 10 ^ m * f (8 * m + 2) + ∑ j ∈ Finset.range m, 10 ^ j * g j := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (10 ^ m) (hstep m (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    linarith

end Helpers

/-- `H1`, `H2`, and `H3` imply the full A266191 permutation conjecture. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a266191.main := by
  intro h₁ h₂ h₃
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
  obtain ⟨C₁, hC₁⟩ := h₂ u hu_odd
  obtain ⟨C₂, hC₂⟩ := h₃ u hu_odd
  let C := C₁ + C₂
  have hC : ∀ d r : ℕ, 3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
      let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
      let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
      let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
      if r = 3 then 5 * B.card ≤ 2 * T.card + C * 9 ^ d
      else 4 * B.card ≤ T.card + C * 9 ^ (d - (r - 2) / 8) := by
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
    let S' := (Finset.range (16 ^ d)).filter
      (fun i => P i < 256 ^ d ∧ (if u % 4 = 1 then i % 3 = 1 else i % 3 ≠ 1))
    let T := S'.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let T1 := T.filter (fun i => (u * P i).testBit (r - 1) = true)
    let T1' := S'.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)
    have hT1_eq : T1 = T1' := by
      ext i; simp only [T1, T1', T, Finset.mem_filter, and_assoc]
    have hB_eq :
        T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true) =
        T1'.filter (fun i => (u * P i).testBit r = true) := by
      ext i; simp only [T1', T, Finset.mem_filter, and_assoc]
    have h1 := hC₁ d r hrlo hrhi
    have h2 := hC₂ d r hrlo hrhi
    change (if r = 3 then 11 * T1.card ≤ 8 * T.card + C₁ * 9 ^ d
      else 11 * T1.card ≤ 5 * T.card + C₁ * 9 ^ (d - (r - 2) / 8)) at h1
    change 20 * (T1'.filter (fun i => (u * P i).testBit r = true)).card ≤
      11 * T1'.card + C₂ * 9 ^ (d - (r - 2) / 8) at h2
    rw [hT1_eq] at h1
    change if r = 3 then
        5 * (T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)).card ≤
          2 * T.card + C * 9 ^ d
      else
        4 * (T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)).card ≤
          T.card + C * 9 ^ (d - (r - 2) / 8)
    rw [hB_eq]
    by_cases hr3 : r = 3
    · rw [if_pos hr3] at h1 ⊢
      have hdiv0 : (r - 2) / 8 = 0 := by omega
      rw [hdiv0, Nat.sub_zero] at h2
      have hCeq : C * 9 ^ d = C₁ * 9 ^ d + C₂ * 9 ^ d := Nat.add_mul C₁ C₂ (9 ^ d)
      omega
    · rw [if_neg hr3] at h1 ⊢
      have hCeq : C * 9 ^ (d - (r - 2) / 8) =
          C₁ * 9 ^ (d - (r - 2) / 8) + C₂ * 9 ^ (d - (r - 2) / 8) :=
        Nat.add_mul C₁ C₂ (9 ^ (d - (r - 2) / 8))
      omega
  let K := k * 10 ^ L + 9 * C * (9 + 10 ^ L) + 1
  obtain ⟨d, hd⟩ := hsup (u % 4) hu_mod K
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
  change K * 10 ^ d < S.card at hd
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
      f (8 * j + 2) ≤ 10 * f (8 * (j + 1) + 2) + 9 * C * 9 ^ (d - j) := by
    intro j hj
    let E := C * 9 ^ (d - j)
    have hE_eq : 9 * C * 9 ^ (d - j) = 9 * E := by dsimp [E]; ring
    by_cases hj0 : j = 0
    · subst hj0
      have h3_step : 3 * f 3 ≤ 5 * f 4 + E := by
        have hcoll := hC d 3 (by decide) (by omega)
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ 3))).filter
          (fun i => (u * P i).testBit (3 - 1) = true ∧ (u * P i).testBit 3 = true)
        change (if (3 : ℕ) = 3 then 5 * B.card ≤ 2 * f 3 + C * 9 ^ d
          else 4 * B.card ≤ f 3 + C * 9 ^ (d - (3 - 2) / 8)) at hcoll
        rw [if_pos rfl] at hcoll
        have hspl := collision_split S P u 3 (by decide)
        change f 4 + B.card = f 3 at hspl
        dsimp only [E]
        rw [Nat.sub_zero]
        omega
      have hrest : ∀ t : ℕ, t < 6 → 3 * f (4 + t) ≤ 4 * f (4 + t + 1) + E := by
        intro t ht
        let r := 4 + t
        have hrlo : 3 ≤ r := by dsimp [r]; omega
        have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, L]; omega
        have hne3 : r ≠ 3 := by dsimp [r]; omega
        have hdiv : (r - 2) / 8 = 0 := by dsimp [r]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 5 * B.card ≤ 2 * f r + C * 9 ^ d
          else 4 * B.card ≤ f r + C * 9 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change f (r + 1) + B.card = f r at hspl
        change 3 * f r ≤ 4 * f (r + 1) + E
        omega
      have hiter := iterate_first_byte h3_step hrest
      rw [show 8 * 0 + 2 = 2 by decide, show 8 * (0 + 1) + 2 = 10 by decide, hf2, ← hf3, hE_eq]
      exact hiter
    · let k0 := 8 * j + 2
      have hstep : ∀ t : ℕ, t < 8 → 3 * f (k0 + t) ≤ 4 * f (k0 + t + 1) + E := by
        intro t ht
        let r := k0 + t
        have hrlo : 3 ≤ r := by dsimp [r, k0]; omega
        have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, k0]; omega
        have hne3 : r ≠ 3 := by dsimp [r, k0]; omega
        have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 5 * B.card ≤ 2 * f r + C * 9 ^ d
          else 4 * B.card ≤ f r + C * 9 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change f (r + 1) + B.card = f r at hspl
        change 3 * f r ≤ 4 * f (r + 1) + E
        omega
      have hiter := iterate_quarter hstep
      rw [show k0 + 8 = 8 * (j + 1) + 2 by dsimp [k0]; omega] at hiter
      dsimp only [k0] at hiter
      rw [hE_eq]
      exact hiter
  have htele := telescope hbyte (d + L) le_rfl
  have hsum_err : ∑ j ∈ Finset.range (d + L), 10 ^ j * (9 * C * 9 ^ (d - j)) ≤
      9 * C * (9 + 10 ^ L) * 10 ^ d := by
    rw [Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range d, 10 ^ j * (9 * C * 9 ^ (d - j)) ≤
        9 * C * 9 * 10 ^ d := by
      have hfac : ∑ j ∈ Finset.range d, 10 ^ j * (9 * C * 9 ^ (d - j)) =
          9 * C * ∑ j ∈ Finset.range d, 10 ^ j * 9 ^ (d - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      calc 9 * C * ∑ j ∈ Finset.range d, 10 ^ j * 9 ^ (d - j)
          ≤ 9 * C * (9 * 10 ^ d) := Nat.mul_le_mul_left _ (geom_sum_le d)
        _ = 9 * C * 9 * 10 ^ d := by ring
    have hhigh : ∑ t ∈ Finset.range L, 10 ^ (d + t) * (9 * C * 9 ^ (d - (d + t))) ≤
        9 * C * 10 ^ L * 10 ^ d := by
      have hfac : ∑ t ∈ Finset.range L, 10 ^ (d + t) * (9 * C * 9 ^ (d - (d + t))) =
          9 * C * 10 ^ d * ∑ t ∈ Finset.range L, 10 ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.sub_eq_zero_of_le (Nat.le_add_right d t), pow_zero, mul_one, pow_add]
        ring
      rw [hfac]
      calc 9 * C * 10 ^ d * ∑ t ∈ Finset.range L, 10 ^ t
          ≤ 9 * C * 10 ^ d * 10 ^ L := Nat.mul_le_mul_left _ (pow_ten_sum_le L)
        _ = 9 * C * 10 ^ L * 10 ^ d := by ring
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
  have hmain : S.card ≤ 10 ^ (d + L) * Hits.card + 9 * C * (9 + 10 ^ L) * 10 ^ d := by
    have h1 := htele.trans (Nat.add_le_add_left hsum_err _)
    rw [hf2] at h1
    change S.card ≤ 10 ^ (d + L) * f M + _ at h1
    rwa [htop_eq] at h1
  have hk_lt : k < Hits.card := by
    by_contra! hle
    have h1 : 10 ^ (d + L) * Hits.card ≤ 10 ^ (d + L) * k := Nat.mul_le_mul_left _ hle
    have hpow : 10 ^ (d + L) = 10 ^ d * 10 ^ L := pow_add 10 d L
    have hbound : S.card ≤ K * 10 ^ d := by
      calc S.card
          ≤ 10 ^ (d + L) * k + 9 * C * (9 + 10 ^ L) * 10 ^ d := by omega
        _ = (k * 10 ^ L + 9 * C * (9 + 10 ^ L)) * 10 ^ d := by rw [hpow]; ring
        _ ≤ (k * 10 ^ L + 9 * C * (9 + 10 ^ L) + 1) * 10 ^ d :=
            Nat.mul_le_mul_right _ (by omega)
        _ = K * 10 ^ d := rfl
    omega
  have hsub : Hits ⊆ (Finset.range (16 ^ d)).filter
      (fun i => IsFibbinary (k * (a (i + 2) * a (i + 3)))) := by
    intro i hi
    obtain ⟨hiS, hfib⟩ := Finset.mem_filter.mp hi
    have hiR := (Finset.mem_filter.mp hiS).1
    refine Finset.mem_filter.mpr ⟨hiR, ?_⟩
    have hkpow : 2 ^ padicValNat 2 k * u = k := Nat.pow_padicValNat_mul_divMaxPow 2 k
    have hPpow : 2 ^ padicValNat 2 (a (i + 2) * a (i + 3)) * P i = a (i + 2) * a (i + 3) :=
      Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2) * a (i + 3))
    have hmul : k * (a (i + 2) * a (i + 3)) =
        u * P i * 2 ^ (padicValNat 2 k + padicValNat 2 (a (i + 2) * a (i + 3))) := by
      calc k * (a (i + 2) * a (i + 3))
          = (2 ^ padicValNat 2 k * u) * (2 ^ padicValNat 2 (a (i + 2) * a (i + 3)) * P i) := by
              rw [hkpow, hPpow]
        _ = u * P i * (2 ^ padicValNat 2 k * 2 ^ padicValNat 2 (a (i + 2) * a (i + 3))) := by ring
        _ = u * P i * 2 ^ (padicValNat 2 k + padicValNat 2 (a (i + 2) * a (i + 3))) := by
              rw [pow_add]
    rw [hmul, fib_scale]
    exact hfib
  have hcard : k < ((Finset.range (16 ^ d)).filter
      (fun i => IsFibbinary (k * (a (i + 2) * a (i + 3))))).card :=
    lt_of_lt_of_le hk_lt (Finset.card_le_card hsub)
  exact occurs (force_hit (by omega) hcard)

end OMA.R_oeis_a266191_R10
