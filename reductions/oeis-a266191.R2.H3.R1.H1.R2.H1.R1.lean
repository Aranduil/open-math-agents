import OMAReductions.R_oeis_a266191_R2_H3_R1_H1_R2

/-!
# A266191. Seen-class small-product supply R2.H3.R1.H1.R2.H1 from linear first-moment odd-part sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2_H3_R1_H1_R2.H1` (merged PR #404136).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R2 (#344571) and R2.H3.R1 (#400074).
License: Apache 2.0.

`R2.H3.R1.H1.R2.H1` asks for unbounded `10^d` small-product supply in the residue class
modulo 4 of every already-seen odd value `u ∈ terms n`.

Using the pure-`ℕ` tangent-line inequality `2 * 2^L * Nat.log 2 x ≤ 2 * L * 2^L + x`
(`L = 7 * d / 2`), the unconditional period-3 residue law modulo 4 (`oddPart_a_mod_four`),
and elementary Markov counting over `M = 11^d / 3` blocks, we eliminate `Nat.log 2`, `10^d`,
`256^d`, `% 4`, and `u ∈ terms n` completely, reducing `R2.H3.R1.H1.R2.H1` directly to two
pure linear first-moment odd-part sum bounds:
- `H1`: class `1 mod 4` linear odd-part sum `2 * ∑_{k < 11^d / 3} oddP(a (3*k+2)) ≤ d * (11^d / 3) * 2^(7*d/2)`
  for all large `d` (LHS/RHS decays exponentially as `(c / d) * (11 / 2^(7/2))^d = (c / d) * 0.9723^d`).
- `H2`: class `3 mod 4` linear odd-part sum `∑_{k < 11^d / 3} (oddP(a (3*k+3)) + oddP(a (3*k+4))) ≤ d * (11^d / 3) * 2^(7*d/2)`
  on arbitrarily large `d`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H3_R1_H1_R2_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open OMA.R_oeis_a266191_R2_H3_R1
open OMA.R_oeis_a266191_R2_H3_R1_H1_R2
open Classical

/-- Class `1 mod 4` linear first-moment odd-part sum bound for all large `d`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ k ∈ Finset.range (11 ^ d / 3), (a (3 * k + 2)).divMaxPow 2) ≤
      d * (11 ^ d / 3) * 2 ^ (7 * d / 2)

/-- Class `3 mod 4` linear first-moment odd-part sum bound on arbitrarily large `d`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    ∑ k ∈ Finset.range (11 ^ d / 3),
      ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) ≤
      d * (11 ^ d / 3) * 2 ^ (7 * d / 2)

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

private lemma supply_of_cesaro (h₁ : H1) (h₂ : H2) :
    ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ K : ℕ, ∃ d : ℕ,
      K * 10 ^ d < ((Finset.range (16 ^ d)).filter
        (fun i => (a (i + 2) * a (i + 3)).divMaxPow 2 < 256 ^ d ∧
          (a (i + 2) * a (i + 3)).divMaxPow 2 % 4 = r)).card := by
  intro r hr K
  obtain ⟨D, hD⟩ := h₁
  let B := max (max D 4) (1000 * K + 20)
  obtain ⟨d, hdB, hlin3⟩ := h₂ B
  have hdD : D ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hdB
  have hd4 : 4 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hdB
  have hdK : 1000 * K + 20 ≤ d := le_trans (le_max_right _ _) hdB
  have hlin1 := hD d hdD
  let M := 11 ^ d / 3
  let L := 7 * d / 2
  have h2L : 2 * L ≤ 7 * d := by dsimp only [L]; omega
  have h2L_M : 4 * L * 2 ^ L * M ≤ 14 * (d * M * 2 ^ L) := by
    calc 4 * L * 2 ^ L * M = (2 * L) * (2 * M * 2 ^ L) := by ring
      _ ≤ (7 * d) * (2 * M * 2 ^ L) := Nat.mul_le_mul_right _ h2L
      _ = 14 * (d * M * 2 ^ L) := by ring
  have hsum1 : 4 * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤ 15 * d * M := by
    have hlog : 2 * 2 ^ L * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤
        2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range M, 2 * 2 ^ L * Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)
          ≤ ∑ k ∈ Finset.range M, (2 * L * 2 ^ L + (a (3 * k + 2)).divMaxPow 2) :=
            Finset.sum_le_sum fun k _ => two_pow_mul_log_le L _
        _ = (∑ _k ∈ Finset.range M, 2 * L * 2 ^ L) +
              ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := Finset.sum_add_distrib
        _ = 2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm M]
    have hcomb : 2 ^ L * (4 * ∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤
        2 ^ L * (15 * d * M) := by
      change 2 * ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 ≤ d * M * 2 ^ L at hlin1
      have hL1 : 2 ^ L * (4 * ∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) =
          2 * (2 * 2 ^ L * ∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) := by ring
      have hR1 : 2 ^ L * (15 * d * M) = 15 * (d * M * 2 ^ L) := by ring
      have h4L1 : 2 * (2 * L * 2 ^ L * M) = 4 * L * 2 ^ L * M := by ring
      rw [hL1, hR1]
      linarith
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)
  have hsum3 : 4 * (∑ k ∈ Finset.range M,
      (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤
      30 * d * M := by
    have hlog : 2 * 2 ^ L * (∑ k ∈ Finset.range M,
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
    have hcomb : 2 ^ L * (4 * ∑ k ∈ Finset.range M,
        (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤
        2 ^ L * (30 * d * M) := by
      change ∑ k ∈ Finset.range M, ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) ≤
        d * M * 2 ^ L at hlin3
      have hL3 : 2 ^ L * (4 * ∑ k ∈ Finset.range M,
            (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) =
          2 * (2 * 2 ^ L * ∑ k ∈ Finset.range M,
            (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) := by ring
      have hR3 : 2 ^ L * (30 * d * M) = 30 * (d * M * 2 ^ L) := by ring
      rw [hL3, hR3]
      linarith [Nat.zero_le (d * M * 2 ^ L)]
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = r)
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
    have hlt10 : 10 * (96 * (K * 10 ^ d) + 6) < (1000 * K + 30) * 10 ^ d := by nlinarith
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
          = ∑ _k ∈ Bad, (8 * d - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ Bad,
              (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)) := by
              apply Finset.sum_le_sum
              intro k hk
              have hge : 256 ^ d ≤ P (3 * k + 1) := by
                have := (Finset.mem_filter.mp hk).2; omega
              rw [hP_eq] at hge
              exact log_pair_lower hge
        _ ≤ ∑ k ∈ Finset.range M,
              (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h4Bad : (32 * d - 4) * Bad.card ≤ 30 * d * M := by
      have h1 : 4 * ((8 * d - 1) * Bad.card) ≤ 30 * d * M :=
        (Nat.mul_le_mul_left 4 hBad_sum).trans hsum3
      have h4eq : 4 * ((8 * d - 1) * Bad.card) = (32 * d - 4) * Bad.card := by
        rw [← mul_assoc]; congr 1; omega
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
                have := (Finset.mem_filter.mp hk).2; omega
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
                have := (Finset.mem_filter.mp hk).2; omega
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
        rw [← mul_assoc]; congr 1; omega
      rwa [h4eq] at h1
    have h32Good : M ≤ 32 * (GoodA.card + GoodB.card) := by
      have hmul : (32 * d - 4) * (GoodA.card + GoodB.card) +
          (32 * d - 4) * (BadA.card + BadB.card) = (32 * d - 4) * (2 * (M - 1)) := by
        rw [← mul_add]; congr 1; omega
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
        have h8M : 8 * M ≤ 2 * d * M := Nat.mul_le_mul_right M (show 8 ≤ 2 * d by omega)
        have h64sub : 64 * d - 8 ≤ 64 * d := by omega
        have hdm : 60 * d * M + d * M + 2 * d * M + d * M = 64 * d * M := by ring
        linarith
      exact Nat.le_of_mul_le_mul_left
        (show d * M ≤ d * (32 * (GoodA.card + GoodB.card)) by linarith) (by omega)
    omega

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R2_H3_R1_H1_R2.H1 := by
  intro h₁ h₂ u _ hu _ K
  have hmod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu
    omega
  exact supply_of_cesaro h₁ h₂ (u % 4) hmod K

end OMA.R_oeis_a266191_R2_H3_R1_H1_R2_H1_R1
