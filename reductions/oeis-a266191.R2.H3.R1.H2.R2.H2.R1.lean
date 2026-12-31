import OMAReductions.R_oeis_a266191_R2_H3_R1_H2_R2

/-!
# A266191. Factorizing class-3 upper-half 25% `11`-collisions R2.H3.R1.H2.R2.H2 into 5/11 × 11/20 1-bit caps

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2_H3_R1_H2_R2.H2` (merged PR #404079).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R2 (#344571).
License: Apache 2.0.

This reduction performs two simultaneous structural simplifications of `R2.H3.R1.H2.R2.H2`:
1. **Period-3 elimination of `P i % 4 = 3`**: by the unconditional period-3 residue law modulo 4,
   `P i % 4 = 3 ↔ i % 3 ≠ 1` (mixed class-1 × class-3 pairs), removing `P i % 4` completely.
2. **Exact `5/11 × 11/20 = 1/4` factorization**: the 2-bit joint `11`-collision event
   `(u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true` at threshold `25%` (`1/4`)
   factorizes cleanly into two single-bit events, BOTH with over 5 percentage points of slack
   above the uniform fibbinary baseline:
   - `H1`: at most `5/11 ≈ 45.45%` of fibbinary prefixes `T` end in bit `1` (`T1`), versus
     uniform `(3 - √5)/2 ≈ 38.20%` (max `40%`) — independent of bit `r`!
   - `H2`: among `1`-ended fibbinary prefixes `T1`, at most `11/20 = 55%` have next bit `r = 1`,
     versus uniform `50%` (five full percentage points of slack, compared to `+1%` in `R2.H3.R1.H2.R1`).

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H3_R1_H2_R2_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open OMA.R_oeis_a266191_R2_H3_R1
open OMA.R_oeis_a266191_R2_H3_R1_H2_R2
open Classical

/-- Over mixed class-1 × class-3 indices `i % 3 ≠ 1`, at most `5/11 ≈ 45.45%` of fibbinary
prefixes `u * P i % 2^r` end in bit `r - 1 = 1` (uniform rate `(3 - √5)/2 ≈ 38.20%`). -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, u % 4 = 3 → u ∈ terms n → ∃ C : ℕ, ∀ d r : ℕ,
    8 * (d / 2) + 2 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ i % 3 ≠ 1)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let T1 := T.filter (fun i => (u * P i).testBit (r - 1) = true)
    11 * T1.card ≤ 5 * T.card + C * 9 ^ (d - (r - 2) / 8)

/-- Over mixed class-1 × class-3 indices `i % 3 ≠ 1`, among `1`-ended fibbinary prefixes `T1`,
at most `11/20 = 55%` have next bit `r = 1` (uniform rate `50%`). -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, u % 4 = 3 → u ∈ terms n → ∃ C : ℕ, ∀ d r : ℕ,
    8 * (d / 2) + 2 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ i % 3 ≠ 1)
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

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R2_H3_R1_H2_R2.H2 := by
  intro h₁ h₂ u n hu3 hmem
  obtain ⟨C₁, hC₁⟩ := h₁ u n hu3 hmem
  obtain ⟨C₂, hC₂⟩ := h₂ u n hu3 hmem
  refine ⟨C₁ + C₂, fun d r hrlo hrhi => ?_⟩
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  have hS :
      (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = 3) =
      (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ i % 3 ≠ 1) := by
    ext i
    simp only [Finset.mem_filter, P, pair_mod_four]
    split_ifs with h <;> simp [h]
  dsimp only
  change let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = 3)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
    4 * B.card ≤ T.card + (C₁ + C₂) * 9 ^ (d - (r - 2) / 8)
  dsimp only
  rw [hS]
  let S' := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ i % 3 ≠ 1)
  let T := S'.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
  let T1 := T.filter (fun i => (u * P i).testBit (r - 1) = true)
  let T1' := S'.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)
  have hT1_eq : T1 = T1' := by
    ext i
    simp only [T1, T1', T, Finset.mem_filter, and_assoc]
  have hB_eq :
      T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true) =
      T1'.filter (fun i => (u * P i).testBit r = true) := by
    ext i
    simp only [T1', T, Finset.mem_filter, and_assoc]
  have h1 := hC₁ d r hrlo hrhi
  have h2 := hC₂ d r hrlo hrhi
  change 11 * T1.card ≤ 5 * T.card + C₁ * 9 ^ (d - (r - 2) / 8) at h1
  change 20 * (T1'.filter (fun i => (u * P i).testBit r = true)).card ≤
    11 * T1'.card + C₂ * 9 ^ (d - (r - 2) / 8) at h2
  rw [hT1_eq] at h1
  change 4 * (T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)).card ≤
    T.card + (C₁ + C₂) * 9 ^ (d - (r - 2) / 8)
  rw [hB_eq]
  have hadd : (C₁ + C₂) * 9 ^ (d - (r - 2) / 8) =
      C₁ * 9 ^ (d - (r - 2) / 8) + C₂ * 9 ^ (d - (r - 2) / 8) := Nat.add_mul _ _ _
  omega

end OMA.R_oeis_a266191_R2_H3_R1_H2_R2_H2_R1
