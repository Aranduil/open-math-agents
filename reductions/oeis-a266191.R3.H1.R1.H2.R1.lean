import OMAReductions.R_oeis_a266191_R3_H1_R1

/-!
# A266191. Decoupling the quadratic odd-product envelope R3.H1.R1.H2 into class-wise linear envelopes

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R3_H1_R1.H2` (merged PR #403771).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R3.H1.R1.H2` asks for an asymptotic quadratic envelope
`(a (m + 2) * a (m + 3)).divMaxPow 2 ≤ D * (m + 2)^2` at stages `m` where `a (m + 4)` is odd.
Since `(a (m + 2) * a (m + 3)).divMaxPow 2 = (a (m + 2)).divMaxPow 2 * (a (m + 3)).divMaxPow 2`
unconditionally for all `m`, this quadratic pair bound decouples cleanly along the three
modulo-3 tracks into two independent linear odd-part envelopes (with zero reference to
consecutive products or the parity of `a (m + 4)`):
- `H1`: class `1 mod 4` track linear envelope `(a (3 * k + 2)).divMaxPow 2 ≤ D * (3 * k + 2)`.
- `H2`: class `3 mod 4` tracks linear envelope `(a (3 * k + 3)).divMaxPow 2 ≤ D * (3 * k + 3)`
  and `(a (3 * k + 4)).divMaxPow 2 ≤ D * (3 * k + 4)`.

Empirically up to `N = 400,000`, `max_{n ≤ N} oddPart (a n) / n` stays bounded (`≤ 7`).
Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R3_H1_R1_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R3
open OMA.R_oeis_a266191_R3_H1_R1
open Classical

/-- Linear asymptotic envelope on odd parts along the class `1 mod 4` track (`n = 3 * k + 2`). -/
def H1 : Prop :=
  ∃ K D : ℕ, ∀ k : ℕ, K ≤ k → (a (3 * k + 2)).divMaxPow 2 ≤ D * (3 * k + 2)

/-- Linear asymptotic envelope on odd parts along the class `3 mod 4` tracks
(`n = 3 * k + 3` and `n = 3 * k + 4`). -/
def H2 : Prop :=
  ∃ K D : ℕ, ∀ k : ℕ, K ≤ k →
    (a (3 * k + 3)).divMaxPow 2 ≤ D * (3 * k + 3) ∧
    (a (3 * k + 4)).divMaxPow 2 ≤ D * (3 * k + 4)

section Helpers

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

private lemma choice_spec_local (i : ℕ) :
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
          | succ j => exact (choice_spec_local j).1,
        by
          have h := (choice_spec_local j).2.2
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
    exact (choice_spec_local i).1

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

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R3_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨K1, D1, hD1⟩
  rcases h2 with ⟨K2, D2, hD2⟩
  let K := max K1 K2
  let D := max D1 D2
  have hlin : ∀ n : ℕ, 3 * K + 4 ≤ n → (a n).divMaxPow 2 ≤ D * n := by
    intro n hn
    have hrem : n % 3 = 2 ∨ n % 3 = 0 ∨ n % 3 = 1 := by omega
    rcases hrem with hr | hr | hr
    · let k := n / 3
      have hnk : n = 3 * k + 2 := by dsimp [k]; omega
      have hk : K1 ≤ k := by dsimp [k, K] at *; omega
      rw [hnk]
      exact (hD1 k hk).trans (Nat.mul_le_mul_right _ (le_max_left D1 D2))
    · let k := n / 3 - 1
      have hnk : n = 3 * k + 3 := by dsimp [k]; omega
      have hk : K2 ≤ k := by dsimp [k, K] at *; omega
      rw [hnk]
      exact (hD2 k hk).1.trans (Nat.mul_le_mul_right _ (le_max_right D1 D2))
    · let k := n / 3 - 1
      have hnk : n = 3 * k + 4 := by dsimp [k]; omega
      have hk : K2 ≤ k := by dsimp [k, K] at *; omega
      rw [hnk]
      exact (hD2 k hk).2.trans (Nat.mul_le_mul_right _ (le_max_right D1 D2))
  refine ⟨3 * K + 4, 2 * D ^ 2, fun m hm _ => ?_⟩
  rw [divMaxPow_mul (a_pos (by omega)) (a_pos (by omega))]
  have hb2 : (a (m + 2)).divMaxPow 2 ≤ D * (m + 2) := hlin (m + 2) (by omega)
  have hb3 : (a (m + 3)).divMaxPow 2 ≤ D * (m + 3) := hlin (m + 3) (by omega)
  have h3_le : m + 3 ≤ 2 * (m + 2) := by omega
  calc (a (m + 2)).divMaxPow 2 * (a (m + 3)).divMaxPow 2
      ≤ (D * (m + 2)) * (D * (m + 3)) := Nat.mul_le_mul hb2 hb3
    _ ≤ (D * (m + 2)) * (D * (2 * (m + 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3_le)
    _ = 2 * D ^ 2 * (m + 2) ^ 2 := by ring

end OMA.R_oeis_a266191_R3_H1_R1_H2_R1
