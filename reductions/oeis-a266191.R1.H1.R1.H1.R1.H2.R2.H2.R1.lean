import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2

/-!
# A266191. Eliminating `Nat.log 2` in R1.H1.R1.H1.R1.H2.R2.H2 via decoupled class-3 `288^d` linear sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2.H2` (merged PR #404225).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R1.H2.R2.H2` asks that the combined class `3 mod 4` Cesàro odd-part binary-length
sum `∑_{k < 11^d / 3 + 2} (Nat.log 2 (oddP (a (3*k+3))) + Nat.log 2 (oddP (a (3*k+4))))` stay
below `18^d`.

Using the pure-`ℕ` tangent-line inequality `2 * 2^L * Nat.log 2 x ≤ 2 * L * 2^L + x` with
`L = 4 * d` (`2^L = 16^d`), we eliminate `Nat.log 2` completely and decouple the two class-3
tracks (`3*k + 3` and `3*k + 4`) into two pure linear sums bounded by `288^d / 2` (versus true
linear-growth sum `~ 121^d`, leaving a `(288 / 121)^d ≈ 2.38^d` exponential safety margin!):
- `H1`: track `3 * k + 3` satisfies `2 * ∑ (a (3 * k + 3)).divMaxPow 2 ≤ 288^d`.
- `H2`: track `3 * k + 4` satisfies `2 * ∑ (a (3 * k + 4)).divMaxPow 2 ≤ 288^d`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2
open Classical

/-- Pure linear odd-part sum bound `≤ 288^d / 2` along the `≡ 0 (mod 3)` class-3 track `3 * k + 3`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ k ∈ Finset.range (11 ^ d / 3 + 2), (a (3 * k + 3)).divMaxPow 2) ≤ 288 ^ d

/-- Pure linear odd-part sum bound `≤ 288^d / 2` along the `≡ 1 (mod 3)` class-3 track `3 * k + 4`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ k ∈ Finset.range (11 ^ d / 3 + 2), (a (3 * k + 4)).divMaxPow 2) ≤ 288 ^ d

section Helpers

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

private lemma growth_18_beats_11_double {d : ℕ} (hd : 8 ≤ d) :
    16 * d * (11 ^ d / 3 + 2) ≤ 18 ^ d := by
  have hstrong : ∀ k : ℕ, 6 * (k + 8) * 11 ^ (k + 8) + 32 * (k + 8) ≤ 18 ^ (k + 8) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : k + 1 + 8 = (k + 8) + 1 := by omega
      rw [h1, pow_succ 11, pow_succ 18]
      have hstep : 6 * (k + 8 + 1) * (11 ^ (k + 8) * 11) + 32 * (k + 8 + 1) ≤
          (6 * (k + 8) * 11 ^ (k + 8) + 32 * (k + 8)) * 18 := by
        have h11 : 66 * (k + 8 + 1) ≤ 108 * (k + 8) := by linarith
        have h11' : 66 * (k + 8 + 1) * 11 ^ (k + 8) ≤ 108 * (k + 8) * 11 ^ (k + 8) :=
          Nat.mul_le_mul_right _ h11
        have h32 : 32 * (k + 8 + 1) ≤ 576 * (k + 8) := by linarith
        have hL : 6 * (k + 8 + 1) * (11 ^ (k + 8) * 11) = 66 * (k + 8 + 1) * 11 ^ (k + 8) := by ring
        have hR : (6 * (k + 8) * 11 ^ (k + 8) + 32 * (k + 8)) * 18 =
            108 * (k + 8) * 11 ^ (k + 8) + 576 * (k + 8) := by ring
        rw [hL, hR]
        exact Nat.add_le_add h11' h32
      exact hstep.trans (Nat.mul_le_mul_right 18 ih)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := hstrong k
  have hdiv : 16 * (k + 8) * (11 ^ (k + 8) / 3 + 2) ≤
      6 * (k + 8) * 11 ^ (k + 8) + 32 * (k + 8) := by
    have hd3 : 3 * (11 ^ (k + 8) / 3) ≤ 11 ^ (k + 8) := Nat.mul_div_le _ 3
    have hmul : 16 * (k + 8) * (11 ^ (k + 8) / 3) ≤ 6 * (k + 8) * (3 * (11 ^ (k + 8) / 3)) := by
      have : 16 * (k + 8) ≤ 18 * (k + 8) := by omega
      calc 16 * (k + 8) * (11 ^ (k + 8) / 3)
          ≤ 18 * (k + 8) * (11 ^ (k + 8) / 3) := Nat.mul_le_mul_right _ this
        _ = 6 * (k + 8) * (3 * (11 ^ (k + 8) / 3)) := by ring
    have hle : 6 * (k + 8) * (3 * (11 ^ (k + 8) / 3)) ≤ 6 * (k + 8) * 11 ^ (k + 8) :=
      Nat.mul_le_mul_left _ hd3
    nlinarith
  exact hdiv.trans h

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro h₁ h₂
  obtain ⟨D₁, hD₁⟩ := h₁
  obtain ⟨D₂, hD₂⟩ := h₂
  refine ⟨max (max D₁ D₂) 8, fun d hd => ?_⟩
  have hd1 : D₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : D₂ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd8 : 8 ≤ d := le_trans (le_max_right _ _) hd
  let M := 11 ^ d / 3 + 2
  let L := 4 * d
  have hsum3 := hD₁ d hd1
  have hsum4 := hD₂ d hd2
  have hlin_sum :
      ∑ k ∈ Finset.range M, ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) ≤
      288 ^ d := by
    rw [Finset.sum_add_distrib]
    change 2 * (∑ k ∈ Finset.range M, (a (3 * k + 3)).divMaxPow 2) ≤ 288 ^ d at hsum3
    change 2 * (∑ k ∈ Finset.range M, (a (3 * k + 4)).divMaxPow 2) ≤ 288 ^ d at hsum4
    omega
  have hlog :
      2 * 2 ^ L * (∑ k ∈ Finset.range M,
        (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤
      4 * L * 2 ^ L * M +
        ∑ k ∈ Finset.range M, ((a (3 * k + 3)).divMaxPow 2 + (a (3 * k + 4)).divMaxPow 2) := by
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
  have h288 : 288 ^ d = 18 ^ d * 2 ^ L := by
    dsimp only [L]
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by decide, ← mul_pow]
    rfl
  have h4LM : 4 * L * 2 ^ L * M ≤ 18 ^ d * 2 ^ L := by
    have hg := growth_18_beats_11_double hd8
    calc 4 * L * 2 ^ L * M = (16 * d * M) * 2 ^ L := by dsimp only [L]; ring
      _ ≤ 18 ^ d * 2 ^ L := Nat.mul_le_mul_right _ hg
  have hcomb : (2 * 2 ^ L) * (∑ k ∈ Finset.range M,
      (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤
      (2 * 2 ^ L) * 18 ^ d := by
    have hR : (2 * 2 ^ L) * 18 ^ d = 2 * (18 ^ d * 2 ^ L) := by ring
    rw [hR]
    rw [h288] at hlin_sum
    linarith
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2_H2_R1
