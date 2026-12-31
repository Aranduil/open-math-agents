import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R3

/-!
# A266191. Eliminating logarithms in R1.H1.R1.H1.R3.H2 via tangent-line linear first-moment sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R3.H2` (merged PR #404019).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R3.H2` requires the joint class-3 Cesàro binary-length average over `M = 11^d / 3`
blocks to be `≤ 15/4 * d`:
`4 * ∑_{k < M} (Nat.log 2 (oddP (a (3*k+3))) + Nat.log 2 (oddP (a (3*k+4)))) ≤ 30 * d * M`.

Using the elementary pure-`ℕ` tangent-line inequality `2 * 2^L * Nat.log 2 x ≤ 2 * L * 2^L + x`
(valid for all `L, x : ℕ` because `2 * r ≤ 2^r` for every `r ≥ 1`) at `L = 7 * d / 2`, we
completely eliminate `Nat.log 2` and decouple the two class-3 tracks `3*k + 3` (`≡ 0 mod 3`)
and `3*k + 4` (`≡ 1 mod 3`) into pure linear first-moment sums:
- `H1`: track `3 * k + 3` linear odd-part sum `2 * ∑ ≤ d * (11^d / 3) * 2^(7 * d / 2)` for large `d`.
- `H2`: track `3 * k + 4` linear odd-part sum `2 * ∑ ≤ d * (11^d / 3) * 2^(7 * d / 2)` on cofinal `d`.

Because `11 < 2^(7/2) ≈ 11.3137`, the empirical linear sum `O(121^d)` decays exponentially
relative to the threshold `d * (11^d / 3) * 2^(7 * d / 2) ≈ d * 124.45^d / 3` (already `~ 8×`
below cap at `d = 5`). Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R3_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1_H1_R3
open Classical

/-- Linear first-moment odd-part sum bound along the `≡ 0 (mod 3)` class-3 track `3 * k + 3`
for all sufficiently large `d`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ k ∈ Finset.range (11 ^ d / 3), (a (3 * k + 3)).divMaxPow 2) ≤
      d * (11 ^ d / 3) * 2 ^ (7 * d / 2)

/-- Linear first-moment odd-part sum bound along the `≡ 1 (mod 3)` class-3 track `3 * k + 4`
on arbitrarily large scales `d`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    2 * (∑ k ∈ Finset.range (11 ^ d / 3), (a (3 * k + 4)).divMaxPow 2) ≤
      d * (11 ^ d / 3) * 2 ^ (7 * d / 2)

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

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R3.H2 := by
  intro h₁ h₂ B
  obtain ⟨D, hD⟩ := h₁
  obtain ⟨d, hd, hsum4⟩ := h₂ (max B D)
  have hdB : B ≤ d := le_trans (le_max_left B D) hd
  have hdD : D ≤ d := le_trans (le_max_right B D) hd
  have hsum3 := hD d hdD
  let M := 11 ^ d / 3
  let L := 7 * d / 2
  have h3_log :
      2 * 2 ^ L * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 3)).divMaxPow 2)) ≤
      2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 3)).divMaxPow 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range M, 2 * 2 ^ L * Nat.log 2 ((a (3 * k + 3)).divMaxPow 2)
        ≤ ∑ k ∈ Finset.range M, (2 * L * 2 ^ L + (a (3 * k + 3)).divMaxPow 2) :=
          Finset.sum_le_sum fun k _ => two_pow_mul_log_le L _
      _ = (∑ _k ∈ Finset.range M, 2 * L * 2 ^ L) +
            ∑ k ∈ Finset.range M, (a (3 * k + 3)).divMaxPow 2 := Finset.sum_add_distrib
      _ = 2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 3)).divMaxPow 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm M]
  have h4_log :
      2 * 2 ^ L * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)) ≤
      2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 4)).divMaxPow 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range M, 2 * 2 ^ L * Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)
        ≤ ∑ k ∈ Finset.range M, (2 * L * 2 ^ L + (a (3 * k + 4)).divMaxPow 2) :=
          Finset.sum_le_sum fun k _ => two_pow_mul_log_le L _
      _ = (∑ _k ∈ Finset.range M, 2 * L * 2 ^ L) +
            ∑ k ∈ Finset.range M, (a (3 * k + 4)).divMaxPow 2 := Finset.sum_add_distrib
      _ = 2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 4)).divMaxPow 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm M]
  have hcomb :
      2 ^ L * (4 * (∑ k ∈ Finset.range M,
        (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) + Nat.log 2 ((a (3 * k + 4)).divMaxPow 2)))) ≤
      2 ^ L * (30 * d * M) := by
    rw [Finset.sum_add_distrib]
    have h8L : 8 * L ≤ 28 * d := by dsimp only [L]; omega
    have h8LM : (8 * L + 2 * d) * (M * 2 ^ L) ≤ (30 * d) * (M * 2 ^ L) :=
      Nat.mul_le_mul_right _ (by omega)
    change 2 * (∑ k ∈ Finset.range M, (a (3 * k + 3)).divMaxPow 2) ≤ d * M * 2 ^ L at hsum3
    change 2 * (∑ k ∈ Finset.range M, (a (3 * k + 4)).divMaxPow 2) ≤ d * M * 2 ^ L at hsum4
    linarith
  exact ⟨d, hdB, Nat.le_of_mul_le_mul_left hcomb (by positivity)⟩

end OMA.R_oeis_a266191_R1_H1_R1_H1_R3_H2_R1
