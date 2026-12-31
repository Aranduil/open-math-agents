import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2

/-!
# A266191. Eliminating `Nat.log 2` in R1.H1.R1.H1.R1.H2.R2.H1 via parity-decoupled `288^d` linear sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2.H1` (merged PR #404225).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R1.H2.R2.H1` asks that the class `1 mod 4` Cesàro odd-part binary-length sum
`∑_{k < 11^d / 3 + 2} Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)` stay below `18^d`.

Using the pure-`ℕ` tangent-line inequality `2 * 2^L * Nat.log 2 x ≤ 2 * L * 2^L + x` with
`L = 4 * d` (`2^L = 16^d`), we eliminate `Nat.log 2` completely and decouple the class-1 track
by parity of `a (3 * k + 2)` into two pure linear sums bounded by `288^d / 2` (versus true
linear-growth sum `~ 121^d`, leaving a `(288 / 121)^d ≈ 2.38^d` exponential safety margin!):
- `H1`: actual odd values `Odd (a (3 * k + 2))` satisfy `2 * ∑ a (3 * k + 2) ≤ 288^d`
  (zero `divMaxPow 2`, zero `Nat.log 2`).
- `H2`: even multiples `Even (a (3 * k + 2))` satisfy `2 * ∑ (a (3 * k + 2)).divMaxPow 2 ≤ 288^d`
  (zero `Nat.log 2`).

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2
open Classical

/-- Pure linear sum bound `≤ 288^d / 2` over actual odd class-1 terms `a (3 * k + 2)`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ k ∈ (Finset.range (11 ^ d / 3 + 2)).filter (fun k => Odd (a (3 * k + 2))),
      a (3 * k + 2)) ≤ 288 ^ d

/-- Pure linear sum bound `≤ 288^d / 2` over odd parts of even class-1 terms `a (3 * k + 2)`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ k ∈ (Finset.range (11 ^ d / 3 + 2)).filter (fun k => Even (a (3 * k + 2))),
      (a (3 * k + 2)).divMaxPow 2) ≤ 288 ^ d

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

private lemma odd_divMaxPow_eq {x : ℕ} (hx : Odd x) : x.divMaxPow 2 = x := by
  have h2 : ¬ 2 ∣ x := by obtain ⟨k, rfl⟩ := hx; omega
  have hv : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd h2
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  rw [hv, pow_zero, one_mul] at hspec
  exact hspec

private lemma growth_18_beats_11 {d : ℕ} (hd : 8 ≤ d) :
    8 * d * (11 ^ d / 3 + 2) ≤ 18 ^ d := by
  have hstrong : ∀ k : ℕ, 3 * (k + 8) * 11 ^ (k + 8) + 16 * (k + 8) ≤ 18 ^ (k + 8) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h1 : k + 1 + 8 = (k + 8) + 1 := by omega
      rw [h1, pow_succ 11, pow_succ 18]
      have hstep : 3 * (k + 8 + 1) * (11 ^ (k + 8) * 11) + 16 * (k + 8 + 1) ≤
          (3 * (k + 8) * 11 ^ (k + 8) + 16 * (k + 8)) * 18 := by
        have h11 : 33 * (k + 8 + 1) ≤ 54 * (k + 8) := by omega
        have h11' : 33 * (k + 8 + 1) * 11 ^ (k + 8) ≤ 54 * (k + 8) * 11 ^ (k + 8) :=
          Nat.mul_le_mul_right _ h11
        nlinarith
      exact hstep.trans (Nat.mul_le_mul_right 18 ih)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := hstrong k
  have hdiv : 8 * (k + 8) * (11 ^ (k + 8) / 3 + 2) ≤
      3 * (k + 8) * 11 ^ (k + 8) + 16 * (k + 8) := by
    have hd3 : 3 * (11 ^ (k + 8) / 3) ≤ 11 ^ (k + 8) := Nat.mul_div_le _ 3
    have hmul : 8 * (k + 8) * (11 ^ (k + 8) / 3) ≤ 3 * (k + 8) * (3 * (11 ^ (k + 8) / 3)) := by
      have : 8 * (k + 8) ≤ 9 * (k + 8) := by omega
      calc 8 * (k + 8) * (11 ^ (k + 8) / 3)
          ≤ 9 * (k + 8) * (11 ^ (k + 8) / 3) := Nat.mul_le_mul_right _ this
        _ = 3 * (k + 8) * (3 * (11 ^ (k + 8) / 3)) := by ring
    have hle : 3 * (k + 8) * (3 * (11 ^ (k + 8) / 3)) ≤ 3 * (k + 8) * 11 ^ (k + 8) :=
      Nat.mul_le_mul_left _ hd3
    nlinarith
  exact hdiv.trans h

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro h₁ h₂
  obtain ⟨D₁, hD₁⟩ := h₁
  obtain ⟨D₂, hD₂⟩ := h₂
  refine ⟨max (max D₁ D₂) 8, fun d hd => ?_⟩
  have hd1 : D₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : D₂ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd8 : 8 ≤ d := le_trans (le_max_right _ _) hd
  let M := 11 ^ d / 3 + 2
  let L := 4 * d
  have hodd := hD₁ d hd1
  have heven := hD₂ d hd2
  have hsplit :
      ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 =
      (∑ k ∈ (Finset.range M).filter (fun k => Odd (a (3 * k + 2))), a (3 * k + 2)) +
      (∑ k ∈ (Finset.range M).filter (fun k => Even (a (3 * k + 2))),
        (a (3 * k + 2)).divMaxPow 2) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.range M)
      (p := fun k => Odd (a (3 * k + 2))) (f := fun k => (a (3 * k + 2)).divMaxPow 2)).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => odd_divMaxPow_eq (Finset.mem_filter.mp hk).2
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Nat.not_odd_iff_even]
  have hlin_sum : ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 ≤ 288 ^ d := by
    change 2 * (∑ k ∈ (Finset.range M).filter (fun k => Odd (a (3 * k + 2))), a (3 * k + 2)) ≤
      288 ^ d at hodd
    change 2 * (∑ k ∈ (Finset.range M).filter (fun k => Even (a (3 * k + 2))),
      (a (3 * k + 2)).divMaxPow 2) ≤ 288 ^ d at heven
    omega
  have hlog :
      2 * 2 ^ L * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤
      2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range M, 2 * 2 ^ L * Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)
        ≤ ∑ k ∈ Finset.range M, (2 * L * 2 ^ L + (a (3 * k + 2)).divMaxPow 2) :=
          Finset.sum_le_sum fun k _ => two_pow_mul_log_le L _
      _ = (∑ _k ∈ Finset.range M, 2 * L * 2 ^ L) +
            ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := Finset.sum_add_distrib
      _ = 2 * L * 2 ^ L * M + ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm M]
  have h288 : 288 ^ d = 18 ^ d * 2 ^ L := by
    dsimp only [L]
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by decide, ← mul_pow]
    rfl
  have h2LM : 2 * L * 2 ^ L * M ≤ 18 ^ d * 2 ^ L := by
    have hg := growth_18_beats_11 hd8
    calc 2 * L * 2 ^ L * M = (8 * d * M) * 2 ^ L := by dsimp only [L]; ring
      _ ≤ 18 ^ d * 2 ^ L := Nat.mul_le_mul_right _ hg
  have hcomb : (2 * 2 ^ L) * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤
      (2 * 2 ^ L) * 18 ^ d := by
    have hR : (2 * 2 ^ L) * 18 ^ d = 2 * (18 ^ d * 2 ^ L) := by ring
    rw [hR]
    rw [h288] at hlin_sum
    linarith
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2_H1_R1
