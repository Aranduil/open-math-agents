import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R3

/-!
# A266191. Eliminating logarithms in R1.H1.R1.H1.R3.H1 via parity-decoupled linear first-moment sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R3.H1` (merged PR #404019).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R3.H1` requires the class-1 Cesàro binary-length average over `M = 11^d / 3`
blocks to be `≤ 15/4 * d`:
`4 * ∑_{k < M} Nat.log 2 ((a (3*k + 2)).divMaxPow 2) ≤ 15 * d * M`.

Using the elementary pure-`ℕ` tangent-line inequality `2 * 2^L * Nat.log 2 x ≤ 2 * L * 2^L + x`
at `L = 7 * d / 2` together with parity splitting of `a (3 * k + 2)`, we completely eliminate
`Nat.log 2` and split the linear odd-part sum into two independent halves:
- `H1`: linear sum of actual odd terms `a (3 * k + 2)` (no `divMaxPow 2`) along the class-1 track.
- `H2`: linear sum of odd parts `(a (3 * k + 2)).divMaxPow 2` over even terms along the class-1 track.

Since `11 < 2^(7/2) ≈ 11.3137`, each half decays geometrically below `d * (11^d / 3) * 2^(7*d/2)`.
Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R3_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1_H1_R3
open Classical

/-- Linear sum of actual odd terms along the class-1 track `3 * k + 2` (no `divMaxPow 2`). -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    4 * (∑ k ∈ (Finset.range (11 ^ d / 3)).filter (fun k => Odd (a (3 * k + 2))),
      a (3 * k + 2)) ≤ d * (11 ^ d / 3) * 2 ^ (7 * d / 2)

/-- Linear sum of odd parts of even terms along the class-1 track `3 * k + 2`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    4 * (∑ k ∈ (Finset.range (11 ^ d / 3)).filter (fun k => Even (a (3 * k + 2))),
      (a (3 * k + 2)).divMaxPow 2) ≤ d * (11 ^ d / 3) * 2 ^ (7 * d / 2)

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

private lemma odd_divMaxPow_self {x : ℕ} (hx : Odd x) : x.divMaxPow 2 = x := by
  have h2 : ¬ 2 ∣ x := by obtain ⟨m, rfl⟩ := hx; omega
  have hv : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd h2
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 x
  rw [hv, pow_zero, one_mul] at hspec
  exact hspec

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R3.H1 := by
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  refine ⟨max D1 D2, fun d hd => ?_⟩
  have hd1 : D1 ≤ d := le_trans (le_max_left D1 D2) hd
  have hd2 : D2 ≤ d := le_trans (le_max_right D1 D2) hd
  let M := 11 ^ d / 3
  let L := 7 * d / 2
  have hodd_eq :
      ∑ k ∈ (Finset.range M).filter (fun k => Odd (a (3 * k + 2))), (a (3 * k + 2)).divMaxPow 2 =
      ∑ k ∈ (Finset.range M).filter (fun k => Odd (a (3 * k + 2))), a (3 * k + 2) := by
    refine Finset.sum_congr rfl fun k hk => odd_divMaxPow_self (Finset.mem_filter.mp hk).2
  have heven_eq :
      (Finset.range M).filter (fun k => ¬ Odd (a (3 * k + 2))) =
      (Finset.range M).filter (fun k => Even (a (3 * k + 2))) := by
    ext k
    simp only [Finset.mem_filter, Nat.not_odd_iff_even]
  have hsplit :
      (∑ k ∈ (Finset.range M).filter (fun k => Odd (a (3 * k + 2))), a (3 * k + 2)) +
      (∑ k ∈ (Finset.range M).filter (fun k => Even (a (3 * k + 2))), (a (3 * k + 2)).divMaxPow 2) =
      ∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2 := by
    rw [← hodd_eq, ← heven_eq]
    exact Finset.sum_filter_add_sum_filter_not (Finset.range M)
      (fun k => Odd (a (3 * k + 2))) (fun k => (a (3 * k + 2)).divMaxPow 2)
  have hlin : 2 * (∑ k ∈ Finset.range M, (a (3 * k + 2)).divMaxPow 2) ≤ d * M * 2 ^ L := by
    have h1 := hD1 d hd1
    have h2 := hD2 d hd2
    change 4 * (∑ k ∈ (Finset.range M).filter (fun k => Odd (a (3 * k + 2))),
      a (3 * k + 2)) ≤ d * M * 2 ^ L at h1
    change 4 * (∑ k ∈ (Finset.range M).filter (fun k => Even (a (3 * k + 2))),
      (a (3 * k + 2)).divMaxPow 2) ≤ d * M * 2 ^ L at h2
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
  have hcomb :
      2 ^ L * (4 * (∑ k ∈ Finset.range M, Nat.log 2 ((a (3 * k + 2)).divMaxPow 2))) ≤
      2 ^ L * (15 * d * M) := by
    have h4L : 4 * L ≤ 14 * d := by dsimp only [L]; omega
    have h4LM : (4 * L + d) * (M * 2 ^ L) ≤ (15 * d) * (M * 2 ^ L) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R3_H1_R1
