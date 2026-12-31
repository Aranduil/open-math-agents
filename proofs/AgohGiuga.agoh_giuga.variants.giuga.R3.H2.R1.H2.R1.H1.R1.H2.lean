import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H1_R1
import Mathlib
open Real

open Finset

namespace PrimeLogarithmicSum

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.1 hp).2 k lo this

private def basis : ℕ := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990

private theorem basis_eq : primorial 363 = basis := by decide +kernel

private def validPrime (n : ℕ) : Bool :=
  if n ≤ 363 then sieve n else Nat.gcd n basis == 1

private theorem validPrime_spec {n : ℕ} (bound : n ≤ 131072) (h : validPrime n = true) :
    n.Prime := by
  by_cases low : n ≤ 363
  · exact (sieve_spec _).1 (by simpa [validPrime, low] using h)
  · have cop : Nat.gcd n basis = 1 := by simpa [validPrime, low] using h
    by_contra bad
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have small := Nat.minFac_sq_le_self (show 0 < n by omega) bad
    have fd : n.minFac ≤ 363 := by
      by_contra! h
      have sq := Nat.pow_le_pow_left (show 364 ≤ n.minFac by omega) 2
      omega
    have div : n.minFac ∣ Nat.gcd n basis := Nat.dvd_gcd (Nat.minFac_dvd n)
      (basis_eq ▸ fac.dvd_primorial_iff.2 fd)
    rw [cop] at div
    exact fac.ne_one (Nat.dvd_one.1 div)

private def denominator (a k : ℕ) : ℕ :=
  3 * 10000000000 * (a + 2 ^ k) ^ 3

private def numerator (a k : ℕ) : ℕ :=
  3 * k * 6931471803 * (a + 2 ^ k) ^ 3 +
    6 * 10000000000 * (a - 2 ^ k) * (a + 2 ^ k) ^ 2 +
    2 * 10000000000 * (a - 2 ^ k) ^ 3

private theorem lower_log {a k : ℕ} (hk : 2 ^ k ≤ a) :
    (numerator a k : ℝ) / (denominator a k : ℝ) ≤ log a := by
  let q : ℝ := (2 : ℝ) ^ k
  let A : ℝ := a
  have hq : 0 < q := by dsimp [q]; positivity
  have hle : q ≤ A := by dsimp [q, A]; exact_mod_cast hk
  have ha : 0 < A := hq.trans_le hle
  have pos : 0 < A + q := by positivity
  let t := (A - q) / (A + q)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hle) pos.le
  have h1 : t < 1 := (div_lt_one pos).2 (by linarith)
  have h := sum_range_le_log_div h0 h1 2
  norm_num [Finset.sum_range_succ] at h
  have eq : (1 + t) / (1 - t) = A / q := by
    have den : 1 - t ≠ 0 := by linarith
    dsimp [t] at den ⊢
    field_simp [hq.ne', pos.ne', den]
    <;> ring
  rw [eq, log_div ha.ne' hq.ne'] at h
  have lg : log q = k * log 2 := by dsimp [q]; rw [log_pow]
  rw [lg] at h
  have log2 : (6931471803 / 10000000000 : ℝ) ≤ log 2 := by
    have h' := log_two_gt_d9.le
    norm_num at h' ⊢
    exact h'
  have scaled := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have identity :
      (numerator a k : ℝ) / (denominator a k : ℝ) =
        (k : ℝ) * (6931471803 / 10000000000) + 2 * (t + t ^ 3 / 3) := by
    unfold numerator denominator
    push_cast [Nat.cast_sub hk]
    have nz : (a : ℝ) + (2 : ℝ) ^ k ≠ 0 := pos.ne'
    dsimp [t, A, q]
    field_simp [nz]
    <;> ring
  rw [identity]
  change _ ≤ log A
  linarith only [h, scaled]

private def scaled (n : ℕ) : ℕ :=
  if validPrime n then
    let k := Nat.log 2 n
    10000000 * numerator n k / (n * denominator n k)
  else 0

private theorem scaled_le {n : ℕ} (prime : n.Prime) :
    (scaled n : ℝ) ≤ 10000000 * (log n / n) := by
  by_cases ok : validPrime n = true
  · let k := Nat.log 2 n
    have hk : 2 ^ k ≤ n := Nat.pow_log_le_self 2 prime.ne_zero
    have np : 0 < (n : ℝ) := by exact_mod_cast prime.pos
    have dp : 0 < (denominator n k : ℝ) := by
      unfold denominator
      push_cast
      positivity
    rw [scaled, if_pos ok]
    change ((10000000 * numerator n k / (n * denominator n k) : ℕ) : ℝ) ≤ _
    calc
      _ ≤ (10000000 : ℝ) * (numerator n k : ℝ) / ((n : ℝ) * (denominator n k : ℝ)) := by
        apply (le_div_iff₀ (mul_pos np dp)).2
        exact_mod_cast Nat.div_mul_le_self (10000000 * numerator n k) (n * denominator n k)
      _ = 10000000 * (((numerator n k : ℝ) / (denominator n k : ℝ)) / n) := by
        field_simp [np.ne', dp.ne']
      _ ≤ 10000000 * (log n / n) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (lower_log hk) np.le) (by norm_num)
  · rw [scaled, if_neg ok, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (div_nonneg
      (log_nonneg (by exact_mod_cast prime.one_le)) (Nat.cast_nonneg n))

private def chunk (i : ℕ) : ℕ :=
  ∑ j ∈ range 4096, scaled (4096 * i + j)

private theorem chunks (m : ℕ) :
    ∑ i ∈ range m, chunk i = ∑ n ∈ range (4096 * m), scaled n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    rfl

private def totals : ℕ → ℕ
  | 0 => 70055534
  | 1 => 6827285
  | 2 => 4032988
  | 3 => 2895903
  | 4 => 2201809
  | 5 => 1841279
  | 6 => 1527079
  | 7 => 1305487
  | 8 => 1191391
  | 9 => 1033204
  | 10 => 968807
  | 11 => 851886
  | 12 => 807217
  | 13 => 753892
  | 14 => 676012
  | 15 => 632517
  | 16 => 599453
  | 17 => 584883
  | 18 => 545313
  | 19 => 508430
  | 20 => 478138
  | 21 => 470389
  | 22 => 446356
  | 23 => 419777
  | 24 => 419834
  | 25 => 382529
  | 26 => 371585
  | 27 => 358223
  | 28 => 349699
  | 29 => 346487
  | 30 => 324869
  | 31 => 319947
  | _ => 0

theorem ckd1 (ν0 : _) (ν1 : _) (h : chunk ν0 = totals ν1 := by decide +kernel) :
    chunk ν0 = totals ν1 := h

private def chunk0 := ckd1 0 0

private def chunk1 := ckd1 1 1

private def chunk2 := ckd1 2 2

private def chunk3 := ckd1 3 3

private def chunk4 := ckd1 4 4

private def chunk5 := ckd1 5 5

private def chunk6 := ckd1 6 6

private def chunk7 := ckd1 7 7

private def chunk8 := ckd1 8 8

private def chunk9 := ckd1 9 9

private def chunk10 := ckd1 10 10

private def chunk11 := ckd1 11 11

private def chunk12 := ckd1 12 12

private def chunk13 := ckd1 13 13

private def chunk14 := ckd1 14 14

private def chunk15 := ckd1 15 15

private def chunk16 := ckd1 16 16

private def chunk17 := ckd1 17 17

private def chunk18 := ckd1 18 18

private def chunk19 := ckd1 19 19

private def chunk20 := ckd1 20 20

private def chunk21 := ckd1 21 21

private def chunk22 := ckd1 22 22

private def chunk23 := ckd1 23 23

private def chunk24 := ckd1 24 24

private def chunk25 := ckd1 25 25

private def chunk26 := ckd1 26 26

private def chunk27 := ckd1 27 27

private def chunk28 := ckd1 28 28

private def chunk29 := ckd1 29 29

private def chunk30 := ckd1 30 30

private def chunk31 := ckd1 31 31

private theorem checked (i : ℕ) (hi : i < 32) : chunk i = totals i := by
  interval_cases i
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31

private theorem exact_total : (∑ n ∈ range 131072, scaled n) = 104528202 := by
  change (∑ n ∈ range (4096 * 32), scaled n) = _
  rw [← chunks]
  calc
    (∑ i ∈ range 32, chunk i) = ∑ i ∈ range 32, totals i :=
      sum_congr rfl fun i hi => checked i (mem_range.1 hi)
    _ = 104528202 := by decide +kernel

theorem lower : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  let S := (range 131072).filter Nat.Prime
  let T := (Ioc 0 (2 ^ 17 : ℕ)).filter Nat.Prime
  have subset : S ⊆ T := by
    intro p h
    obtain ⟨hp, hprime⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨hprime.pos,
      by have h := mem_range.1 hp; norm_num; omega⟩, hprime⟩
  have totals_eq : (∑ p ∈ S, scaled p) = 104528202 := by
    change (∑ p ∈ (range 131072).filter Nat.Prime, scaled p) = _
    rw [sum_filter, ← exact_total]
    apply sum_congr rfl
    intro p hp
    by_cases h : p.Prime
    · simp [h]
    · have not_valid : ¬ validPrime p = true := by
        intro hv
        exact h (validPrime_spec (by have hh := mem_range.1 hp; omega) hv)
      simp [h, scaled, not_valid]
  have hsum : (104528202 : ℝ) ≤ 10000000 * ∑ p ∈ S, log (p : ℝ) / p := by
    calc
      (104528202 : ℝ) = ((∑ p ∈ S, scaled p : ℕ) : ℝ) := by
        exact_mod_cast totals_eq.symm
      _ ≤ _ := by
        rw [Nat.cast_sum, mul_sum]
        exact sum_le_sum fun p hp => scaled_le (mem_filter.1 hp).2
  have hlog := log_two_lt_d9
  have hs : 15 * log 2 ≤ ∑ p ∈ S, log (p : ℝ) / p := by
    linarith
  exact hs.trans (sum_le_sum_of_subset_of_nonneg subset (by
    intro p hp _
    have hprime := (mem_filter.1 hp).2
    exact div_nonneg (log_nonneg (by exact_mod_cast hprime.one_le)) (Nat.cast_nonneg p)))

end PrimeLogarithmicSum

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H1_R1.H2 :=
  PrimeLogarithmicSum.lower