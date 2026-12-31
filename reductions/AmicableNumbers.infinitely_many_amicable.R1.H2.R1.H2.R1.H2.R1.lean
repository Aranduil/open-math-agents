import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of AmicableNumbers.infinitely_many_amicable.R1.H2.R1.H2.R1 at N = 9363584.
  For 1077890 < N ≤ 9363584, Thabit's pair (9363584, 9437056) with
  9363584 = 2 ^ 7 * 191 * 383 and 9437056 = 2 ^ 7 * 73727 witnesses H1.
  The leftover is the same statement for N > 9363584.
-/

namespace OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.sigma

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp

private lemma sigma_mul_prime {a p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ a) :
    σ 1 (a * p) = σ 1 a * (p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hnd).symm),
      sigma_prime hp]

private lemma sigma_128 : σ 1 128 = 255 := by
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  decide

private lemma sigma_9363584 : σ 1 9363584 = 9363584 + 9437056 := by
  rw [show (9363584 : ℕ) = 24448 * 383 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      show (24448 : ℕ) = 128 * 191 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      sigma_128]

private lemma sigma_9437056 : σ 1 9437056 = 9363584 + 9437056 := by
  rw [show (9437056 : ℕ) = 128 * 73727 by norm_num,
      sigma_mul_prime (by norm_num) (by norm_num),
      sigma_128]

def H1 : Prop :=
  ∀ N : ℕ, 1077890 < N → N ≤ 9363584 →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

def H2 : Prop :=
  ∀ N : ℕ, 9363584 < N →
    ∃ a b : ℕ, N ≤ a ∧ a ≠ b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

theorem H1_holds : H1 := by
  intro N _ hN
  exact ⟨9363584, 9437056, hN, by omega, sigma_9363584, sigma_9437056⟩

theorem main : H1 → H2 → OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hgt
  rcases Nat.lt_or_ge 9363584 N with h | h
  · exact h2 N h
  · exact h1 N hgt h

end OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1_H2_R1_H2_R1
