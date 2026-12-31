import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1
import Mathlib

/-!
Threshold split for H1 of LeinsterGroup.infinitely_many_leinster_groups.R3.H2.R1 at
n = 137438691328. For smaller n the Euclid perfect number 2 ^ 18 * (2 ^ 19 - 1)
= 137438691328 works, since the Mersenne number 2 ^ 19 - 1 = 524287 is prime.
The leftover is the same statement for larger n.
-/

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 137438691328 → ∃ m : ℕ, n ≤ m ∧ Nat.Perfect m

def H2 : Prop :=
  ∀ n : ℕ, 137438691328 < n → ∃ m : ℕ, n ≤ m ∧ Nat.Perfect m

open ArithmeticFunction ArithmeticFunction.sigma in
-- Euclid's theorem, adapted from Mathlib's Archive/Wiedijk100Theorems/PerfectNumbers.lean.
private theorem perfect_euclid (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  have hs : σ 1 (2 ^ k) = mersenne (k + 1) := by
    simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
    norm_num
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    hs]
  · simp [pr, sigma_one_apply]
  · positivity

theorem H1_holds : H1 := by
  intro n hn
  refine ⟨2 ^ 18 * mersenne (18 + 1), le_trans hn (by norm_num [mersenne]),
    perfect_euclid 18 (by norm_num [mersenne])⟩

theorem main : H1 → H2 → OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 137438691328 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1_H1_R1
