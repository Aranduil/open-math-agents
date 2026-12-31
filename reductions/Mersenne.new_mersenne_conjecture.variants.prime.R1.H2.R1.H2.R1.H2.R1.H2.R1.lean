import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1276.
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Mersenne

def H1 : Prop :=
  ∀ k : ℕ, 638 < k → k ≤ 1276 → k.Prime → (mersenne k).Prime → ¬ (2 * mersenne k + 1).Prime →
    ((mersenne (mersenne k)).Prime ↔ Nat.GivesWagstaffPrime (mersenne k))

def H2 : Prop :=
  ∀ k : ℕ, 1276 < k → k.Prime → (mersenne k).Prime → ¬ (2 * mersenne k + 1).Prime →
    ((mersenne (mersenne k)).Prime ↔ Nat.GivesWagstaffPrime (mersenne k))

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1276
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1_H2_R1
