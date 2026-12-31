import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (319, 638] at k = 478.
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Mersenne

def H1 : Prop :=
  ∀ k : ℕ, 319 < k → k ≤ 478 → k.Prime → (mersenne k).Prime → ¬ (2 * mersenne k + 1).Prime →
    ((mersenne (mersenne k)).Prime ↔ Nat.GivesWagstaffPrime (mersenne k))

def H2 : Prop :=
  ∀ k : ℕ, 478 < k → k ≤ 638 → k.Prime → (mersenne k).Prime → ¬ (2 * mersenne k + 1).Prime →
    ((mersenne (mersenne k)).Prime ↔ Nat.GivesWagstaffPrime (mersenne k))

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 478
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R1_H2_R1_H2_R1_H2_R1_H1_R1
