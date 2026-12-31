import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2 (fermat_to_pow_add_one)

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ T : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) → n.factorization 3 = 11 →
    5 ∣ n → 16 ≤ k → Odd u → padicValNat 2 n = 2 ^ k * u →
    ∀ p ∈ (2 ^ (padicValNat 2 n) + 1).primeFactors,
      ∃ j : ℕ, Odd j ∧ j ≤ T ∧ p ∣ 2 ^ (2 ^ k * j) + 1

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ T : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) → n.factorization 3 = 11 →
    5 ∣ n → 16 ≤ k → Odd u → padicValNat 2 n = 2 ^ k * u →
    ∀ p ∈ (2 ^ (padicValNat 2 n) + 1).primeFactors,
      ∃ j : ℕ, Odd j ∧ j ≤ T ∧ p ∣ 2 ^ (2 ^ k * j) + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
