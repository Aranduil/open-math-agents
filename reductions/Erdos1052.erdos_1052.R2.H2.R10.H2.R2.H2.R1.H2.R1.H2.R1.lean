import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at c = 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, 600 < c → c ≤ 1200 → Odd c → 9 ≤ c → 1 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → c ≠ 3 ^ 7 * 139 ^ 2 →
    {a : ℕ | 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card ≤ a ∧
      c.primeFactors.card + S.card ≤ a + 1 ∧
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c) ∧
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
        r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
        r ∈ S)}.Finite

def H2 : Prop :=
  ∀ c : ℕ, 1200 < c → Odd c → 9 ≤ c → 1 ≤ c.primeFactors.card →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → c ≠ 3 ^ 7 * 139 ^ 2 →
    {a : ℕ | 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card ≤ a ∧
      c.primeFactors.card + S.card ≤ a + 1 ∧
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c) ∧
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
        r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
        r ∈ S)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 c hlo
  by_cases h : c ≤ 1200
  · exact h1 c hlo h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R2_H2_R1_H2_R1_H2_R1
