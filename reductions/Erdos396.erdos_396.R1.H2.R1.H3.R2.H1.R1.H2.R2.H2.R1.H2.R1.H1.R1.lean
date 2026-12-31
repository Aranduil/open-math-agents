import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (317, 634] at k = 475.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 317 < k → k ≤ 475 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ X : ℕ, ∃ S : Finset ℕ,
      (k + 2) * (∑ p ∈ (Finset.Ioc (k + 2) (2 * (k + 2))).filter Nat.Prime,
        2 * (p - 1) ^ (Nat.log p X + 1)) < S.card ∧
      ∀ n ∈ S, n < X ∧ k + 2 ≤ n ∧
        ((k + 2).factorial *
          ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
        ∀ i < k + 2, ∀ p : ℕ, p.Prime → k + 2 < p → 2 * i < p → p ∣ n - i →
          ((n - i) / p).factorization p < ((n - i) / p).centralBinom.factorization p

def H2 : Prop :=
  ∀ k : ℕ, 475 < k → k ≤ 634 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ X : ℕ, ∃ S : Finset ℕ,
      (k + 2) * (∑ p ∈ (Finset.Ioc (k + 2) (2 * (k + 2))).filter Nat.Prime,
        2 * (p - 1) ^ (Nat.log p X + 1)) < S.card ∧
      ∀ n ∈ S, n < X ∧ k + 2 ≤ n ∧
        ((k + 2).factorial *
          ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
        ∀ i < k + 2, ∀ p : ℕ, p.Prime → k + 2 < p → 2 * i < p → p ∣ n - i →
          ((n - i) / p).factorization p < ((n - i) / p).centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 475
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
