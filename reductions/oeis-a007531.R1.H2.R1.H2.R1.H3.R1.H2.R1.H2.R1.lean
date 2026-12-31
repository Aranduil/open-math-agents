import OMAReductions.R_oeis_a007531_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a007531_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 600 < n → n ≤ 1200 → 4096 < k → k + 1 < n → n % 12 = 5 →
    (∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n)) →
    n ^ 3 - n ≠ k.factorial

def H2 : Prop :=
  ∀ n k : ℕ, 1200 < n → 4096 < k → k + 1 < n → n % 12 = 5 →
    (∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n)) →
    n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → OMA.R_oeis_a007531_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 1200
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007531_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
