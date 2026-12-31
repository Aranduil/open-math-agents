import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p q : ℕ, 600 < n → n ≤ 1200 → 5000 < n → n / 2 < p → p ≤ q → p.Prime → q.Prime →
    p * q < n * n → n ∣ p * q - 1 →
    ∃ j : ℕ, 0 < j ∧ j < n ∧ (n * j + 1).Coprime p.factorial

def H2 : Prop :=
  ∀ n p q : ℕ, 1200 < n → 5000 < n → n / 2 < p → p ≤ q → p.Prime → q.Prime →
    p * q < n * n → n ∣ p * q - 1 →
    ∃ j : ℕ, 0 < j ∧ j < n ∧ (n * j + 1).Coprime p.factorial

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p q hlo
  by_cases h : n ≤ 1200
  · exact h1 n p q hlo h
  · exact h2 n p q (Nat.lt_of_not_ge h)

end OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
