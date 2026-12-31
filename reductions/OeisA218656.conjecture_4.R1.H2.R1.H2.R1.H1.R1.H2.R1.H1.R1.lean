import OMAReductions.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (500999, 1001998] at n = 751498.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 500999 < n → n ≤ 751498 → Even n → ¬ (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧
    x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 →
      q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

def H2 : Prop :=
  ∀ n : ℕ, 751498 < n → n ≤ 1001998 → Even n → ¬ (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧
    x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 →
      q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 751498
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
