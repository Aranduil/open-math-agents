import OMAReductions.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 137438957544.
-/

namespace OMA.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 68719478772 < n → n ≤ 137438957544 → (2 * n + 1) % 43730115 = 0 → (2 * n + 1) % 7 = 5 →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
      ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

def H2 : Prop :=
  ∀ n : ℕ, 137438957544 < n → (2 * n + 1) % 43730115 = 0 → (2 * n + 1) % 7 = 5 →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
      ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 137438957544
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1_H2_R1
