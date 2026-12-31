import OMAReductions.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at j = 1288.
-/

namespace OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, 644 < j → j ≤ 1288 → j.Prime → (∃ k : ℕ, j - 1 = 2 ^ k) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (2 * p ^ (j - 1) = q + 1 ∨ (p = 3 ∧ q = 2 * p ^ (j - 1) + 1) ∨
        (q % 4 = 1 ∧ 2 * q = p ^ (j - 1) + 1))

def H2 : Prop :=
  ∀ j : ℕ, 1288 < j → j.Prime → (∃ k : ℕ, j - 1 = 2 ^ k) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (2 * p ^ (j - 1) = q + 1 ∨ (p = 3 ∧ q = 2 * p ^ (j - 1) + 1) ∨
        (q % 4 = 1 ∧ 2 * q = p ^ (j - 1) + 1))

theorem main : H1 → H2 → OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 1288
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
