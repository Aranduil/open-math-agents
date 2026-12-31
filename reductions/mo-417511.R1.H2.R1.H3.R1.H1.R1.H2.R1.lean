import OMAReductions.R_mo_417511_R1_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_mo_417511_R1_H2_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 3 ≤ a → a ^ 2 ≤ b → Odd (a * b) →
    ∃ p : ℕ, p.Prime ∧ p < a * b ∧ (a * b - p) ^ 3 < (a * b) ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → a ≤ 300 → 3 ≤ a → a ^ 2 ≤ b → Odd (a * b) →
    ∃ p : ℕ, p.Prime ∧ p < a * b ∧ (a * b - p) ^ 3 < (a * b) ^ 2

theorem main : H1 → H2 → OMA.R_mo_417511_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 300
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_mo_417511_R1_H2_R1_H3_R1_H1_R1_H2_R1
