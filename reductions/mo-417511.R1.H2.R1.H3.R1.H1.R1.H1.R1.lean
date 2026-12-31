import OMAReductions.R_mo_417511_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_mo_417511_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 75 → 3 ≤ a → a ^ 2 ≤ b → Odd (a * b) →
    ∃ p : ℕ, p.Prime ∧ p < a * b ∧ (a * b - p) ^ 3 < (a * b) ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 75 < a → a ≤ 150 → 3 ≤ a → a ^ 2 ≤ b → Odd (a * b) →
    ∃ p : ℕ, p.Prime ∧ p < a * b ∧ (a * b - p) ^ 3 < (a * b) ^ 2

theorem main : H1 → H2 → OMA.R_mo_417511_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 75
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_417511_R1_H2_R1_H3_R1_H1_R1_H1_R1
