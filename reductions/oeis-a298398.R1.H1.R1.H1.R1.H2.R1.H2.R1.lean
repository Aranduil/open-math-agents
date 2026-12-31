import OMAReductions.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a t : ℕ, 600 < a → a ≤ 1200 → Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧ b % t = 1 ∧
    ((b ^ (2 ^ (a + 1)) + 1) / 2).Prime

def H2 : Prop :=
  ∀ a t : ℕ, 1200 < a → Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧ b % t = 1 ∧
    ((b ^ (2 ^ (a + 1)) + 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a t hlo
  by_cases h : a ≤ 1200
  · exact h1 a t hlo h
  · exact h2 a t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1_H2_R1
