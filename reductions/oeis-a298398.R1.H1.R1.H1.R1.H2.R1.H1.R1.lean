import OMAReductions.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a t : ℕ, 300 < a → a ≤ 450 → Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧ b % t = 1 ∧
    ((b ^ (2 ^ (a + 1)) + 1) / 2).Prime

def H2 : Prop :=
  ∀ a t : ℕ, 450 < a → a ≤ 600 → Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧ b % t = 1 ∧
    ((b ^ (2 ^ (a + 1)) + 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a t hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a t hlo h
  · exact h2 a t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a298398_R1_H1_R1_H1_R1_H2_R1_H1_R1
