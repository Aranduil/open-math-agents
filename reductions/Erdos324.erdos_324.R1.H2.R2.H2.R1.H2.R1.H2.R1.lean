import OMAReductions.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at a = 1200.
-/

namespace OMA.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c d : ℕ, 600 < a → a ≤ 1200 → 1 ≤ a → a < b → 1 ≤ c → c < d →
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d

def H2 : Prop :=
  ∀ a b c d : ℕ, 1200 < a → 1 ≤ a → a < b → 1 ≤ c → c < d →
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b c d hlo
  by_cases h : a ≤ 1200
  · exact h1 a b c d hlo h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H2_R1_H2_R1
