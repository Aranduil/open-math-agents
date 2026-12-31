import OMAReductions.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b c d : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 1 ≤ a → a < b → 1 ≤ c → c < d →
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d

def H2 : Prop :=
  ∀ a b c d : ℕ, 300 < a → a ≤ 300 → 1 ≤ a → a < b → 1 ≤ c → c < d →
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 a b c d hlo
  by_cases h : a ≤ 300
  · exact h1 a b c d hlo h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos324_erdos_324_R1_H2_R2_H2_R1_H1_R1_H2_R1
