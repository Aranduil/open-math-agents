import OMAReductions.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at e = 1220.
-/

namespace OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ e : ℕ, 610 < e → e ≤ 1220 → OeisA249609.isEvil ((2 ^ e).choose 2) = false →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e - 1) ∧
      OeisA249609.isEvil ((2 ^ e).choose k) = true

def H2 : Prop :=
  ∀ e : ℕ, 1220 < e → OeisA249609.isEvil ((2 ^ e).choose 2) = false →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e - 1) ∧
      OeisA249609.isEvil ((2 ^ e).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 e hlo
  by_cases h : e ≤ 1220
  · exact h1 e hlo h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1
