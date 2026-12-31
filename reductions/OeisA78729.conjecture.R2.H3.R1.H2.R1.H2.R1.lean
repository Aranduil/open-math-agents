import OMAReductions.R_OeisA78729_conjecture_R2_H3_R1_H2_R1

/-!
Refine H2 at m = 1400.
-/

namespace OMA.R_OeisA78729_conjecture_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 700 < m → m ≤ 1400 → ∃ x : ℕ, m + 1 < x ∧
    (1 + x * ∏ j ∈ Finset.range m, (x^2 - (j + 1)^2)).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1400 < m → ∃ x : ℕ, m + 1 < x ∧
    (1 + x * ∏ j ∈ Finset.range m, (x^2 - (j + 1)^2)).Prime

theorem main : H1 → H2 → OMA.R_OeisA78729_conjecture_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1400
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA78729_conjecture_R2_H3_R1_H2_R1_H2_R1
