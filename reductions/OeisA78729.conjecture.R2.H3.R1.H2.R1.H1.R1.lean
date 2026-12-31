import OMAReductions.R_OeisA78729_conjecture_R2_H3_R1_H2_R1

/-!
Bisect H1 band (350, 700] at m = 525.
-/

namespace OMA.R_OeisA78729_conjecture_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 350 < m → m ≤ 525 → ∃ x : ℕ, m + 1 < x ∧
    (1 + x * ∏ j ∈ Finset.range m, (x^2 - (j + 1)^2)).Prime

def H2 : Prop :=
  ∀ m : ℕ, 525 < m → m ≤ 700 → ∃ x : ℕ, m + 1 < x ∧
    (1 + x * ∏ j ∈ Finset.range m, (x^2 - (j + 1)^2)).Prime

theorem main : H1 → H2 → OMA.R_OeisA78729_conjecture_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 525
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA78729_conjecture_R2_H3_R1_H2_R1_H1_R1
