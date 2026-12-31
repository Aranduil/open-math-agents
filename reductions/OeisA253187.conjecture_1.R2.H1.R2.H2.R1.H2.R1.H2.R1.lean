import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 600 < d → d ≤ 1200 → Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    (∀ p : ℕ, Nat.Prime p → ¬ p ∣ 6 →
      ∃ a b c : ℤ, (p : ℤ) ∣ (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 - (d : ℤ))) →
    ∃ a b c : ℕ, 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

def H2 : Prop :=
  ∀ d : ℕ, 1200 < d → Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    (∀ p : ℕ, Nat.Prime p → ¬ p ∣ 6 →
      ∃ a b c : ℤ, (p : ℤ) ∣ (2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 - (d : ℤ))) →
    ∃ a b c : ℕ, 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1200
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1_H2_R1_H2_R1
