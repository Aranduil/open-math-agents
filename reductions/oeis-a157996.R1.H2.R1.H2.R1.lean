import OMAReductions.R_oeis_a157996_R1_H2_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_oeis_a157996_R1_H2_R1_H2_R1

open OMA.S_oeis_a157996

def H1 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 600 → (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧
      (∃ r : ℕ, r.Prime ∧ p₁ < r ∧ r < p₂) ∧ q = 1 + p₁ + p₂

def H2 : Prop :=
  ∀ q : ℕ, 600 < q → (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧
      (∃ r : ℕ, r.Prime ∧ p₁ < r ∧ r < p₂) ∧ q = 1 + p₁ + p₂

theorem main : H1 → H2 → OMA.R_oeis_a157996_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 600
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a157996_R1_H2_R1_H2_R1
