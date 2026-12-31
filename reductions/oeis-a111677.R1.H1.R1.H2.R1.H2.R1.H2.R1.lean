import OMAReductions.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1212.
-/

namespace OMA.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 606 < m → m ≤ 1212 → (m % 10 = 1 ∨ m % 10 = 9) → m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧
      p₁ < p₂ ∧ p₂ < m * q

def H2 : Prop :=
  ∀ m : ℕ, 1212 < m → (m % 10 = 1 ∨ m % 10 = 9) → m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧
      p₁ < p₂ ∧ p₂ < m * q

theorem main : H1 → H2 → OMA.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1212
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1_H2_R1
