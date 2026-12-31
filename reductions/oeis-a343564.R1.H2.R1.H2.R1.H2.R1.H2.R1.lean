import OMAReductions.R_oeis_a343564_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 37248.
-/

namespace OMA.R_oeis_a343564_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 18624 < n → n ≤ 37248 → (¬ ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p) →
    (¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₁ < p₂ ∧ p₂ < n ∧ n < 2 * p₁) →
    (¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₃.Prime ∧ (2 * n - p₃).Prime ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n ∧ n < 3 * p₁) →
    n < OMA.S_oeis_a343564.a n

def H2 : Prop :=
  ∀ n : ℕ, 37248 < n → (¬ ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p) →
    (¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₁ < p₂ ∧ p₂ < n ∧ n < 2 * p₁) →
    (¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₃.Prime ∧ (2 * n - p₃).Prime ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n ∧ n < 3 * p₁) →
    n < OMA.S_oeis_a343564.a n

theorem main : H1 → H2 → OMA.R_oeis_a343564_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 37248
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a343564_R1_H2_R1_H2_R1_H2_R1_H2_R1
