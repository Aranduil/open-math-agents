import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at M = 1200.
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 600 < M → M ≤ 1200 → ∃ L : ℕ, ∀ D : ℕ, L ≤ D → 0 < D →
    ∀ a b : ℤ, 0 ≤ a → a < D → 0 ≤ b → b < D →
      (64 * (M : ℤ)^3) * |a - b| > D →
      ∃ n : ℕ, 0 < n ∧ ∃ p q : ℤ,
        (M : ℤ) * n * (|n * a - p * D| + n) * (|n * b - q * D| + n) ≤ (D : ℤ)^2

def H2 : Prop :=
  ∀ M : ℕ, 1200 < M → ∃ L : ℕ, ∀ D : ℕ, L ≤ D → 0 < D →
    ∀ a b : ℤ, 0 ≤ a → a < D → 0 ≤ b → b < D →
      (64 * (M : ℤ)^3) * |a - b| > D →
      ∃ n : ℕ, 0 < n ∧ ∃ p q : ℤ,
        (M : ℤ) * n * (|n * a - p * D| + n) * (|n * b - q * D| + n) ≤ (D : ℤ)^2

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 1200
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
