import OMAReductions.R_oeis_a240713_R2

/-!
Split tail 1000 < n at n = 2000.
-/

namespace OMA.R_oeis_a240713_R2_H2_R1

open OMA.S_oeis_a240713

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

/-- Finite range, checked by computation. -/

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

/-- Finite range, checked by computation. -/

theorem main : H1 → H2 → OMA.R_oeis_a240713_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a240713_R2_H2_R1
