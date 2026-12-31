import OMAReductions.R_oeis_a387889_R2

/-!
Split H2 at g = 300.
-/

namespace OMA.R_oeis_a387889_R2_H2_R1

open OMA.S_oeis_a387889

def H1 : Prop :=
  ∀ g : ℕ, g ≤ 300 → g = 4 ∨ g = 6 ∨ g = 8 →
    ∀ s t g₀ : ℕ, 2187 < t → s < t → g < g₀ → GapAt s g₀ → GapAt t g →
      (∀ n : ℕ, s < n → n < t → ∀ d, ¬ GapAt n d) → False

def H2 : Prop :=
  ∀ g : ℕ, 300 < g → g = 4 ∨ g = 6 ∨ g = 8 →
    ∀ s t g₀ : ℕ, 2187 < t → s < t → g < g₀ → GapAt s g₀ → GapAt t g →
      (∀ n : ℕ, s < n → n < t → ∀ d, ¬ GapAt n d) → False

theorem main : H1 → H2 → OMA.R_oeis_a387889_R2.H2 := by
  intro h1 h2 g
  by_cases hle : g ≤ 300
  · exact h1 g hle
  · exact h2 g (by omega)

end OMA.R_oeis_a387889_R2_H2_R1
