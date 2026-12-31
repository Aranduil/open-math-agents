import OMAReductions.R_oeis_a073316_R1_H2_R1

/-!
Split tail 70 < n at n = 370.
-/

namespace OMA.R_oeis_a073316_R1_H2_R1_H2_R1

open OMA.S_oeis_a073316

def H1 : Prop :=
  ∀ n : ℕ, 70 < n → n ≤ 370 → (2 ≤ n → ∀ j : ℕ, 1 ≤ j → j < n →
      ∃ d : ℕ, 0 < d ∧ d < 2 * n ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 370 < n → (2 ≤ n → ∀ j : ℕ, 1 ≤ j → j < n →
      ∃ d : ℕ, 0 < d ∧ d < 2 * n ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a073316_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 370
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a073316_R1_H2_R1_H2_R1
