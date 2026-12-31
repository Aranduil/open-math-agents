import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1

/-!
Split tail 16400 < n at n = 17400.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 16400 < n → n ≤ 17400 → Odd n → ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime))

def H2 : Prop :=
  ∀ n : ℕ, 17400 < n → Odd n → ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime))

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 17400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1_H2_R1
