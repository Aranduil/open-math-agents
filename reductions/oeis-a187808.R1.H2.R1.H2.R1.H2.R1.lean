import OMAReductions.R_oeis_a187808_R1_H2_R1_H2_R1

/-!
Split tail 5 < n at n = 305.
-/

namespace OMA.R_oeis_a187808_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 305 → n % 2 = 0 → 700 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → n % 2 = 0 → 700 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187808_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a187808_R1_H2_R1_H2_R1_H2_R1
