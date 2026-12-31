import OMAReductions.R_oeis_a230194_R1_H2_R1_H2_R1

/-!
Split tail 5 < n at n = 305.
-/

namespace OMA.R_oeis_a230194_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 305 → 1005 < n → 3150 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧ (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → 1005 < n → 3150 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧ (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧ (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230194_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230194_R1_H2_R1_H2_R1_H2_R1
