import OMAReductions.R_OeisA261876_conjecture_1_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA261876_conjecture_1_R2_H2_R1

open OeisA261876

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n → n % 8 = 7 →
    ¬ (∃ r s d v w : ℕ, 0 < d ∧ 0 < v ∧
      (r ^ 2 + 4 * v = 5 * s ^ 2 ∨ 5 * s ^ 2 + 4 * v = r ^ 2) ∧
      n = d ^ 2 * (4 * (r * s) ^ 2 + 2 * v ^ 2) + w ^ 2) →
    ¬ (∃ d w : ℕ, 0 < d ∧ n = 14 * d ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < z ∧
      IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → n % 8 = 7 →
    ¬ (∃ r s d v w : ℕ, 0 < d ∧ 0 < v ∧
      (r ^ 2 + 4 * v = 5 * s ^ 2 ∨ 5 * s ^ 2 + 4 * v = r ^ 2) ∧
      n = d ^ 2 * (4 * (r * s) ^ 2 + 2 * v ^ 2) + w ^ 2) →
    ¬ (∃ d w : ℕ, 0 < d ∧ n = 14 * d ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < z ∧
      IsSquare ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z)

theorem main : H1 → H2 → OMA.R_OeisA261876_conjecture_1_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA261876_conjecture_1_R2_H2_R1
