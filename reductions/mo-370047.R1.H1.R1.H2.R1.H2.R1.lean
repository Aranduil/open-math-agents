import OMAReductions.R_mo_370047_R1_H1_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_mo_370047_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ x q α s : ℕ, 600 < x → x ≤ 1200 → Odd x → 1 < x → IsSquare x → q.Prime → q % 4 = 1 → α % 4 = 1 → ¬ q ∣ s →
    sigma 1 (x ^ 2) = q ^ α * s ^ 2 → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

def H2 : Prop :=
  ∀ x q α s : ℕ, 1200 < x → Odd x → 1 < x → IsSquare x → q.Prime → q % 4 = 1 → α % 4 = 1 → ¬ q ∣ s →
    sigma 1 (x ^ 2) = q ^ α * s ^ 2 → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

theorem main : H1 → H2 → OMA.R_mo_370047_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 x q α s hlo
  by_cases h : x ≤ 1200
  · exact h1 x q α s hlo h
  · exact h2 x q α s (Nat.lt_of_not_ge h)

end OMA.R_mo_370047_R1_H1_R1_H2_R1_H2_R1
