import OMAReductions.R_mo_370047_R1_H1_R1

/-!
Bisect H1 at x = 150.
-/

namespace OMA.R_mo_370047_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ x q α s : ℕ, x ≤ 150 → Odd x → 1 < x → IsSquare x → q.Prime → q % 4 = 1 → α % 4 = 1 → ¬ q ∣ s →
    sigma 1 (x ^ 2) = q ^ α * s ^ 2 → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

def H2 : Prop :=
  ∀ x q α s : ℕ, 150 < x → x ≤ 300 → Odd x → 1 < x → IsSquare x → q.Prime → q % 4 = 1 → α % 4 = 1 → ¬ q ∣ s →
    sigma 1 (x ^ 2) = q ^ α * s ^ 2 → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

theorem main : H1 → H2 → OMA.R_mo_370047_R1_H1_R1.H1 := by
  intro h1 h2 x q α s hhi
  by_cases h : x ≤ 150
  · exact h1 x q α s h
  · exact h2 x q α s (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_370047_R1_H1_R1_H1_R1
