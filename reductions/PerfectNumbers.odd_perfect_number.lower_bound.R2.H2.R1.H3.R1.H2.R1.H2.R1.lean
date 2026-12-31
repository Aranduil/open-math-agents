import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H2_R1_H2_R1

open Nat

def H1 : Prop :=
  ∀ n q k m : ℕ, 600 < n → n ≤ 1200 → Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) → q.Prime → q % 4 = 1 →
    k % 4 = 1 → ¬ q ∣ m → n = q ^ k * m ^ 2 →
      101 ≤ k + 2 * m.primeFactorsList.length

def H2 : Prop :=
  ∀ n q k m : ℕ, 1200 < n → Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) → q.Prime → q % 4 = 1 →
    k % 4 = 1 → ¬ q ∣ m → n = q ^ k * m ^ 2 →
      101 ≤ k + 2 * m.primeFactorsList.length

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n q k m hlo
  by_cases h : n ≤ 1200
  · exact h1 n q k m hlo h
  · exact h2 n q k m (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H2_R1_H2_R1
