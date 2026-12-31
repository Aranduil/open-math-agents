import OMAReductions.R_oeis_a239546_R2_H3_R1_H2_R1

/-!
Refine H2 at t = 1200.
-/

namespace OMA.R_oeis_a239546_R2_H3_R1_H2_R1_H2_R1

open ArithmeticFunction Finset OMA.S_oeis_a239546
open scoped sigma

def H1 : Prop :=
  ∀ t d k : ℕ, 600 < t → t ≤ 1200 → Odd t → 0 < d → 1 < k → t = d*k →
    σ 1 t + d = 2*t → 9 ≤ t.primeFactors.card → t.Coprime (2*k-1)

def H2 : Prop :=
  ∀ t d k : ℕ, 1200 < t → Odd t → 0 < d → 1 < k → t = d*k →
    σ 1 t + d = 2*t → 9 ≤ t.primeFactors.card → t.Coprime (2*k-1)

theorem main : H1 → H2 → OMA.R_oeis_a239546_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 t d k hlo
  by_cases h : t ≤ 1200
  · exact h1 t d k hlo h
  · exact h2 t d k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a239546_R2_H3_R1_H2_R1_H2_R1
