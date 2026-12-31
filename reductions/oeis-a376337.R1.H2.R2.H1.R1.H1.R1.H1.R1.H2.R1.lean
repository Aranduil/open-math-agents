import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 4 = 3 → Squarefree (2 * p + 1) →
    500 < (2*p+1).primeFactors.card →
    p + 1 ≠ 2 * ∏ q ∈ (2*p+1).primeFactors, (q-1)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 4 = 3 → Squarefree (2 * p + 1) →
    500 < (2*p+1).primeFactors.card →
    p + 1 ≠ 2 * ∏ q ∈ (2*p+1).primeFactors, (q-1)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1
