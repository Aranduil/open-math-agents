import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p a : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → p % 4 = 3 → 2 ≤ a → Squarefree (2*p^a+1) →
    500 < (2*p^a+1).primeFactors.card → 2^502 ∣ p^(a-1)*(p-1)+2 →
    p^(a-1)*(p-1)+2 ≠ 2 * ∏ q ∈ (2*p^a+1).primeFactors, (q-1)

def H2 : Prop :=
  ∀ p a : ℕ, 300 < p → p ≤ 300 → p.Prime → p % 4 = 3 → 2 ≤ a → Squarefree (2*p^a+1) →
    500 < (2*p^a+1).primeFactors.card → 2^502 ∣ p^(a-1)*(p-1)+2 →
    p^(a-1)*(p-1)+2 ≠ 2 * ∏ q ∈ (2*p^a+1).primeFactors, (q-1)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 p a hlo
  by_cases h : p ≤ 300
  · exact h1 p a hlo h
  · exact h2 p a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1
