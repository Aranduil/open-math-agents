import OMAReductions.R_oeis_a247834_R2_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a247834_R2_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a247834

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → p.Prime → q.Prime → 5 ≤ p → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (p^3).sqrt.primeCounting + 2 ≤ (q^3).sqrt.primeCounting

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → p.Prime → q.Prime → 5 ≤ p → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (p^3).sqrt.primeCounting + 2 ≤ (q^3).sqrt.primeCounting

theorem main : H1 → H2 → OMA.R_oeis_a247834_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247834_R2_H2_R1_H2_R1_H2_R1
