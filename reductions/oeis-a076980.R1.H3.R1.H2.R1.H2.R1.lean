import OMAReductions.R_oeis_a076980_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a076980_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a076980

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → p.Prime → q.Prime → p < q → (∀ z, p < z → z < q → ¬ Nat.Prime z) →
    ∀ u v : ℕ, IsLeyland u → IsLeyland v → p ≤ u → u < v → v ≤ q → u = 54 ∧ v = 57

/- The corresponding shifted interval contains at most one Leyland value. -/

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → p.Prime → q.Prime → p < q → (∀ z, p < z → z < q → ¬ Nat.Prime z) →
    ∀ u v : ℕ, IsLeyland u → IsLeyland v → p ≤ u → u < v → v ≤ q → u = 54 ∧ v = 57

/- The corresponding shifted interval contains at most one Leyland value. -/

theorem main : H1 → H2 → OMA.R_oeis_a076980_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a076980_R1_H3_R1_H2_R1_H2_R1
