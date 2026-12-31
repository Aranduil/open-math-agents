import OMAReductions.R_oeis_a067874_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_oeis_a067874_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → 101 < p → q.Prime → p < q → ¬ q * q ∣ primorial p - 1

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p ≤ 300 → p.Prime → 101 < p → q.Prime → p < q → ¬ q * q ∣ primorial p - 1

theorem main : H1 → H2 → OMA.R_oeis_a067874_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 300
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067874_R1_H1_R1_H1_R1_H2_R1
