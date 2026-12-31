import OMAReductions.R_oeis_a247838_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a247838_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ p a r c q : ℕ, 300 < p → p ≤ 450 → p.Prime → r.Prime → p ≠ r → 0 < a → 0 < c → q.Prime →
    Odd q → (∑ i ∈ range (a + 1), p ^ i) = q → (∑ i ∈ range (c + 1), r ^ i) = q → q = 31 ∨ q = 8191

def H2 : Prop :=
  ∀ p a r c q : ℕ, 450 < p → p ≤ 600 → p.Prime → r.Prime → p ≠ r → 0 < a → 0 < c → q.Prime →
    Odd q → (∑ i ∈ range (a + 1), p ^ i) = q → (∑ i ∈ range (c + 1), r ^ i) = q → q = 31 ∨ q = 8191

theorem main : H1 → H2 → OMA.R_oeis_a247838_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p a r c q hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p a r c q hlo h
  · exact h2 p a r c q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a247838_R1_H2_R1_H2_R1_H2_R1_H1_R1
