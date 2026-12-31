import OMAReductions.R_oeis_a005259_R3_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at n = 454.
-/

namespace OMA.R_oeis_a005259_R3_H1_R1_H2_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a005259

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 454 → Odd n → ¬ n.Prime → Irreducible (aperyPoly n)

def H2 : Prop :=
  ∀ n : ℕ, 454 < n → n ≤ 606 → Odd n → ¬ n.Prime → Irreducible (aperyPoly n)

theorem main : H1 → H2 → OMA.R_oeis_a005259_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 454
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a005259_R3_H1_R1_H2_R1_H1_R1
