import OMAReductions.R_oeis_a005259_R3_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a005259_R3_H2_R1_H2_R1_H2_R1

open Polynomial Finset OMA.S_oeis_a005259

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 3 ≤ p → 2^(p-1) ≡ 1 [MOD p^2] → p ≠ 1093 → p ≠ 3511 → ∀ x : ℚ, ¬ (aperyPoly p).IsRoot x

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 3 ≤ p → 2^(p-1) ≡ 1 [MOD p^2] → p ≠ 1093 → p ≠ 3511 → ∀ x : ℚ, ¬ (aperyPoly p).IsRoot x

theorem main : H1 → H2 → OMA.R_oeis_a005259_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005259_R3_H2_R1_H2_R1_H2_R1
