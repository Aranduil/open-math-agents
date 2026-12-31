import OMAReductions.R_mo_383495_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1228.
-/

namespace OMA.R_mo_383495_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 614 < n → n ≤ 1228 → Odd n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

def H2 : Prop :=
  ∀ n : ℕ, 1228 < n → Odd n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_mo_383495_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1228
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_383495_R2_H2_R1_H2_R1_H2_R1_H2_R1
