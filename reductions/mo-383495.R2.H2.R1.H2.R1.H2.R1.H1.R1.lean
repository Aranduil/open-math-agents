import OMAReductions.R_mo_383495_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (307, 614] at n = 460.
-/

namespace OMA.R_mo_383495_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 307 < n → n ≤ 460 → Odd n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

def H2 : Prop :=
  ∀ n : ℕ, 460 < n → n ≤ 614 → Odd n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_mo_383495_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 460
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_383495_R2_H2_R1_H2_R1_H2_R1_H1_R1
