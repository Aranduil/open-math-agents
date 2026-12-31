import OMAReductions.R_oeis_a002893_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002893_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Polynomial
open Finset Polynomial
open OMA.S_oeis_a002893

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) → Irreducible (g n)

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) → Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002893_R1_H2_R2_H1_R1_H2_R1_H2_R1
