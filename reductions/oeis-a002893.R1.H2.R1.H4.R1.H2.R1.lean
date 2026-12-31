import OMAReductions.R_oeis_a002893_R1_H2_R1_H4_R1

/-!
Split tail 10000 < n at n = 11000.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H2_R1

open Polynomial Finset
open Polynomial Finset
open QuadraticAlgebra
open Polynomial
open OMA.S_oeis_a002893 OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift
open OMA.S_oeis_a002893
open Polynomial
open Finset Polynomial
open OMA.S_oeis_a002893

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 11000 → Even n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    Irreducible (g n)

def H2 : Prop :=
  ∀ n : ℕ, 11000 < n → Even n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H2_R1
