import OMAStatements.S_oeis_a005282

-- Reduction oeis-a005282.R1 of A005282: Mian-Chowla sequence (a B_2 sequence): a(1) = 1; for n>1, a(n) = smallest number > a(n-1) such that the pairwise sums of elements 
-- Credit: @adavidzh

namespace OMA.R_oeis_a005282_R1
open OMA.S_oeis_a005282
open Asymptotics Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → IsMianChowla a →
    (fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) ^ 3 / Real.log (n : ℝ) ^ 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → IsMianChowla a →
    (fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) ^ 3 / Real.log (n : ℝ) ^ 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a005282.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_oeis_a005282_R1
