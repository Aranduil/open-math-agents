import OMAReductions.R_mo_306760_R1_H1_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of mo-306760.R1.H1.R1.H1.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_mo_306760_R1_H1_R1_H1_R1_H2_R1

open OMA.R_mo_306760_R1_H1_R1_H1_R1
open Finset Nat
open scoped ArithmeticFunction.sigma
open Finset
open NonunitaryFormula
open scoped ArithmeticFunction.sigma
open scoped BigOperators ArithmeticFunction.sigma
open Finset
open scoped ArithmeticFunction.sigma
open Finset OMA.S_mo_306760
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → Odd n → IsSquare n → 3 ∈ n.primeFactors → 5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

def H2 : Prop := ∀ n : ℕ, 325 < n → Odd n → IsSquare n → 3 ∈ n.primeFactors → 5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_mo_306760_R1_H1_R1_H1_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_mo_306760_R1_H1_R1_H1_R1_H2_R1
