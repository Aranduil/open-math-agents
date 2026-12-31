import OMAReductions.R_oeis_a386424_R1_H1_R1_H2_R1

/-!
Bisect H1 at w = 150.
-/

namespace OMA.R_oeis_a386424_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a386424 (pp)
open scoped BigOperators
open Finset ArithmeticFunction
open ArithmeticFunction
open scoped BigOperators
open Finset
open Finset
open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)
open scoped BigOperators
open OMA.R_oeis_a386424_R1 (H1)
open OMA.S_oeis_a386424 (pp)
open Powerful26 (pp_eq_pp_sq_iff)
open OMA.S_oeis_a386424 (pp)
open Powerful26 (pp_eq_pp_sq_iff)
open ArithmeticFunction (sigma sigma_one_apply)
open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)
open OMA.R_oeis_a386424_R1 (sigma_odd pp_ne_of not_four_dvd)
open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)

def H1 : Prop :=
  ∀ w : ℕ, w ≤ 150 → Odd w → 1 < w → ¬ Squarefree w → (w^2).Coprime 5 →
    179 ≤ w.primeFactors.card →
    (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD 5]),
      (2*w.factorization q+1).factorization 5) = 1 →
    sigma 1 (w^2) ≠ w^2*5

def H2 : Prop :=
  ∀ w : ℕ, 150 < w → w ≤ 300 → Odd w → 1 < w → ¬ Squarefree w → (w^2).Coprime 5 →
    179 ≤ w.primeFactors.card →
    (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD 5]),
      (2*w.factorization q+1).factorization 5) = 1 →
    sigma 1 (w^2) ≠ w^2*5

theorem main : H1 → H2 → OMA.R_oeis_a386424_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 w hhi
  by_cases h : w ≤ 150
  · exact h1 w h
  · exact h2 w (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a386424_R1_H1_R1_H2_R1_H1_R1
