import OMAReductions.R_oeis_a053001_R2_H4_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_oeis_a053001_R2_H4_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction ArithmeticFunction.zeta
open ZMod Complex
open scoped ComplexConjugate
open ZMod in
open ZMod in

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → 2^22400 ≤ N+1 →
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
        (liouville a.1:ℝ)*((Real.log a.2-Real.log a.1)/2)) ≤ 21*(N:ℝ)/8

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → 2^22400 ≤ N+1 →
    (∑ k ∈ (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30),
      ∑ a ∈ k.divisorsAntidiagonal.filter (fun a => a.1<a.2),
        (liouville a.1:ℝ)*((Real.log a.2-Real.log a.1)/2)) ≤ 21*(N:ℝ)/8

theorem main : H1 → H2 → OMA.R_oeis_a053001_R2_H4_R1.H2 := by
  intro h1 h2 N
  by_cases h : N ≤ 300
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053001_R2_H4_R1_H2_R1
