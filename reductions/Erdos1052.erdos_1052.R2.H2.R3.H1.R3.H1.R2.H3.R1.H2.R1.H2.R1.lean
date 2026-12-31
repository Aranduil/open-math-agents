import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R1

/-!
Split H2 at c = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R1_H2_R1

open Finset
open Finset
open scoped BigOperators
open scoped BigOperators
open scoped Classical BigOperators
open OMA.UniformLayers (omega_bound divisor_count)
open OMA.OrderFibers (bounded_index_count large_block_factors_count order_four_times_divisor)

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      (5 ≤ a ∧ 4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) ∧
  (∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) ∧ ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)) ∧ a%4=2 ∧
  a.factorization 3 ≤ c.primeFactorsList.length+4 ∧
  (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
    (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2))) →
      ∀ d ∈ (a/2).divisors,
        (S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ¬((p+1)/2).Prime)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      (5 ≤ a ∧ 4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) ∧
  (∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) ∧ ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)) ∧ a%4=2 ∧
  a.factorization 3 ≤ c.primeFactorsList.length+4 ∧
  (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
    (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2))) →
      ∀ d ∈ (a/2).divisors,
        (S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ¬((p+1)/2).Prime)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 c
  by_cases h : c ≤ 300
  · exact h1 c h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R1_H2_R1
