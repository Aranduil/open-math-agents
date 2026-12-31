import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R2

open Finset
open scoped BigOperators
open scoped Classical

def H1 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H3 : Prop :=
  ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

def H4 : Prop :=
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1) →
  (∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H1 := by
  intro h1 h2 h3 h4 _ _
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R2
