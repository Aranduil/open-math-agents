import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at c = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2 (factorization_prod_apply)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1 (u_eq_mul_of_single_pow)

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 75 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 1 + c) →
    ∀ g : {g // g ∈ c.properDivisors.filter (fun g => 1 < g ∧ g.primeFactors.card = 1 ∧
      ∀ p ∈ g.primeFactors, p * g ∣ c)}, ∃ M : ℕ,
    ∀ a : ℕ, 5 ≤ a → 3 * 2 ^ a.factorization 2 ≤ a →
      a.gcd (2 ^ a + 1) = g.val → (2 ^ a + 1).Coprime (1 + c) →
      (∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + c)) ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) ∧
        (1 + 2 ^ a) * (1 + c) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) ∧
        S.card + (1 + c).factorization 2 ≤ a + 1) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2:ZMod p) < 2 * a ∧
        ¬ p ∣ c ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)).card ≤ M

def H2 : Prop :=
  ∀ c : ℕ, 75 < c → c ≤ 150 → Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 1 + c) →
    ∀ g : {g // g ∈ c.properDivisors.filter (fun g => 1 < g ∧ g.primeFactors.card = 1 ∧
      ∀ p ∈ g.primeFactors, p * g ∣ c)}, ∃ M : ℕ,
    ∀ a : ℕ, 5 ≤ a → 3 * 2 ^ a.factorization 2 ≤ a →
      a.gcd (2 ^ a + 1) = g.val → (2 ^ a + 1).Coprime (1 + c) →
      (∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + c)) ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) ∧
        (1 + 2 ^ a) * (1 + c) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) ∧
        S.card + (1 + c).factorization 2 ≤ a + 1) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2:ZMod p) < 2 * a ∧
        ¬ p ∣ c ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hhi
  by_cases h : c ≤ 75
  · exact h1 c h
  · exact h2 c (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
