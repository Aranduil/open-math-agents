import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2_H3_R1_H1_R1

/-!
Bisect H1 at E = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2_H3_R1_H1_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∀ E R : ℕ, E ≤ 75 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
      ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ C

def H2 : Prop :=
  ∀ E R : ℕ, 75 < E → E ≤ 150 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
      ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 E R hhi
  by_cases h : E ≤ 75
  · exact h1 E R h
  · exact h2 E R (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2_H3_R1_H1_R1_H1_R1
