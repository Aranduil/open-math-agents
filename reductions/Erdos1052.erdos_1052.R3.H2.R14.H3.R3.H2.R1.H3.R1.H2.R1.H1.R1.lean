import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (302, 604] at d = 453.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 453 → ∃ R : ℕ, ∀ n P r k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → orderOf (r : ZMod P) = 2 * d →
    n.factorization r = d * (2 * k + 1) → r ≤ R

def H2 : Prop :=
  ∀ d : ℕ, 453 < d → d ≤ 604 → ∃ R : ℕ, ∀ n P r k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → orderOf (r : ZMod P) = 2 * d →
    n.factorization r = d * (2 * k + 1) → r ≤ R

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 453
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1_H3_R1_H2_R1_H1_R1
