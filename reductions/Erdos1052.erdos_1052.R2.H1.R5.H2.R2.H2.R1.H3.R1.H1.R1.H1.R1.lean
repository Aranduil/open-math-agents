import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 75 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    (n.primeFactors.filter (fun q => n.factorization q ≠ 1 ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

def H2 : Prop :=
  ∀ p : ℕ, 75 < p → p ≤ 150 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    (n.primeFactors.filter (fun q => n.factorization q ≠ 1 ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 75
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1_H3_R1_H1_R1_H1_R1
