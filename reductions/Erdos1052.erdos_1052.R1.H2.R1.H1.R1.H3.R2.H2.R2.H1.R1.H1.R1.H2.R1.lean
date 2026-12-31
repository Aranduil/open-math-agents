import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ K p : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) →
    (1 + 2 ^ n.factorization 2).factorization p +
      ∑ q ∈ S.erase p, (1 + q ^ n.factorization q).factorization p ≤ A

def H2 : Prop :=
  ∀ K p : ℕ, 300 < K → K ≤ 300 → p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) →
    (1 + 2 ^ n.factorization 2).factorization p +
      ∑ q ∈ S.erase p, (1 + q ^ n.factorization q).factorization p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 K p hlo
  by_cases h : K ≤ 300
  · exact h1 K p hlo h
  · exact h2 K p (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R2_H1_R1_H1_R1_H2_R1
