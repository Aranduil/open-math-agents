import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Icc 1 N → S.Nonempty →
      ∃ P : Finset (ℕ × ℕ),
        (∀ p ∈ P, ∀ j < k, p.1 + j * p.2 ∈ S) ∧
        exp (-A * (log (2 * N / (S.card : ℝ))) ^ B) * (N : ℝ) ^ 2 ≤ P.card

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Icc 1 N → S.Nonempty →
      ∃ P : Finset (ℕ × ℕ),
        (∀ p ∈ P, ∀ j < k, p.1 + j * p.2 ∈ S) ∧
        exp (-A * (log (2 * N / (S.card : ℝ))) ^ B) * (N : ℝ) ^ 2 ≤ P.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
