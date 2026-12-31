import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ m : ℕ,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    (A.card : ℝ) ≤ K * (2 : ℝ) ^ m * exp (-((m : ℝ) ^ ε))

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ m : ℕ,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    (A.card : ℝ) ≤ K * (2 : ℝ) ^ m * exp (-((m : ℝ) ^ ε))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
