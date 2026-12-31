import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Real Filter

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ t * A.card →
      (N : ℝ) ^ 2 ≤ exp (t ^ b) *
        (((A ×ˢ Finset.range (N+1)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ t * A.card →
      (N : ℝ) ^ 2 ≤ exp (t ^ b) *
        (((A ×ˢ Finset.range (N+1)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
