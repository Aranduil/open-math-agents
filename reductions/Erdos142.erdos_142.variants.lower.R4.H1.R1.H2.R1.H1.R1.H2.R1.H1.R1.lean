import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Real Filter

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ t * A.card →
      (N : ℝ) ^ 2 ≤ exp (t ^ b) *
        (((A ×ˢ Finset.range (N+1)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ t * A.card →
      (N : ℝ) ^ 2 ≤ exp (t ^ b) *
        (((A ×ˢ Finset.range (N+1)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
