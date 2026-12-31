import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1

open Filter Real
open scoped Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → 5 ∣ k → ∀ C : ℕ, 1 ≤ C →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      let t := exp (log (N : ℝ) ^ γ)
      ∀ B : Finset ℕ, (N : ℝ) / t^C ≤ (B.card : ℝ) →
        ((B + B).card : ℝ) ≤ t^C * B.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → 5 ∣ k → ∀ C : ℕ, 1 ≤ C →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      let t := exp (log (N : ℝ) ^ γ)
      ∀ B : Finset ℕ, (N : ℝ) / t^C ≤ (B.card : ℝ) →
        ((B + B).card : ℝ) ≤ t^C * B.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1
