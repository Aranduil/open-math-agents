import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1220.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 610 < k → k ≤ 1220 → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      C * (N : ℝ) * exp (-c * log (log (N : ℝ)) ^ A) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 1220 < k → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      C * (N : ℝ) * exp (-c * log (log (N : ℝ)) ^ A) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1220
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1
