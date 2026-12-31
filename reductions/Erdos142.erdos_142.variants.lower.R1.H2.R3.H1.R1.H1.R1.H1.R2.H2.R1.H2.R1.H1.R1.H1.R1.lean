import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at K₁ = 75.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ K₁ : ℕ, K₁ ≤ 75 → ∃ C c ε : ℝ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ K₁ : ℕ, 75 < K₁ → K₁ ≤ 150 → ∃ C c ε : ℝ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
      C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K₁ hhi
  by_cases h : K₁ ≤ 75
  · exact h1 K₁ h
  · exact h2 K₁ (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
