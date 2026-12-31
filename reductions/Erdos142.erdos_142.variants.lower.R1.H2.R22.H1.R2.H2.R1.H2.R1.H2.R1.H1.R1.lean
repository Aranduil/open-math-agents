import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∀ᶠ L : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 L →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    Real.log (L : ℝ) ^ (4 : ℕ) * A.card < L

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∀ᶠ L : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 L →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    Real.log (L : ℝ) ^ (4 : ℕ) * A.card < L

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1
