import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → (k % 3 = 1 ∨ k % 3 = 2) → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4*N+1) →
      (N : ℝ) ≤ (log N)^4 * A.card →
      ∃ b s : ℕ, 0 < s ∧ s < 4*N+1 ∧
        ∀ j < k, (b+j*s) % (4*N+1) ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → (k % 3 = 1 ∨ k % 3 = 2) → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4*N+1) →
      (N : ℝ) ≤ (log N)^4 * A.card →
      ∃ b s : ℕ, 0 < s ∧ s < 4*N+1 ∧
        ∀ j < k, (b+j*s) % (4*N+1) ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
