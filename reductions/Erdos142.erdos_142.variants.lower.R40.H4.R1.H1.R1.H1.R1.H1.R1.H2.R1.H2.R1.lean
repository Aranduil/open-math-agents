import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1224.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R40

def H1 : Prop :=
  ∀ k : ℕ, 612 < k → k ≤ 1224 → ∀ᶠ t : ℕ in atTop,
    ∀ c : ℕ → Fin (16 ^ t), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ (2 ^ t)) ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 1224 < k → ∀ᶠ t : ℕ in atTop,
    ∀ c : ℕ → Fin (16 ^ t), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ (2 ^ t)) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1224
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
