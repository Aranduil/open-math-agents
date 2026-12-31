import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1220.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 610 < k → k ≤ 1220 → ∀ᶠ N : ℕ in atTop,
    ∀ color : ℕ → Fin (⌈Real.log (N : ℝ)⌉₊ ^ 4),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d < N ∧ color (a + i * d) = color a

def H2 : Prop :=
  ∀ k : ℕ, 1220 < k → ∀ᶠ N : ℕ in atTop,
    ∀ color : ℕ → Fin (⌈Real.log (N : ℝ)⌉₊ ^ 4),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d < N ∧ color (a + i * d) = color a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1220
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
