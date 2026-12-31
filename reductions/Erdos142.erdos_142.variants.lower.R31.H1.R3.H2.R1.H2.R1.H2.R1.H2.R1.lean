import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → k % 2 = 0 → ∀ c : ℝ, 0 < c →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset (ZMod (2 ^ (j+1))),
      c / (j : ℝ) < (A.card : ℝ) / 2 ^ (j+1) →
      ∃ a d : ZMod (2 ^ (j+1)), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → k % 2 = 0 → ∀ c : ℝ, 0 < c →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset (ZMod (2 ^ (j+1))),
      c / (j : ℝ) < (A.card : ℝ) / 2 ^ (j+1) →
      ∃ a d : ZMod (2 ^ (j+1)), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1
