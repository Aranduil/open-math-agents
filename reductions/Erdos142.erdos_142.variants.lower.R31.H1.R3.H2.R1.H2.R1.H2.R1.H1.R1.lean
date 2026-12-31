import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Filter Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → k % 2 = 0 → ∀ c : ℝ, 0 < c →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset (ZMod (2 ^ (j+1))),
      c / (j : ℝ) < (A.card : ℝ) / 2 ^ (j+1) →
      ∃ a d : ZMod (2 ^ (j+1)), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → k % 2 = 0 → ∀ c : ℝ, 0 < c →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset (ZMod (2 ^ (j+1))),
      c / (j : ℝ) < (A.card : ℝ) / 2 ^ (j+1) →
      ∃ a d : ZMod (2 ^ (j+1)), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1
