import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ K : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ ∃ C δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k →
      (S.card : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + 2 * δ)

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ ∃ C δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k →
      (S.card : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 300
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
