import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∀ᶠ M : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M →
      (B : Set ℕ).IsAPOfLengthFree k →
      (B.card : ℝ) ≤ (M : ℝ) / exp ((log (log M)) ^ 17)

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → (k % 3 = 1 ∨ k % 3 = 2) →
    ∀ᶠ M : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 M →
      (B : Set ℕ).IsAPOfLengthFree k →
      (B.card : ℝ) ≤ (M : ℝ) / exp ((log (log M)) ^ 17)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
