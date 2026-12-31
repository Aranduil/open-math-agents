import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → 2 ≤ k % 5 → ∀ᶠ j : ℕ in atTop,
    ∀ c : ℕ → Fin (4 * j ^ 3), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → 2 ≤ k % 5 → ∀ᶠ j : ℕ in atTop,
    ∀ c : ℕ → Fin (4 * j ^ 3), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
