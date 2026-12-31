import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → ∀ᶠ N : ℕ in atTop,
    ∀ c : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1
