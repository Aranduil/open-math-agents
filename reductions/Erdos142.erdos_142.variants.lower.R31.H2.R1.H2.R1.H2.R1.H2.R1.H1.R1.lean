import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Erdos142 Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → k % 2 = 1 →
    Tendsto (fun j : ℕ => ∑ i ∈ Icc (j / 2) j,
      (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i) atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → k % 2 = 1 →
    Tendsto (fun j : ℕ => ∑ i ∈ Icc (j / 2) j,
      (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
