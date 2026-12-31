import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → ∃ D : ℕ, 1 ≤ D ∧
    ∀ i n p : ℕ, 1 ≤ i → 2 * k < n → p.Prime → k * n < p → p ≤ 2 * k * n →
      ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range n → n ≤ 2 ^ i * B.card →
        (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val * d ∈ B

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → ∃ D : ℕ, 1 ≤ D ∧
    ∀ i n p : ℕ, 1 ≤ i → 2 * k < n → p.Prime → k * n < p → p ≤ 2 * k * n →
      ((i : ℝ) + 2) ^ D ≤ Real.log (n : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range n → n ≤ 2 ^ i * B.card →
        (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
