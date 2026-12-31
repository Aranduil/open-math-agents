import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R3_H2_R1

/-!
Bisect H1 band [5, 305] at k = 155.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R3_H2_R1_H1_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 155 → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 155 < k → k ≤ 305 → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R3_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 155
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R3_H2_R1_H1_R1
