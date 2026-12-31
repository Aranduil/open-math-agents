import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2_H2_R1

/-!
Bisect H1 band [4, 304] at k = 154.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2_H2_R1_H1_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 154 → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N' r : ℕ, 2 ≤ r → 3 ≤ N' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N' : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range N' → 3 * N' < 2 * r * B.card →
        (∀ t' M' : ℕ, N' ≤ 2 * r * M' → r * (B ∩ Finset.Icc t' (t' + M')).card ≤ 3 * M') →
        ((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * B.card ^ 2 →
        B.card ^ 6 ≤ r *
          (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N' ∧ ∀ i : Fin k, a + i.val * d ∈ B

def H2 : Prop :=
  ∀ k : ℕ, 154 < k → k ≤ 304 → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N' r : ℕ, 2 ≤ r → 3 ≤ N' → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N' : ℝ) →
      ∀ B : Finset ℕ, B ⊆ Finset.range N' → 3 * N' < 2 * r * B.card →
        (∀ t' M' : ℕ, N' ≤ 2 * r * M' → r * (B ∩ Finset.Icc t' (t' + M')).card ≤ 3 * M') →
        ((B ×ˢ B).image (fun p => p.1 + p.2)).card ^ 2 ≤ r * B.card ^ 2 →
        B.card ^ 6 ≤ r *
          (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N' ∧ ∀ i : Fin k, a + i.val * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 154
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H1_R2_H2_R1_H1_R1
