import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Bisect H1 band (307, 614] at k = 460.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 307 < k → k ≤ 460 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
    ∃ B : ℕ, ∀ N ≥ B, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      (S.card : ℝ) ≤ (N : ℝ) * Real.exp (-Real.log (Real.log (N : ℝ))) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      ∃ b s M : ℕ, 0 < s ∧ N < M * M ∧
        (M : ℝ) * Real.exp (-Real.log (Real.log (M : ℝ))) <
          (((Finset.Icc 1 M).filter (fun j => b + j * s ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 460 < k → k ≤ 614 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
    ∃ B : ℕ, ∀ N ≥ B, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      (S.card : ℝ) ≤ (N : ℝ) * Real.exp (-Real.log (Real.log (N : ℝ))) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      ∃ b s M : ℕ, 0 < s ∧ N < M * M ∧
        (M : ℝ) * Real.exp (-Real.log (Real.log (M : ℝ))) <
          (((Finset.Icc 1 M).filter (fun j => b + j * s ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 460
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
