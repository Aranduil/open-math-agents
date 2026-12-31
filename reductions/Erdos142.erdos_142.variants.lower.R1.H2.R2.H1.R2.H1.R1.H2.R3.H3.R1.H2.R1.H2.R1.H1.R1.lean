import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (307, 614] at k = 460.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 307 < k → k ≤ 460 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      Real.log (S.card : ℝ) ^ 2 *
        (((S.product S).filter
          (fun p => p.1 < p.2 ∧ p.2 + (p.2 - p.1) ∈ S)).card : ℝ) <
        (S.card : ℝ) ^ 2 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 460 < k → k ≤ 614 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      Real.log (S.card : ℝ) ^ 2 *
        (((S.product S).filter
          (fun p => p.1 < p.2 ∧ p.2 + (p.2 - p.1) ∈ S)).card : ℝ) <
        (S.card : ℝ) ^ 2 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 460
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1
