import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) ≤
          ({p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) ≤
          ({p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
