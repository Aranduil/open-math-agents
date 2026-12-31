import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at k = 454.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 454 → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) ≤
          ({p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) ≤
          ({p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 454
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
