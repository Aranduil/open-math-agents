import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1224.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 612 < k → k ≤ 1224 → ∃ (γ L K₀ B₀ : ℝ) (J₀ : ℕ), 0 < γ ∧ γ < 1 ∧ 0 < L ∧ 0 < K₀ ∧
      ∀ j : ℕ, J₀ ≤ j → ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        (N : ℝ) * exp (-((j + 1 : ℕ) : ℝ)) ≤ S.card →
        K₀ * ((j + 1 : ℕ) : ℝ) ^ (1 - γ) + B₀ ≤ log (log N) →
        ∃ a q M : ℕ, 0 < q ∧ 0 < M ∧
          (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
          (M : ℝ) * exp (-(j : ℝ)) ≤
            (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card ∧
          log (log (N : ℝ)) - log (log (M : ℝ)) ≤ L / ((j + 1 : ℕ) : ℝ) ^ γ

def H2 : Prop :=
  ∀ k : ℕ, 1224 < k → ∃ (γ L K₀ B₀ : ℝ) (J₀ : ℕ), 0 < γ ∧ γ < 1 ∧ 0 < L ∧ 0 < K₀ ∧
      ∀ j : ℕ, J₀ ≤ j → ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        (N : ℝ) * exp (-((j + 1 : ℕ) : ℝ)) ≤ S.card →
        K₀ * ((j + 1 : ℕ) : ℝ) ^ (1 - γ) + B₀ ≤ log (log N) →
        ∃ a q M : ℕ, 0 < q ∧ 0 < M ∧
          (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
          (M : ℝ) * exp (-(j : ℝ)) ≤
            (((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S).card ∧
          log (log (N : ℝ)) - log (log (M : ℝ)) ≤ L / ((j + 1 : ℕ) : ℝ) ^ γ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1224
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
