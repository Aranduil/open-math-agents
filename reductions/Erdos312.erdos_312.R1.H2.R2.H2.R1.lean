import OMAReductions.R_Erdos312_erdos_312_R1_H2_R2

-- Reduction Erdos312.erdos_312.R1.H2.R2.H2.R1 of step Erdos312.erdos_312.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos312_erdos_312_R1_H2_R2_H2_R1

open OMA.R_Erdos312_erdos_312_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ n ∈ A, 2 ≤ n ∧ ¬ Nat.Prime n ∧ ¬ IsPrimePow n ∧ ¬ Squarefree n ∧
      K ^ 2 < (n : ℝ) ∧ (n : ℝ) < Real.exp (c * K)) →
    (∀ n ∈ A, 2 ≤ A.count n) →
    (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ n ∈ A, 2 ≤ n ∧ ¬ Nat.Prime n ∧ ¬ IsPrimePow n ∧ ¬ Squarefree n ∧
      K ^ 2 < (n : ℝ) ∧ (n : ℝ) < Real.exp (c * K)) →
    (∀ n ∈ A, 2 ≤ A.count n) →
    (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

theorem main : H1 → H2 →
    OMA.R_Erdos312_erdos_312_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_Erdos312_erdos_312_R1_H2_R2_H2_R1
