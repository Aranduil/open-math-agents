import OMAReductions.R_Erdos120_erdos_120_R1_H2_R2_H1_R1

-- Reduction Erdos120.erdos_120.R1.H2.R2.H1.R1.H2.R1 of step Erdos120.erdos_120.R1.H2.R2.H1.R1.H2
-- Credit: @adavidzh

open Filter Topology MeasureTheory
open scoped ENNReal

namespace OMA.R_Erdos120_erdos_120_R1_H2_R2_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℝ), Function.Injective a → StrictAnti a → (∀ n : ℕ, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) →
    ∀ k : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ),
      (↑P : Set (ℝ × ℝ)) ⊆ ({p : ℝ × ℝ | |p.1| ≤ k ∧ 1 ≤ (k : ℝ) * |p.1| ∧ |p.2| ≤ k} : Set (ℝ × ℝ)) →
      ∃ S : Finset ℝ, (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r) ≤ ε ∧
        ∀ q ∈ P, ∃ n < N, ∃ x ∈ S, |q.1 * a n + q.2 - x| ≤ r

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℝ), ¬ Function.Injective a → StrictAnti a → (∀ n : ℕ, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) →
    ∀ k : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ),
      (↑P : Set (ℝ × ℝ)) ⊆ ({p : ℝ × ℝ | |p.1| ≤ k ∧ 1 ≤ (k : ℝ) * |p.1| ∧ |p.2| ≤ k} : Set (ℝ × ℝ)) →
      ∃ S : Finset ℝ, (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r) ≤ ε ∧
        ∀ q ∈ P, ∃ n < N, ∃ x ∈ S, |q.1 * a n + q.2 - x| ≤ r

theorem main : H1 → H2 →
    OMA.R_Erdos120_erdos_120_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos120_erdos_120_R1_H2_R2_H1_R1_H2_R1
