import OMAReductions.R_Erdos423_erdos_423_R3_H2_R1

-- Reduction Erdos423.erdos_423.R3.H2.R1.H2.R1 of step Erdos423.erdos_423.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos423_erdos_423_R3_H2_R1_H2_R1

open Erdos423 Finset Filter
open scoped Classical
open OMA.R_Erdos423_erdos_423_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → ¬ Function.Injective a → IsHofstadterSeq a → ∀ p q : ℕ,
  p.Prime → q.Prime → 2 < p → 2 < q → p ≠ q →
  ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (((Icc 1 N).filter (fun t => (∃ u ∈ Icc (q * t - p / 2) (q * t + p / 2), u ∉ Set.range (fun i : ℕ => a (i + 1))) ∧
      (∃ v ∈ Icc (p * t - q / 2) (p * t + q / 2), v ∉ Set.range (fun i : ℕ => a (i + 1))))).card : ℝ)
      ≤ ε * N

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → ¬ Function.Injective a → IsHofstadterSeq a → ∀ p q : ℕ,
  p.Prime → q.Prime → 2 < p → 2 < q → p ≠ q →
  ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (((Icc 1 N).filter (fun t => (∃ u ∈ Icc (q * t - p / 2) (q * t + p / 2), u ∉ Set.range (fun i : ℕ => a (i + 1))) ∧
      (∃ v ∈ Icc (p * t - q / 2) (p * t + q / 2), v ∉ Set.range (fun i : ℕ => a (i + 1))))).card : ℝ)
      ≤ ε * N

theorem main : H1 → H2 →
    OMA.R_Erdos423_erdos_423_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos423_erdos_423_R3_H2_R1_H2_R1
