import OMAReductions.R_Erdos423_erdos_423_R1_H3_R2_H2_R1

-- Reduction Erdos423.erdos_423.R1.H3.R2.H2.R1.H2.R1 of step Erdos423.erdos_423.R1.H3.R2.H2.R1.H2
-- Credit: @adavidzh

open Finset Filter Topology Erdos423

namespace OMA.R_Erdos423_erdos_423_R1_H3_R2_H2_R1_H2_R1

open Classical
open OMA.R_Erdos423_erdos_423_R1_H3_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (seq : ℕ → ℕ), Function.Injective seq → ¬ Function.Injective seq → IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    let attained := Set.range (fun idx : ℕ => seq (idx + 1))
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 1 ∉ attained ∧ 4 * pos + 1 ∉ attained ∧ 4 * pos + 3 ∉ attained
      then 1 else 0) ≤ 2 ^ level

/-- Second half. -/
def H2 : Prop :=
  ∀ (seq : ℕ → ℕ), ¬ Function.Injective seq → ¬ Function.Injective seq → IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    let attained := Set.range (fun idx : ℕ => seq (idx + 1))
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 1 ∉ attained ∧ 4 * pos + 1 ∉ attained ∧ 4 * pos + 3 ∉ attained
      then 1 else 0) ≤ 2 ^ level

theorem main : H1 → H2 →
    OMA.R_Erdos423_erdos_423_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro seq
  by_cases hc : Function.Injective seq
  · exact @h1 seq hc
  · exact @h2 seq hc

end OMA.R_Erdos423_erdos_423_R1_H3_R2_H2_R1_H2_R1
