import OMAReductions.R_Erdos423_erdos_423_R1_H3_R2_H1_R1

-- Reduction Erdos423.erdos_423.R1.H3.R2.H1.R1.H1.R1 of step Erdos423.erdos_423.R1.H3.R2.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos423_erdos_423_R1_H3_R2_H1_R1_H1_R1

open Finset Filter Topology Erdos423
open Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (seq : ℕ → ℕ), Function.Injective seq → seq 0 ≤ 300 → IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 2 ∈ Set.range (fun idx : ℕ => seq (idx + 1)) then 0 else 1) ≤ 2 ^ level

/-- Second half. -/
def H2 : Prop :=
  ∀ (seq : ℕ → ℕ), ¬ Function.Injective seq → seq 0 ≤ 300 → IsHofstadterSeq seq → ∀ scale : ℕ, ∃ start : ℕ, ∀ level ≥ start,
    scale * (∑ pos ∈ range (2 ^ level),
      if 2 * pos + 2 ∈ Set.range (fun idx : ℕ => seq (idx + 1)) then 0 else 1) ≤ 2 ^ level

theorem main : H1 → H2 →
    OMA.R_Erdos423_erdos_423_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro seq
  by_cases hc : Function.Injective seq
  · exact @h1 seq hc
  · exact @h2 seq hc

end OMA.R_Erdos423_erdos_423_R1_H3_R2_H1_R1_H1_R1
