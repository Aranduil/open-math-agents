import OMAReductions.R_Erdos11_erdos_11_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos11.erdos_11.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos11.erdos_11.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open Finset

namespace OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (i : ℕ) (S : Finset ℕ), i % 2 = 0 → i % 2 ≠ 0 → (∀ p ∈ S, p.Prime ∧ 2^(12*8^i) ≤ p ∧ p < 2^(12*8^(i+1)) ∧
    ∃ d : ℕ, 0 < d ∧ d < 240*32^i ∧ p^2 ∣ 2^d-1) → S.card ≤ 2^i

/-- Second half. -/
def H2 : Prop :=
  ∀ (i : ℕ) (S : Finset ℕ), i % 2 ≠ 0 → i % 2 ≠ 0 → (∀ p ∈ S, p.Prime ∧ 2^(12*8^i) ≤ p ∧ p < 2^(12*8^(i+1)) ∧
    ∃ d : ℕ, 0 < d ∧ d < 240*32^i ∧ p^2 ∣ 2^d-1) → S.card ≤ 2^i

theorem main : H1 → H2 →
    OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro i S
  by_cases hc : i % 2 = 0
  · exact @h1 i S hc
  · exact @h2 i S hc

end OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R1_H2_R1_H2_R1
