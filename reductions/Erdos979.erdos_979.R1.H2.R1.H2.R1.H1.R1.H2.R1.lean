import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos979.erdos_979.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos979.erdos_979.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Erdos979

/-- First half. -/
def H1 : Prop :=
  ∀ (M N : ℕ), M % 2 = 0 → M % 2 ≠ 0 → M ≤ 300 → ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum

/-- Second half. -/
def H2 : Prop :=
  ∀ (M N : ℕ), M % 2 ≠ 0 → M % 2 ≠ 0 → M ≤ 300 → ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum

theorem main : H1 → H2 →
    OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M N
  by_cases hc : M % 2 = 0
  · exact @h1 M N hc
  · exact @h2 M N hc

end OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1_H2_R1
