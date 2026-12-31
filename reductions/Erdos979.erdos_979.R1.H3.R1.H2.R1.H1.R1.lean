import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1_H2_R1

-- Reduction Erdos979.erdos_979.R1.H3.R1.H2.R1.H1.R1 of step Erdos979.erdos_979.R1.H3.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos979_erdos_979_R1_H3_R1_H2_R1_H1_R1

open Erdos979

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 4 ≤ k → k ≤ 10 → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧ ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 4 ≤ k → k ≤ 10 → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧ ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum

theorem main : H1 → H2 →
    OMA.R_Erdos979_erdos_979_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos979_erdos_979_R1_H3_R1_H2_R1_H1_R1
