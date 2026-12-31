import OMAReductions.R_Erdos383_erdos_383_R2_H2_R1_H2_R1

-- Reduction Erdos383.erdos_383.R2.H2.R1.H2.R1.H2.R1 of step Erdos383.erdos_383.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos383_erdos_383_R2_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 →
    {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 →
    {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

theorem main : H1 → H2 →
    OMA.R_Erdos383_erdos_383_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos383_erdos_383_R2_H2_R1_H2_R1_H2_R1
