import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → 60 < N → ∃ p : ℕ, N < p ∧ p.Prime ∧ Odd p ∧ (2 ^ p - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → 60 < N → ∃ p : ℕ, N < p ∧ p.Prime ∧ Odd p ∧ (2 ^ p - 1).Prime

theorem main : H1 → H2 →
    OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
