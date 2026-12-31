import OMAStatements.S_oeis_a361627

-- Reduction oeis-a361627.R1 of A361627: Positive integers such that GCD(A007504(n),n) != 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a361627_R1
open OMA.S_oeis_a361627

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 5.25 < C ∧ C < 5.35 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * (n : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 5.25 < C ∧ C < 5.35 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * (n : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a361627.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_oeis_a361627_R1
