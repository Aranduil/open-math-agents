import OMAStatements.S_oeis_a379757

-- Reduction oeis-a379757.R1 of A379757: a(n) = a(n-1) + 1 with two exceptions: if a(n-1) is prime, a(n) = a(n-2) + a(n-1), or if a(n-1) is a power, a(n) = a(n-1) / (root 
-- Credit: @adavidzh

namespace OMA.R_oeis_a379757_R1
open OMA.S_oeis_a379757

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℝ), k ≤ 1 ∧ Filter.Tendsto
      (fun n : ℕ ↦ Real.log (a n : ℝ) / (k * Real.sqrt (n : ℝ)))
      Filter.atTop (nhds 1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℝ), ¬ k ≤ 1 ∧ Filter.Tendsto
      (fun n : ℕ ↦ Real.log (a n : ℝ) / (k * Real.sqrt (n : ℝ)))
      Filter.atTop (nhds 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a379757.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_oeis_a379757_R1
