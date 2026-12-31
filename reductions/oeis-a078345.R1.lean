import OMAStatements.S_oeis_a078345

-- Reduction oeis-a078345.R1 of A078345: Numbers k such that F(k) mod k divides F(F(k) mod k) where F(k) denotes the k-th Fibonacci number.
-- Credit: @adavidzh

namespace OMA.R_oeis_a078345_R1
open OMA.S_oeis_a078345

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ (7 : ℝ) / 10 < c ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / ((n + 1 : ℝ) * Real.log (n + 1 : ℝ)))
        Filter.atTop (nhds c)

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ (7 : ℝ) / 10 < c ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / ((n + 1 : ℝ) * Real.log (n + 1 : ℝ)))
        Filter.atTop (nhds c)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a078345.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a078345_R1
