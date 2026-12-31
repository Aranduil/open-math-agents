import OMAStatements.S_oeis_a283152_c2

-- Reduction oeis-a283152-c2.R1 of A283152: 2-untouchable numbers.
-- Credit: @adavidzh

namespace OMA.R_oeis_a283152_c2_R1
open OMA.S_oeis_a283152_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (d : ℝ), d ≤ 1 ∧ Filter.Tendsto
      (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ IsUntouchable m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds d)

/-- Second half. -/
def H2 : Prop :=
  ∃ (d : ℝ), ¬ d ≤ 1 ∧ Filter.Tendsto
      (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ IsUntouchable m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds d)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a283152_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨d, _hc, hrest⟩
  exact ⟨d, hrest⟩

end OMA.R_oeis_a283152_c2_R1
