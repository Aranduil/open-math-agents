import OMAStatements.S_sharp_counting_progression_free_subsets

-- Reduction sharp-counting-progression-free-subsets.R1 of Sharp counting of progression-free subsets at every interval length
-- Credit: @adavidzh

namespace OMA.R_sharp_counting_progression_free_subsets_R1
open OMA.S_sharp_counting_progression_free_subsets

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 3 ≤ k →
    Filter.Tendsto
      (fun n : ℕ => (Real.log (count k n : ℝ) / Real.log 2) / (maxSize k n : ℝ))
      Filter.atTop (nhds (1 : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 3 ≤ k →
    Filter.Tendsto
      (fun n : ℕ => (Real.log (count k n : ℝ) / Real.log 2) / (maxSize k n : ℝ))
      Filter.atTop (nhds (1 : ℝ))

theorem main : H1 → H2 →
    type_of% @OMA.S_sharp_counting_progression_free_subsets.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_sharp_counting_progression_free_subsets_R1
