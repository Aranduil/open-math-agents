import OMAStatements.S_green_79_random_cayley_mixing

-- Reduction green-79-random-cayley-mixing.R1 of Mixing time with a fixed number of random generators of the alternating group
-- Credit: @adavidzh

namespace OMA.R_green_79_random_cayley_mixing_R1
open OMA.S_green_79_random_cayley_mixing

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ 2 ≤ k ∧ ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ =>
      ({g : Fin k → alternatingGroup (Fin n) |
          ∃ t : ℕ, (t : ℝ) ≤ C * n * Real.log n ∧ tv g t ≤ 1 / 4}.ncard : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k) Filter.atTop (nhds 1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ 2 ≤ k ∧ ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ =>
      ({g : Fin k → alternatingGroup (Fin n) |
          ∃ t : ℕ, (t : ℝ) ≤ C * n * Real.log n ∧ tv g t ≤ 1 / 4}.ncard : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k) Filter.atTop (nhds 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_green_79_random_cayley_mixing.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_green_79_random_cayley_mixing_R1
