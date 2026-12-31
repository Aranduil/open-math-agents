import OMAStatements.S_oeis_a087379

-- Reduction oeis-a087379.R1 of A087379: Beginning with 2, primes such that the difference between two successive terms is a distinct composite number.
-- Credit: @adavidzh

namespace OMA.R_oeis_a087379_R1
open OMA.S_oeis_a087379

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 0 < C ∧ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      a (m + 1) - a m = composite k → (m : ℝ) < C * (k : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 0 < C ∧ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
      a (m + 1) - a m = composite k → (m : ℝ) < C * (k : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a087379.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_oeis_a087379_R1
