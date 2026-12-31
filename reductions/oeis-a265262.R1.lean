import OMAStatements.S_oeis_a265262

-- Reduction oeis-a265262.R1 of A265262: The tree of hemitropic sequences read by rows, arising from an Erdős-Turán conjecture.
-- Credit: @adavidzh

namespace OMA.R_oeis_a265262_R1
open OMA.S_oeis_a265262

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℕ), A.Nonempty → (∀ n : ℕ, 0 < profile A n) → ∀ N : ℕ, ∃ n : ℕ, N < profile A n

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℕ), ¬ A.Nonempty → (∀ n : ℕ, 0 < profile A n) → ∀ N : ℕ, ∃ n : ℕ, N < profile A n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a265262.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_oeis_a265262_R1
