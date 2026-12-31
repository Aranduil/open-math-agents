import OMAStatements.S_oeis_a366377

-- Reduction oeis-a366377.R1 of A366377: Number of branching factorizations of the primorial inflation of n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a366377_R1
open OMA.S_oeis_a366377

/-- First half. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ), Function.Injective f → IsBF f →
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (infl m) = f (infl n) → m = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℕ), ¬ Function.Injective f → IsBF f →
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (infl m) = f (infl n) → m = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a366377.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro f
  by_cases hc : Function.Injective f
  · exact @h1 f hc
  · exact @h2 f hc

end OMA.R_oeis_a366377_R1
