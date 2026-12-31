import OMAStatements.S_oeis_a002858

-- Reduction oeis-a002858.R1 of A002858: Ulam numbers: a(1) = 1; a(2) = 2; for n>2, a(n) = least number > a(n-1) which is a unique sum of two distinct earlier terms.
-- Credit: @adavidzh

namespace OMA.R_oeis_a002858_R1
open OMA.S_oeis_a002858
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → IsUlamSeq a →
      Tendsto (fun N : ℕ => ((Set.ncard (Set.range a ∩ Set.Iio N) : ℕ) : ℝ) / N)
        atTop (𝓝 0)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → IsUlamSeq a →
      Tendsto (fun N : ℕ => ((Set.ncard (Set.range a ∩ Set.Iio N) : ℕ) : ℝ) / N)
        atTop (𝓝 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a002858.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_oeis_a002858_R1
