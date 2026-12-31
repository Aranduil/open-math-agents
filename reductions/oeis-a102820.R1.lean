import OMAStatements.S_oeis_a102820

-- Reduction oeis-a102820.R1 of A102820: Number of primes between 2*prime(n) and 2*prime(n+1), where prime(n) is the n-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a102820_R1
open OMA.S_oeis_a102820
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → Tendsto
        (fun N : ℕ => (((Finset.range N).filter (fun n => a n = k)).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → Tendsto
        (fun N : ℕ => (((Finset.range N).filter (fun n => a n = k)).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1)))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a102820.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a102820_R1
