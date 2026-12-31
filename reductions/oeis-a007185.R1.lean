import OMAStatements.S_oeis_a007185

-- Reduction oeis-a007185.R1 of A007185: Automorphic numbers ending in digit 5: a(n) = 5^(2^n) mod 10^n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a007185_R1
open OMA.S_oeis_a007185
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m → Nat.Coprime m 10 → ∀ k : ℕ, k < m →
      Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun n => a n % m = k).card : ℝ) / N)
        atTop (𝓝 (1 / (m : ℝ)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m → Nat.Coprime m 10 → ∀ k : ℕ, k < m →
      Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun n => a n % m = k).card : ℝ) / N)
        atTop (𝓝 (1 / (m : ℝ)))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a007185.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a007185_R1
