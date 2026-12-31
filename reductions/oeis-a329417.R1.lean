import OMAStatements.S_oeis_a329417

-- Reduction oeis-a329417.R1 of A329417: Carmichael numbers m that have at least 3 prime factors p such that (p-1)*p^2 divides m-p.
-- Credit: @adavidzh

namespace OMA.R_oeis_a329417_R1
open OMA.S_oeis_a329417

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → ¬ n.Prime → (∑ i ∈ Finset.Ico 1 n, i ^ (n - 1)) % n ≠ n - 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → ¬ n.Prime → (∑ i ∈ Finset.Ico 1 n, i ^ (n - 1)) % n ≠ n - 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a329417.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a329417_R1
