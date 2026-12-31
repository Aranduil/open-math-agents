import OMAStatements.S_oeis_a399307

-- Reduction oeis-a399307.R1 of A399307: The periodic cycle of 23 in the "Lucas-Collatz" function: a(0)=23; for n>0, if a(n-1) is Lucas-odd (A399306), then a(n)=2*a(n-1); 
-- Credit: @adavidzh

namespace OMA.R_oeis_a399307_R1
open OMA.S_oeis_a399307

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ¬ 5 ∣ n →
    ∃ k : ℕ, (∃ j < 132, (step^[k]) n = a j) ∨ (step^[k]) n ∈ ({2, 4, 3, 1} : Finset ℕ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ¬ 5 ∣ n →
    ∃ k : ℕ, (∃ j < 132, (step^[k]) n = a j) ∨ (step^[k]) n ∈ ({2, 4, 3, 1} : Finset ℕ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a399307.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a399307_R1
