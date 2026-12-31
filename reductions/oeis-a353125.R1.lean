import OMAStatements.S_oeis_a353125

-- Reduction oeis-a353125.R1 of A353125: a(1)=2. If a(n) is a novel term, a(n+1) = sopfr(a(n)), else if there are k occurrences of a(j)=a(n), (1<=j<=n), a(n+1)=k*a(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a353125_R1
open OMA.S_oeis_a353125

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 < m → ¬ m.Prime →
    (m ∈ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m = (A000607 m : ℕ∞)) ∧
    (m ∉ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m > (A000607 m : ℕ∞))

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 < m → ¬ m.Prime →
    (m ∈ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m = (A000607 m : ℕ∞)) ∧
    (m ∉ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m > (A000607 m : ℕ∞))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a353125.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a353125_R1
