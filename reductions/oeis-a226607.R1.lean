import OMAStatements.S_oeis_a226607

-- Reduction oeis-a226607.R1 of A226607: Irregular array read by rows in which row floor(k/3)+1, where gcd(k,6)=1, lists the smallest elements, in ascending order, of conj
-- Credit: @adavidzh

namespace OMA.R_oeis_a226607_R1
open OMA.S_oeis_a226607

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k → Nat.Coprime k 6 →
    {x : ℕ | PrimPeriodic k x}.Nonempty ∧ {x : ℕ | PrimPeriodic k x}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k → Nat.Coprime k 6 →
    {x : ℕ | PrimPeriodic k x}.Nonempty ∧ {x : ℕ | PrimPeriodic k x}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a226607.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a226607_R1
