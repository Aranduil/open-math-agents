import OMAStatements.S_oeis_a073520

-- Reduction oeis-a073520.R1 of A073520: Smallest magic constant for any n X n magic square made from consecutive primes, or 0 if no such magic square exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a073520_R1
open OMA.S_oeis_a073520

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 5 ≤ n →
      ∃ c : ℕ,
        IsLeast { m : ℕ | HasConsecPrimeMagicConstant n m } c ∧
        IsLeast { m : ℕ | IsCandidateConstant n m } c

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 ≤ n →
      ∃ c : ℕ,
        IsLeast { m : ℕ | HasConsecPrimeMagicConstant n m } c ∧
        IsLeast { m : ℕ | IsCandidateConstant n m } c

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a073520.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a073520_R1
