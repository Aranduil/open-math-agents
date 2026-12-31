import OMAStatements.S_oeis_a195352

-- Reduction oeis-a195352.R1: finite range up to 400 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a195352_R1

/-- Finite range (5 < m <= 400). -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 5 < m → m ≤ 400 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q

/-- Open tail (beyond 400). -/
def H2 : Prop :=
  ∀ m : ℕ, 400 < m → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195352.main := by
  intro h1 h2 m hodd h5
  rcases Nat.lt_or_ge 400 m with h | h
  · exact h2 m h hodd
  · exact h1 m hodd h5 h

end OMA.R_oeis_a195352_R1
