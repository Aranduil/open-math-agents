import OMAStatements.S_oeis_a279616

-- Reduction oeis-a279616.R1 of A279616: Numbers of the form x^2 + y^2 + z^2 with x + 2*y - 2*z a power of four (including 4^0 = 1), where x,y,z are nonnegative integers.
-- Split of the conjectured consequence (every n ≥ 1 is w^2 plus a term) into the finite range n ≤ 500 and the open tail n > 500.
-- Credit: @gblacher2

namespace OMA.R_oeis_a279616_R1

open OMA.S_oeis_a279616

/-- Finite range: 1 ≤ n ≤ 500. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 500 → 1 ≤ n → ∃ w t : ℕ, IsTerm t ∧ n = w ^ 2 + t

/-- Open tail: n > 500. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → 1 ≤ n → ∃ w t : ℕ, IsTerm t ∧ n = w ^ 2 + t

/-- Builds a representation from explicit witnesses (w, x, y, z, k). -/
lemma mk (n w x y z k : ℕ) (h1 : n = w ^ 2 + (x ^ 2 + y ^ 2 + z ^ 2))
    (h2 : (x : ℤ) + 2 * y - 2 * z = 4 ^ k) : ∃ w t : ℕ, IsTerm t ∧ n = w ^ 2 + t := by
  refine ⟨w, x ^ 2 + y ^ 2 + z ^ 2, ?_, h1⟩
  unfold IsTerm
  exact ⟨x, y, z, k, rfl, h2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279616.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a279616_R1
