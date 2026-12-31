import OMAStatements.S_oeis_a306261

-- Reduction oeis-a306261.R1: finite range n ≤ 300 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a306261_R1


/-- The statement for all n up to 300. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ, p.Prime ∧ p ∣ (4 * (n : ℤ) ^ 2 - (2 * (k : ℤ) - 1) ^ 2).natAbs ∧ ∃ q : ℕ, q.Prime ∧ p + q = 2 * n

/-- The statement for all n above 300. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 4 ≤ n → ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ, p.Prime ∧ p ∣ (4 * (n : ℤ) ^ 2 - (2 * (k : ℤ) - 1) ^ 2).natAbs ∧ ∃ q : ℕ, q.Prime ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306261.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a306261_R1
