import OMAStatements.S_oeis_a335641

-- Reduction oeis-a335641.R1 of A335641: Number of ordered ways to write 2n+1 as p + x*(9x+7) with p prime and x an integer.
-- Credit: @koganei
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of two claims that Sun recorded together but which are
-- mathematically separate, so they are split here into one step each.
--
--   H1 is Conjecture 1 proper: every odd 2n+1 has at least one representation. It is the
--      Goldbach-shaped half -- an existence statement about primes in a sparse shifted set.
--
--   H2 is the "a(n) = 1 only for these 21 values" half, stated positively: off that finite
--      list there are at least TWO representations. Stating it this way rather than as the
--      contrapositive keeps it a statement about representation counts, which is what any
--      proof would actually estimate, and makes `main` immediate.
--
-- H2 is strictly the stronger of the two on n outside the list, but it says nothing about the
-- 21 listed values, so H1 is still needed there and the split loses nothing.
--
-- Status: both halves are open. An independent brute force over n = 1..300000 (sieve to 600002,
-- all x with x*(9x+7) <= 2n+1, counting (p, x) pairs) found no n with a(n) = 0 and no n outside
-- the listed set with a(n) = 1, so neither half has a small counterexample.

namespace OMA.R_oeis_a335641_R1

/-- Conjecture 1 of A335641: every odd number `2n+1` with `n > 0` has at least one
representation `2n+1 = p + x(9x+7)` with `p` prime and `x` an integer. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < OMA.S_oeis_a335641.a n

/-- The second half, stated positively: off the 21 exceptional values, the representation is
never unique -- there are at least two. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    n ∉ ({1, 4, 5, 7, 8, 18, 24, 25, 42, 68, 70, 85, 117, 118, 196, 238, 287, 497, 628, 677,
      732} : Finset ℕ) → 2 ≤ OMA.S_oeis_a335641.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335641.main := by
  intro h1 h2 n hn
  refine ⟨h1 n hn, ?_⟩
  intro hone
  by_contra hmem
  have := h2 n hn hmem
  omega

end OMA.R_oeis_a335641_R1
