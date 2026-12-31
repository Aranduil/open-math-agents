import OMAStatements.S_oeis_a117301

-- Reduction oeis-a117301.R1 of A117301: a(n) = prime(n+3)*prime(n) - prime(n+1)*prime(n+2).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A117301 via infinitely many prime quadruplets (p, p+2, p+6, p+8)

Hilliard's conjecture is that `|a(n)| = 12` for infinitely many `n`, where
`a(n) = p_{n+3} p_n - p_{n+1} p_{n+2}`.

Key identity: whenever four consecutive primes have the quadruplet shape
`p_n, p_n+2, p_n+6, p_n+8` (equivalently `p_{n+1}=p_n+2`, `p_{n+2}=p_n+6`,
`p_{n+3}=p_n+8`), then
  `a(n) = (p_n+8) p_n - (p_n+2)(p_n+6) = (p_n^2+8 p_n) - (p_n^2+8 p_n+12) = -12`,
independently of `p_n`.  So every such index lands in the target set.

Thus the conjecture follows from the (open, first Hardy–Littlewood) statement
that there are infinitely many indices with this quadruplet shape.

* `H1` — the open core: infinitely many quadruplet indices.
* `H2` — the connecting identity: a quadruplet index forces `a(n) = -12` (provable algebra).

`main` restricts `H1`'s infinite set into the target set using `H2`.
-/

namespace OMA.R_oeis_a117301_R1

open OMA.S_oeis_a117301

/-- The open core: infinitely many indices `n ≥ 1` whose four consecutive primes form a
quadruplet `p_n, p_n+2, p_n+6, p_n+8` (the first Hardy–Littlewood prime-quadruplet conjecture). -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | 1 ≤ n ∧
    nthPrime (n + 1) = nthPrime n + 2 ∧
    nthPrime (n + 2) = nthPrime n + 6 ∧
    nthPrime (n + 3) = nthPrime n + 8}

/-- The connecting identity: a quadruplet index forces the Hilliard value to be `-12`. -/
def H2 : Prop :=
  ∀ n : ℕ, nthPrime (n + 1) = nthPrime n + 2 → nthPrime (n + 2) = nthPrime n + 6 →
    nthPrime (n + 3) = nthPrime n + 8 → hilliard n = -12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117301.main := by
  intro h1 h2
  refine h1.mono ?_
  intro n hn
  obtain ⟨hn1, ha, hb, hc⟩ := hn
  exact ⟨hn1, Or.inr (h2 n ha hb hc)⟩

end OMA.R_oeis_a117301_R1
