import OMAStatements.S_oeis_a262439_c2

/-!
Three independent conjectures of Sun about `a n = π (1 + n (n + 1) / 2)`, bundled as one conjunction.
They need entirely different arguments and have very different prospects, so each gets its own step.

`H1`, strict monotonicity, is a PRIME GAP statement of Legendre strength and is the hopeless one. It says
there is always a prime in `(T n + 1, T (n + 1) + 1]`, an interval of length `n + 1` sitting at height
`T n ≈ n ^ 2 / 2`, so the gap is of order the square root of the position -- exactly the strength of
"a prime between consecutive squares", which no method reaches.

`H2`, that `a (n + 1) ^ (1 / (n + 1)) < a n ^ (1 / n)` for `n ≥ 3`, is a smoothness claim about growth
rather than about gaps. Since `a n ≈ n ^ 2 / (4 log n)` the roots tend to 1 from above -- 1.5874, 1.4310,
1.3195, 1.1123, 1.0394, 1.0107 at `n = 3, 5, 10, 50, 200, 1000` -- and the inequality is a statement that
the approach is monotone. This is the half most likely to yield to explicit prime-counting bounds, since
it only needs `a` pinned between two slowly varying functions, not controlled gap by gap.

`H3`, that every `a n` with `n > 1` is `a k + a m` for some `0 < k ≤ m < n`, is the delicate one, and its
margin is worth knowing before anyone attacks it. Counting representations gives only 4, 6, 11 and 9 at
`n = 10, 100, 500, 1500` -- single digits, unlike the lavish abundance one sometimes finds in additive
conjectures. The heuristic matches: fixing `k`, the value `a n - a k` must land on some `a m`, and near
`a n` the values of `a` have density about `2 log n / n` among the integers, so summing over `k < n`
predicts roughly `2 log n` representations. That is 14.6 at `n = 1500` against 9 observed, the right order.
The consequence matters: the expected count GROWS, if only logarithmically, so the chance of no
representation behaves like `n ^ (-2)` and the sum over `n` converges -- finitely many exceptions expected,
and none up to 1900. Had the count been bounded instead, the same reasoning would predict infinitely many
failures and `H3` would be suspect.

All three verified to `n = 1900` with no exceptions. First values `a 1 … a 12` are
1, 2, 4, 5, 6, 8, 10, 12, 14, 16, 19, 22.
-/

namespace OMA.R_oeis_a262439_c2_R1

/-- Strict monotonicity: a prime in every interval between consecutive triangular numbers. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a262439_c2.a n < OMA.S_oeis_a262439_c2.a (n + 1)

/-- The `n`-th roots decrease from `n = 3` on. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
    ((OMA.S_oeis_a262439_c2.a (n + 1) : ℝ) ^ ((1 : ℝ) / (n + 1))) <
      (OMA.S_oeis_a262439_c2.a n : ℝ) ^ ((1 : ℝ) / n)

/-- Every term past the first is a sum of two earlier terms. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ m < n ∧
    OMA.S_oeis_a262439_c2.a n = OMA.S_oeis_a262439_c2.a k + OMA.S_oeis_a262439_c2.a m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262439_c2.main :=
  fun h1 h2 h3 => ⟨⟨h1, h2⟩, h3⟩

end OMA.R_oeis_a262439_c2_R1
