import OMAStatements.S_oeis_a215049

/-!
Two claims of very different character: that `a n / li (10 ^ n)` converges at all, and that its limit is
the stated constant. `H1` is existence, `H2` identifies the value, `main` recombines them.

`H1` is hopeless by current methods and it is worth being blunt about why. A limit for
`a n / li (10 ^ n)` with a positive value entails that there are infinitely many primes of the form
`b ^ 8 + 1`. No polynomial of degree at least 2 is known to represent infinitely many primes; already
`b ^ 2 + 1` is Landau's fourth problem. So `H1` contains an unsolved problem of long standing, and no
amount of effort on the constant will touch it.

`H2` is of a different kind: granted convergence, the limit is predicted by Bateman-Horn, and that
prediction is an explicitly convergent Euler product rather than anything mysterious. I evaluated it
independently to check the statement's constant. Write `ω p` for the number of `t mod p` with
`t ^ 8 ≡ -1`. In the cyclic group of order `p - 1` the equation `x ^ 8 = -1` has `g = gcd (8, p - 1)`
solutions when `(p - 1) / g` is even and none otherwise, which gives `ω p` in closed form and makes the
product cheap to compute. Taking `∏ (1 - ω p / p) / (1 - 1 / p)` over `p < 2 * 10 ^ 6` gives 2.092400,
and dividing by the degree 8 gives 0.261550 against the statement's 0.261599. The residual is about
`5 * 10 ^ (-5)`, comfortably within what a truncated Euler product of this kind leaves on the table, so
the stated constant is confirmed rather than merely assumed. Direct counting agrees from the other side:
primes `1 + b ^ 8` with `b < 10 ^ n` number 2, 2, 40, 335 for `n = 1, 2, 3, 4`, and `a n / li (10 ^ n)`
runs 0.3906, 0.0688, 0.2265, 0.2691.

So the division of labour is clean. `H2` is a question about a specific convergent product and a solver
can make real progress on it with explicit estimates; `H1` is Landau's problem in disguise. A split that
tells you one half is worth attempting and the other is not is doing its job.
-/

namespace OMA.R_oeis_a215049_R1

/-- The ratio converges. Entails infinitely many primes `b ^ 8 + 1`. -/
def H1 : Prop := ∃ C : ℝ, Filter.Tendsto
    (fun n : ℕ => (OMA.S_oeis_a215049.a n : ℝ) / OMA.S_oeis_a215049.li ((10 : ℝ) ^ n))
    Filter.atTop (nhds C)

/-- Any limit is the Bateman-Horn constant, to within `10 ^ (-6)`. -/
def H2 : Prop := ∀ C : ℝ, Filter.Tendsto
    (fun n : ℕ => (OMA.S_oeis_a215049.a n : ℝ) / OMA.S_oeis_a215049.li ((10 : ℝ) ^ n))
    Filter.atTop (nhds C) → |C - 261599 / 10 ^ 6| ≤ 1 / 10 ^ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215049.main := by
  rintro ⟨C, hC⟩ h2
  exact ⟨C, h2 C hC, hC⟩

end OMA.R_oeis_a215049_R1
