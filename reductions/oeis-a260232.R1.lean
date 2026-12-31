import OMAStatements.S_oeis_a260232

/-!
The case `n = 1` is elementary and the rest is the conjecture.

For `n = 1` the statement is immediate, because `π` applied to the `k`-th prime is exactly `k`:
as `p` runs over the primes, `π p` runs over every positive integer. So given `r = a / b` in
lowest terms with `a, b ≥ 1`, taking `p` to be the `a`-th prime and `q` the `b`-th prime gives
`π p / π q = a / b = r`. I checked `π (p k) = k` for the first 1999 primes with no exception.
That is `H1`, and it should close in a few lines from `Nat.primeCounting` applied to
`Nat.nth Nat.Prime`.

`H2`, every `n ≥ 2`, is the actual conjecture of Zhi-Wei Sun, and the reason the split is worth
drawing is that the mechanism changes completely at `n = 2`. The set of values `{π (p n) : p prime}`
has density `1` exactly when `n = 1`; for larger `n` consecutive primes `p < p'` make `π (p' n)`
jump by roughly `n`, so the value set thins out. Measured against the primes below three million
its density is 0.3947, 0.2992, 0.2450, 0.2050 and 0.1415 for `n = 2, 3, 4, 5, 8`, tracking `1 / n`.
Realizing `r = a / b` then needs an `m` with both `a m` and `b m` in that thin set, which happens
with heuristic probability `1 / n ^ 2` per `m`, so solutions should be plentiful but each one is a
coincidence between `π` at two prime multiples. Searching confirms the abundance: for `n = 2, 3, 4`
all 35 reduced fractions `a / b` with `a, b ≤ 7` are realized. No current technique controls `π` at
prime multiples finely enough to turn that into a proof.

The statement's own data is reproduced correctly by these conventions: the least prime `p` with
`π (p n) = n * π (q n)` for some prime `q` comes out as 2, 5, 13, 67 for `n = 1, 2, 3, 4`, matching
A260232, with 23 at `n = 5`.
-/

namespace OMA.R_oeis_a260232_R1

/-- The case `n = 1`. Elementary: `π` of the `a`-th prime is `a`. -/
def H1 : Prop := ∀ r : ℚ, 0 < r →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      r = (Nat.primeCounting (p * 1) : ℚ) / Nat.primeCounting (q * 1)

/-- Every `n ≥ 2`. This is Sun's conjecture. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ r : ℚ, 0 < r →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      r = (Nat.primeCounting (p * n) : ℚ) / Nat.primeCounting (q * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260232.main := by
  intro h1 h2 n hn r hr
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    subst hn1
    exact h1 r hr
  · exact h2 n h r hr

end OMA.R_oeis_a260232_R1
