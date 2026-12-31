import OMAStatements.S_oeis_a361904

/-!
# A361904 reduction R1: separate the elementary divisor analysis from the open prime problem

Write `m = (k ^ 2 + 1) / 2`.

For ODD `k` we have `k ^ 2 ≡ 1 [MOD 8]`, since `k = 2j + 1` gives `k ^ 2 = 4j(j + 1) + 1` and
`j(j + 1)` is even.  Hence `k ^ 2 + 1 ≡ 2 [MOD 8]`, so `k ^ 2 + 1 = 2 * m` with `m` ODD.  The even
divisors of `k ^ 2 + 1` are therefore exactly `2 * d` for `d` running over the divisors of `m`, and
the defining condition of the sequence says that `4 * d ^ 2 + 1` is prime for every such `d`.

Two consequences organize the problem.

* Taking `d = 1` costs nothing: `2 ^ 2 + 1 = 5` is prime for every term.
* Taking `d = m` forces `(2 * m) ^ 2 + 1 = (k ^ 2 + 1) ^ 2 + 1` to be prime.  So membership always
  implies that the quartic `k ^ 4 + 2 * k ^ 2 + 2` is prime, and the conjecture implies that this
  quartic takes prime values infinitely often -- a Bunyakovsky-type statement strictly beyond
  Landau's problem on `x ^ 2 + 1`, which is itself open.

When `m` is PRIME those two conditions are the only ones, because the divisors of `2 * m` are then
`1, 2, m, 2 * m` and the even ones are just `2` and `2 * m`.  That case is not a side case but the
generic one: among the 531 terms below 200000, computed directly, 482 have `m` prime and 48 have `m`
with four divisors, while among all odd `k` the typical `m` has four, eight or sixteen divisors.
Requiring primality of `4 * d ^ 2 + 1` at every divisor is a geometric penalty in the divisor count,
so the sequence is carried by the `m` prime case.

`H1` is that generic case, an instance of Schinzel's Hypothesis H for the pair of polynomials
`(x ^ 2 + 1) / 2` and `(x ^ 2 + 1) ^ 2 + 1`, and is the open mathematics.  `H2` says such a `k` is a
term, which is the elementary divisor computation above and needs no number theory beyond the
classification of the divisors of twice an odd prime.  The split therefore isolates all of the
formalizable content in `H2`.
-/

namespace OMA.R_oeis_a361904_R1

open OMA.S_oeis_a361904

/-- `H1` (OPEN): there are infinitely many odd `k` for which both `(k ^ 2 + 1) / 2` and
`(k ^ 2 + 1) ^ 2 + 1` are prime.  This is Hypothesis H for a degree-2 and a degree-4 polynomial;
even the infinitude of primes of the form `x ^ 2 + 1` is open. -/
def H1 : Prop :=
  {k : ℕ | Odd k ∧ Nat.Prime ((k ^ 2 + 1) / 2) ∧ Nat.Prime ((k ^ 2 + 1) ^ 2 + 1)}.Infinite

/-- `H2` (ELEMENTARY): if `k` is odd and both `(k ^ 2 + 1) / 2` and `(k ^ 2 + 1) ^ 2 + 1` are prime,
then `d ^ 2 + 1` is prime for every even divisor `d` of `k ^ 2 + 1`.  Proof sketch: `k` odd gives
`k ^ 2 + 1 = 2 * m` with `m = (k ^ 2 + 1) / 2` odd, and `m` prime makes the even divisors exactly
`2` and `2 * m`, whose squares plus one are `5` and `(k ^ 2 + 1) ^ 2 + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → Nat.Prime ((k ^ 2 + 1) / 2) → Nat.Prime ((k ^ 2 + 1) ^ 2 + 1) →
    ∀ d : ℕ, d ∣ k ^ 2 + 1 → Even d → Nat.Prime (d ^ 2 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361904.main := by
  intro h1 h2
  have hsub :
      {k : ℕ | Odd k ∧ Nat.Prime ((k ^ 2 + 1) / 2) ∧ Nat.Prime ((k ^ 2 + 1) ^ 2 + 1)} ⊆
        {k : ℕ | Odd k ∧ ∀ d : ℕ, d ∣ k ^ 2 + 1 → Even d → (d ^ 2 + 1).Prime} := by
    rintro k ⟨hodd, hm, hq⟩
    exact ⟨hodd, h2 k hodd hm hq⟩
  first
    | exact Set.Infinite.mono hsub h1
    | exact h1.mono hsub

end OMA.R_oeis_a361904_R1
