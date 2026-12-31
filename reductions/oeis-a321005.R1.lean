import OMAStatements.S_oeis_a321005

/-!
The target is a conjunction of three asymptotic equivalences, and they are not three independent
claims: given the prime number theorem all three right-hand sides are equivalent to `n / (2 log n)`.
Indeed `Li (p n) ∼ π (p n) = n` and `p n ∼ n log n`, so `Li (p n) ^ 2 / (2 * p n) ∼ n ^ 2 / (2 n log n)`;
`(n - 4) / (2 log n) ∼ n / (2 log n)` trivially; and `π n / 2 ∼ n / (2 log n)` is the prime number
theorem again. Sloane's own formulation already writes the last two as one chain. So the mathematical
content is a single asymptotic for `a`, and the rest is bookkeeping with standard prime asymptotics.

The split says exactly that. `H1` is the content, stated against the simplest of the three forms, and
`H2` is the bookkeeping: any function equivalent to `π n / 2` is equivalent to the other two. `H2`
needs no knowledge of `a` whatsoever and is provable from the prime number theorem together with
`Li x ∼ x / log x` and `p n ∼ n log n`; it is the piece a formalization effort should take first,
since it is a known-theorem exercise, and it removes two thirds of the statement.

Worth knowing before attacking `H1`: the heuristic is clean and the three forms converge at very
different rates. Among the roughly `n` primes below `p = p n` each has an inverse mod `p` that should
behave like a uniform residue, so the chance it is again a prime below `p` is about `n / p`, giving
`n ^ 2 / (2 p)` unordered pairs -- which is Hasler's form, and it is the sharpest numerically by a wide
margin. Counting pairs directly: at `n = 20000`, `a n = 901` against `Li (p) ^ 2 / (2 p) = 896.1`, an
agreement of half a percent, while `(n - 4) / (2 log n) = 1009.5` is 12 percent high and `π n / 2 = 1131`
is 25 percent high. Earlier values `a n = 4, 9, 19, 68, 168, 377` at `n = 50, 100, 300, 1000, 3000, 8000`
track the `Li` form similarly. The ratio `a n / (n / (2 log n))` is only 0.89 at `n = 20000` and is not
monotone, which is the usual `1 / log n` approach to the limit; do not read the wandering as evidence
against the conjecture.
-/

namespace OMA.R_oeis_a321005_R1

/-- The content: `a n` is asymptotically `π n / 2`. -/
def H1 : Prop := Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (OMA.S_oeis_a321005.a n : ℝ))
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / 2)

/-- The bookkeeping: the three stated forms agree, by the prime number theorem. Nothing about `a`. -/
def H2 : Prop := ∀ f : ℕ → ℝ,
    Asymptotics.IsEquivalent Filter.atTop f (fun n : ℕ => (Nat.primeCounting n : ℝ) / 2) →
      Asymptotics.IsEquivalent Filter.atTop f
          (fun n : ℕ => OMA.S_oeis_a321005.Li (OMA.S_oeis_a321005.prime n : ℝ) ^ 2 /
            (2 * (OMA.S_oeis_a321005.prime n : ℝ))) ∧
        Asymptotics.IsEquivalent Filter.atTop f
          (fun n : ℕ => ((n : ℝ) - 4) / (2 * Real.log n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321005.main := by
  intro h1 h2
  obtain ⟨hLi, hlog⟩ := h2 _ h1
  exact ⟨hLi, hlog, h1⟩

end OMA.R_oeis_a321005_R1
