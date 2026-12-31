import OMAStatements.S_oeis_a235354

/-!
The target is a conjunction of two claims that need opposite kinds of theorem, which is the reason to
split it rather than attack it whole.

Recall the setting: for the `n`-th prime `p`, `a n` is the least `k > 1` such that the base-`k` digits
of `p`, read as a decimal number, are prime. Taking `k = 10` returns `p` itself, so `2 ≤ a n ≤ 10`
always, and `a n = 10` means every one of `k = 2, …, 9` failed.

`H1`, that each value `2, …, 10` occurs infinitely often, is a LOWER bound: it asserts the infinitude of
primes `p` for which a particular thin digit-reading is prime. That is a Hardy-Littlewood-type infinitude
for a sparse sequence, the same kind of statement as "infinitely many primes of shape X", and nothing of
that kind is known here.

`H2`, that the mean tends to 10, is an UPPER bound in disguise. Since `a n ≤ 10` with equality off the
exceptional set, the mean tends to 10 exactly when `{n : a n < 10}` has density zero, i.e. when for each
`k` in `2, …, 9` the primes whose base-`k` reading is prime are a density-zero subset of the primes. The
base-`k` reading of `p` is about `10 ^ (log p / log k)`, so its primality chance is of order
`log k / (log 10 * log p)`, which tends to 0: heuristically the density is zero, and upper bounds for
thin sequences are the side of this subject where sieve methods actually deliver. So `H2` is the half
worth attempting, and `H1` is the half that is a genuine open-ended search.

The data supports both and shows how slowly they converge. Over the first 6000 primes the mean runs
4.270, 5.368, 5.638, 6.180, 6.429 at `n = 100, 500, 1000, 3000, 6000`, and the share with `a n = 10`
runs 0.080, 0.178, 0.227, 0.295, 0.330 -- rising steadily, nowhere near 10 and 1 yet, exactly as a
`1 / log p` exceptional density predicts. All nine values are attained early. Among the small values the
counts at `n = 6000` are 618, 480, 1358, 336, 317, 327, 458, 127 for `a = 2, …, 9`, so `a = 4` is the
commonest by a wide margin even though `k = 2` and `k = 3` are tried first. The reason is digit count:
the base-4 reading of `p` has about half as many digits as the base-2 reading and fewer than the base-3
one, hence is a much smaller decimal number and likelier prime. `a = 9` is rarest because reaching it
requires seven earlier failures.
-/

namespace OMA.R_oeis_a235354_R1

/-- Each value `2, …, 10` occurs infinitely often. A lower bound: infinitude of a thin prime family. -/
def H1 : Prop := ∀ b : ℕ, 2 ≤ b → b ≤ 10 →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a235354.a n = b}

/-- The mean tends to 10, equivalently `{n : a n < 10}` has density zero. An upper bound. -/
def H2 : Prop := Filter.Tendsto
    (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (OMA.S_oeis_a235354.a i : ℝ)) / (n : ℝ))
    Filter.atTop (nhds 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235354.main := fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a235354_R1
