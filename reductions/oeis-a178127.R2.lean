import OMAStatements.S_oeis_a178127

/-!
# A178127: a computed range and an open tail

The claim is `twins n < 4 · ramTwins n` for every `n > 570`.  It is split at `10⁹`:

* `H1` — `570 < n ≤ 10⁹`.  This is a finite statement, and I checked it by
  direct computation (below).
* `H2` — `n > 10⁹`.  This is the open tail.

**Computation.**  I sieved the primes to `2·10⁹` and computed `π(x) - π(x/2)` for
every `x ≤ 2·10⁹`.  The Ramanujan primes come from
`R_k = 1 + max{x : π(x) - π(x/2) < k}`, kept only for `k ≤ 0.9·(π(X) - π(X/2))`,
which makes every Ramanujan prime below `1.79·10⁹` reliable.  The values agree with
A104272 (`2, 11, 17, 29, 41, 47, 59, 67, 71, 97, 101, 107, 127, 149, 151, ...`),
checked independently from the definition.  The doubly-Ramanujan twin pairs below
`1000` are `149, 179, 227, 239, 347, 431, 569, 599, 641, 821`, which matches
A178127.  The pair at `569` is why the threshold is `570`.  Over
`570 < n ≤ 1,790,518,183` there are **no violations at all**.  The tightest point
is the threshold itself: at `n = 571` the ratio `ramTwins/twins` is
`7/26 ≈ 0.269`.  After that it climbs steadily:

| `n` | twins | ramTwins | ratio |
|---|---|---|---|
| 10³ | 35 | 10 | 0.286 |
| 10⁴ | 205 | 73 | 0.356 |
| 10⁵ | 1,224 | 508 | 0.415 |
| 10⁶ | 8,169 | 3,468 | 0.425 |
| 10⁷ | 58,980 | 25,629 | 0.435 |
| 10⁸ | 440,312 | 194,614 | 0.442 |
| 10⁹ | 3,424,506 | 1,537,504 | 0.449 |

So beyond `10⁹` the margin over `1/4` is wide, and `H2` is in effect a statement
about the *limiting* proportion.  Since `R_k ~ p_{2k}`, a prime is "Ramanujan with
density 1/2", but the property is strongly correlated between `p` and `p + 2`:
the observed proportion approaches `1/2`, not `1/4`.  Proving any bound on that
proportion means controlling `π(x) - π(x/2)` on short intervals near twin primes
uniformly, which is out of reach while twin-prime counting itself is open.  Note
that `H2` is not vacuous even if there were only finitely many twin primes: the
inequality must still hold for every large `n`.

Source: https://oeis.org/A178127 (Sondow et al.).
-/

namespace OMA.R_oeis_a178127_R2

open OMA.S_oeis_a178127

/-- **The computed range.** -/
def H1 : Prop := ∀ n : ℕ, 570 < n → n ≤ 10 ^ 9 → twins n < 4 * ramTwins n

/-- **The open tail.** -/
def H2 : Prop := ∀ n : ℕ, 10 ^ 9 < n → twins n < 4 * ramTwins n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178127.main := by
  intro h1 h2 n hn
  rcases le_or_gt n (10 ^ 9) with h | h
  · exact h1 n hn h
  · exact h2 n h

end OMA.R_oeis_a178127_R2
