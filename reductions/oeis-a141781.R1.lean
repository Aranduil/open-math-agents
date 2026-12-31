import OMAStatements.S_oeis_a141781

/-!
# A141781: a searched range and an open tail

The claim is that every composite value of A120292 is a semiprime.  The file
splits it at `n = 60000`:

* `H1`: `1 ≤ n ≤ 60000`.  A finite statement, settled by the search below.
* `H2`: `n > 60000`.  The open tail.

**A closed form (for whoever proves either half).**  The matrix is
`J + D`, where `J` is all ones and `D = diag(-1/(1+pᵢ))`, because
`pᵢ/(1+pᵢ) = 1 - 1/(1+pᵢ)`.  The matrix determinant lemma for a rank-one update
gives

`det = (∏ᵢ Dᵢᵢ) · (1 + ∑ᵢ 1/Dᵢᵢ) = (-1)ⁿ (1 - n - ∑ᵢ pᵢ) / ∏ᵢ (1 + pᵢ)`.

So `A120292(n) = (n - 1 + ∑_{i≤n} pᵢ) / gcd(n - 1 + ∑_{i≤n} pᵢ, ∏_{i≤n} (1 + pᵢ))`.
This was verified against the determinant computed directly over `ℚ` for
`n ≤ 8`, giving `2, 1, 1, 5, 1, 23, 1, 1`.  Mathlib has no rank-one determinant
lemma, so the identity has to be proved by hand; with it, the problem becomes
purely arithmetic and all linear algebra disappears.

**Search.**  Using the closed form, with the valuations `v_q(∏(1+pᵢ))` kept
incrementally and `n - 1 + ∑ pᵢ` factored, all `n ≤ 60000` were checked.  There
are 44416 indices with `A120292(n) > 1`, of which exactly 300 are composite, and
every one of those 300 is a semiprime.  The largest are `A120292(59964) =
10691663557` and `A120292(59789) = 10626476039`.

**Why it is plausible, and still open.**  Dividing out the gcd strips exactly
the primes `q` that divide some `1 + pᵢ`, i.e. all `q` for which some prime
below `pₙ` is `≡ -1 (mod q)`.  For small `q` that happens with high
multiplicity, so the surviving part of `n - 1 + ∑ pᵢ` is built only from primes
whose residue class `-1` is missed by every prime up to `pₙ` — necessarily
large ones.  A number of size about `n² log n` built from large primes rarely
has three factors.  Making that uniform in `n` needs lower bounds on the least
prime in the class `-1 mod q`, which is where the problem becomes open.
-/

namespace OMA.R_oeis_a141781_R1

open OMA.S_oeis_a141781

/-- The searched range. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 60000 → 1 < A120292 n → ¬ (A120292 n).Prime →
  ArithmeticFunction.cardFactors (A120292 n) = 2

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 60000 < n → 1 < A120292 n → ¬ (A120292 n).Prime →
  ArithmeticFunction.cardFactors (A120292 n) = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141781.main := by
  intro h1 h2 n hn
  rcases le_or_gt n 60000 with hle | hgt
  · exact h1 n hn hle
  · exact h2 n hgt

end OMA.R_oeis_a141781_R1
