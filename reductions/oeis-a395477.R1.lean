import OMAStatements.S_oeis_a395477

/-!
# A395477: no semiprime has exactly 542 coprime semiprime splittings

Write `r(N)` for `partitionCount N`, the number of ways to write `N = s + t`
with `s ≤ t` coprime semiprimes.  The claim is that `r(N) = 542` never happens.
This file splits it at `N = 60000`:

* `H1`: no semiprime `N ≤ 60000` has `r(N) = 542`.  This is a finite statement.
* `H2`: every semiprime `N > 60000` has `r(N) > 542`.  This is a lower bound for
  sums of two semiprimes, the open part.

**Search.**  Computing `r(N)` exactly for every semiprime `N ≤ 60000` (a
smallest-prime-factor sieve, then a direct count), every value `0 ≤ k < 600`
except `542` occurs.  So `542` is genuinely skipped, not merely out of range.

**Why the threshold is safe.**  `r(N)` grows roughly like `N / log² N`.  It is
smallest for odd `N`: one summand must then be even, i.e. of the form `2p`.  Even
`N` give about twice as many splittings.  The minimum of `r(N)` over semiprime
`N` in a window:

| window | min, odd `N` | min, even `N` |
|---|---|---|
| `[10000, 12000]` | 209 (`N = 10447`) | 355 |
| `[20000, 22000]` | 386 (`N = 20239`) | 701 |
| `[40000, 42000]` | 701 (`N = 40121`) | 1312 |
| `[60000, 62000]` | 985 (`N = 60211`) | 1926 |
| `[100000, 101000]` | 1534 (`N = 100481`) | 3084 |

Past `N ≈ 30000` no semiprime comes near 542, and at the threshold the margin is
almost a factor of 2.  The source's search to `5.6 · 10⁶` is consistent with this.
`H2` is still an unconditional lower bound on representations by semiprimes, of
the kind sieve methods (Chen) give only with ineffective or huge constants.
-/

namespace OMA.R_oeis_a395477_R1

open OMA.S_oeis_a395477

/-- The searched range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 60000 → Semiprime n → partitionCount n ≠ 542

/-- The tail: past the threshold every semiprime has more than 542 splittings. -/
def H2 : Prop := ∀ n : ℕ, 60000 < n → Semiprime n → 542 < partitionCount n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395477.main := by
  rintro h1 h2 ⟨n, hs, hn⟩
  rcases le_or_gt n 60000 with hle | hgt
  · exact h1 n hle hs hn
  · have := h2 n hgt hs
    omega

end OMA.R_oeis_a395477_R1
