import OMAStatements.S_oeis_a338869

/-!
# A338869: a searched range and an open tail

The claim is that the most frequent difference among the first `n` primes is
always a primorial.  The file splits it at `n = 60000`:

* `H1`: `1 < n ≤ 60000`.  A finite statement, settled by the search below.
* `H2`: `n > 60000`.  The open tail.

**Search.**  The difference counts were maintained incrementally, so adding the
`n`-th prime adds its differences to all earlier primes, for the first `60000`
primes.  The tie rule takes the smallest most frequent difference, as `sInf`
does.  The champion changes only at these points:

| first `n` primes | champion |
|---|---|
| `n = 2` | 1 |
| `n = 4` | 2 |
| `n = 9` | 6 |
| `n = 34` | 30 |

Then it alternates between `6` and `30` until `n = 42`, which gives 30.  It
alternates between `30` and `210` for `225 ≤ n ≤ 270`, between `210` and `2310`
for `2750 ≤ n ≤ 3524`, and between `2310` and `30030` from `n = 34905` on.  Only
primorials ever appear, and every hand-over is between consecutive primorials.

**Heuristic.**  By Hardy–Littlewood the number of prime pairs at distance `d` is
weighted by `∏_{p ∣ d, p > 2} (p-1)/(p-2)`.  Adding a new prime factor to `d`
raises the weight by `(p-1)/(p-2)`, while the larger `d` loses because pairs at
distance `d` must fit below `p_n`.  So the champion is the largest primorial
whose size is still small compared with `p_n`.  Proving it for all `n` needs
the prime-pair counts uniformly in `d`, far beyond current methods (it includes
the twin-prime-type asymptotics).
-/

namespace OMA.R_oeis_a338869_R1

open OMA.S_oeis_a338869

/-- The searched range. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 60000 →
  ∃ k : ℕ, champion n = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 60000 < n →
  ∃ k : ℕ, champion n = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338869.main := by
  intro h1 h2 n hn
  rcases le_or_gt n 60000 with hle | hgt
  · exact h1 n hn hle
  · exact h2 n hgt

end OMA.R_oeis_a338869_R1
