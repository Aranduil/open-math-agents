import OMAStatements.S_oeis_a393928

/-!
# A393928: a searched range and an open tail

The claim: for every prime `p` some `p - 1` consecutive primes hit every nonzero
residue mod `p` exactly once.  The file splits it at `p = 23`:

* `H1`: `p ≤ 23`.  Settled by the search below; each case is a finite check.
* `H2`: `p > 23`.  The open tail.

**Search.**  A segmented sieve, keeping a sliding window of the last `p - 1`
residues mod `p` for each target `p`, found the least starting prime `q`.  The values for
`p ≤ 19` were rechecked, including minimality, by an independent Python sieve:

| `p` | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 |
|---|---|---|---|---|---|---|---|---|---|
| `q` | 3 | 5 | 11 | 11 | 41 | 10267 | 832361 | 1565437 | 52112257 |

For `p = 31` the same search found `q = 15203906741`.  For `p = 29` it found
nothing below `1.5 · 10¹⁰`.  That is why the searched range stops at `23`.

**Why the tail is hard.**  For a random window the chance that `p - 1` residues
form a permutation of the nonzero classes is `(p-1)!/(p-1)^{p-1} ≈ √(2πp) e^{-(p-1)}`.
Consecutive primes are moreover biased against repeating a residue class
(Lemke Oliver–Soundararajan), which helps here.  Even so, the number of windows to try grows exponentially in `p`.  The
observed least `q` grows by about a factor of 17 per prime step on average,
from `p = 13` to `p = 31`, so witnesses for larger `p` soon pass any feasible search.  A proof
would need a Maynard–Tao-type theorem controlling the residues of `p - 1`
*consecutive* primes simultaneously, which is not available.
-/

namespace OMA.R_oeis_a393928_R1

/-- The searched range. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 23 → ∃ q : ℕ, q.Prime ∧ ∃ k : ℕ, Nat.nth Nat.Prime k = q ∧
    (Finset.range (p - 1)).image (fun i => Nat.nth Nat.Prime (k + i) % p) = Finset.Icc 1 (p - 1)

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 23 < p → ∃ q : ℕ, q.Prime ∧ ∃ k : ℕ, Nat.nth Nat.Prime k = q ∧
    (Finset.range (p - 1)).image (fun i => Nat.nth Nat.Prime (k + i) % p) = Finset.Icc 1 (p - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393928.main := by
  intro h1 h2 p hp
  rcases le_or_gt p 23 with hle | hgt
  · exact h1 p hp hle
  · exact h2 p hp hgt

end OMA.R_oeis_a393928_R1
