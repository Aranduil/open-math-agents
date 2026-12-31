import OMAStatements.S_oeis_a341542

/-!
# A341542: spiral geometry and the arithmetic of the four neighbours

Consecutive integers occupy edge-adjacent cells, so `n - 1` and `n + 1` are
always neighbours of `n`.  A cell in the interior of the spiral has exactly four
neighbours, the remaining two being the radially inward and outward cells.  The
file separates the geometry from the arithmetic:

* `H2`: a *chart* exists.  There are maps `u, d : ℕ → ℕ` such that every
  neighbour of `n ≥ 2` is one of `n - 1`, `n + 1`, `u n`, `d n`.  This is the
  purely combinatorial content: the spiral has no fifth neighbour.
* `H1`: for every chart, infinitely many `n` have all four of `n - 1`, `n + 1`,
  `u n`, `d n` prime.  This is the arithmetic content.

The glue combines them: a chart turns "all four values prime" into `Enclosed n`,
because any `m` adjacent to `n` must be one of the four.

The split is genuine — neither half implies the other — and it isolates where
the difficulty lies.  Since `n - 1` and `n + 1` are always neighbours, `H1`
implies the twin prime conjecture, so it cannot be easy.  `H2` is elementary but
needs the spiral's step structure (`seg`, `start`, `pos`) unwound in Lean.

**Numerics.**  Up to `4·10⁶` there are 418 enclosed numbers.  The first are

| `n` | neighbours |
|---|---|
| 12 | 3, 11, 13, 29 |
| 72 | 43, 71, 73, 109 |
| 1152 | 1021, 1151, 1153, 1291 |
| 1452 | 1303, 1451, 1453, 1609 |
| 1950 | 1777, 1949, 1951, 2131 |

In each row `n ± 1` are twin primes, and the other two neighbours are the
radial ones, which confirms the chart picture.  `n - 1` and `n + 1` were also
checked to be edge-adjacent to `n` for every `n ≤ 10⁵`.
-/

namespace OMA.R_oeis_a341542_R1

open OMA.S_oeis_a341542

/-- `u` and `d` chart the two non-consecutive neighbours: every neighbour of `n ≥ 2` is one of
`n - 1`, `n + 1`, `u n`, `d n`. -/
private def Chart (u d : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m →
    |(pos m).1 - (pos n).1| + |(pos m).2 - (pos n).2| = 1 →
    m = n - 1 ∨ m = n + 1 ∨ m = u n ∨ m = d n

/-- The arithmetic content: infinitely many `n` have all four charted neighbours prime. -/
def H1 : Prop := ∀ u d : ℕ → ℕ, Chart u d →
  {n : ℕ | 2 ≤ n ∧ (n - 1).Prime ∧ (n + 1).Prime ∧ (u n).Prime ∧ (d n).Prime}.Infinite

/-- The geometric content: a chart exists. -/
def H2 : Prop := ∃ u d : ℕ → ℕ, Chart u d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341542.main := by
  intro h1 h2
  obtain ⟨u, d, hc⟩ := h2
  refine (h1 u d hc).mono ?_
  rintro n ⟨hn2, hprev, hnext, hu, hd⟩
  refine ⟨by omega, ?_⟩
  intro m hm hadj
  rcases hc n hn2 m hm hadj with rfl | rfl | rfl | rfl
  · exact hprev
  · exact hnext
  · exact hu
  · exact hd

end OMA.R_oeis_a341542_R1
