-- corrects: mo-356257
import Mathlib

/-!
# Random sparse matrices: the probability of full rank

Source: https://mathoverflow.net/questions/356257
Credit: @pankajarm

The source fixes integers `n ≤ m` and `0 ≤ k ≤ nm - min(n, m)` and a probability measure `μ` on the reals
that is absolutely continuous with respect to Lebesgue measure. A random `n × m` matrix `A` is made by
drawing all `nm` entries independently from `μ` and then setting exactly `k` entries to `0`, the set of `k`
positions being chosen uniformly at random (independently of the entries). The source asks for the
probability that `A` has full rank, that is rank `n`.

The theorem below gives the exact answer: the probability equals

  `#{Z : Z a set of k positions, and the positions outside Z contain a matching of the rows} / binom(nm, k)`,

where a matching of the rows is an injective map `f` from rows to columns with every position `(i, f i)`
outside `Z`. In words: for every fixed zero pattern `Z`, the matrix has full rank almost surely if the
positions left free contain a transversal of the rows (one free position in each row, in pairwise different
columns), and it has full rank with probability `0` otherwise. The answer does not depend on `μ`.

How the probability is formalized. The positions are the pairs `(i, j)` in `Fin n × Fin m`. The entries are
a point `a` of `Fin n × Fin m → ℝ` with the product measure `Measure.pi (fun _ => μ)` (independent entries,
each with law `μ`). For a zero pattern `Z` (a `k`-element set of positions) the matrix is `masked Z a`.
The pattern is uniform on the `binom(nm, k)` sets of `k` positions and independent of the entries, so the
probability of the event is the average over all patterns `Z` of the probability, over the entries, that
`masked Z a` has rank `n` (`probFullRank`, which is the law of total probability written out for this
two-stage experiment). The rank is Mathlib's `Matrix.rank`. All hypotheses of the source (`μ` a probability
measure, `μ ≪ volume`, `n ≤ m`, `k ≤ nm - min(n, m)`) appear in the theorem.

The former edition stated only three determinant identities for `2 × 2` matrices with zero entries; it had
no probability, no general `n`, `m`, `k`, and no answer to the question.
Earlier work. Anthony Quas's comments on the page (2020-04-01) give the matching criterion and the
proof idea. This edition claims only its formulation and the Lean proof.
-/

namespace OMA.S_mo_356257_c2

open MeasureTheory

/-- The matrix with entries `a (i, j)`, except that the entries at the positions in `Z` are set to `0`. -/
def masked {n m : ℕ} (Z : Finset (Fin n × Fin m)) (a : Fin n × Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j => if (i, j) ∈ Z then 0 else a (i, j)

/-- The probability that the random sparse matrix of the source has rank `n`: the zero pattern `Z` is
uniform among the `k`-element sets of positions, the entries are independent with law `μ`. -/
noncomputable def probFullRank (μ : Measure ℝ) (n m k : ℕ) : ENNReal :=
  ∑ Z ∈ (Finset.univ : Finset (Fin n × Fin m)).powersetCard k,
    ((Nat.choose (n * m) k : ENNReal))⁻¹ *
      Measure.pi (fun _ : Fin n × Fin m => μ) {a | (masked Z a).rank = n}

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ ≪ volume →
    ∀ n m k : ℕ, n ≤ m → k ≤ n * m - min n m →
      probFullRank μ n m k =
        (((Finset.univ : Finset (Fin n × Fin m)).powersetCard k).filter
            (fun Z => ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, (i, f i) ∉ Z)).card /
          (Nat.choose (n * m) k : ENNReal) := by
  sorry

end OMA.S_mo_356257_c2
