-- corrects: oeis-a395726
import Mathlib

/-!
# OEIS A395726: all three conjectured formulas for the array

Source: https://oeis.org/A395726
Credit: @pankajarm

The entry (Mikhail Kurkov, Jun 13 2026, offset 0), as it reads on 2026-12-29. Name: Array read
by ascending antidiagonals: A(n, k) = A(n, k-A002024(k)) + A002024(k) * A(n-1, k) with
A(n, 0) = 0^n, A(0, k) = 1. Formula section:

  Conjecture 1: A(n, k) = (Sum_{j=1..f(k)} binomial(f(k)-1, j-1) * (f(k) - A002260(k) - j) *
    j^(n+f(k)-2) * (-1)^(f(k)+j+1)) / (f(k)-1)! for k > 0 where f(n) = A002024(n).
  Conjecture 2: g.f. for k-th column is
    1 / Product_{j=0..f(k+1)-1} (1 - (j + [A002260(k+1) > (f(k+1) - j)]) * x).
  Conjecture 3: A(n, k) = Sum_{j=1..k} Stirling2(n + f(j) - 1, f(j)) for n > 0.

Stated here: the three conjectures together, for the array defined by the rules of the name.

Conventions.
* `f k` is A002024(k) (offset 1: `k` appears `k` times, 1, 2, 2, 3, 3, 3, ...), by the formula
  of the entry's PARI program, `(sqrtint(8*k-7)+1)\2`, as in the earlier edition. `f 0 = 0`
  is never used.
* `t k` is A002260(k) (offset 1: the triangle 1; 1, 2; 1, 2, 3; ... read by rows), written
  `k - f(k) (f(k) - 1) / 2`, the position of `k` inside its block of equal values of `f`.
* `A n k` is the array, rows `n ≥ 0` and columns `k ≥ 0`, exactly as in the earlier edition:
  `A(0, k) = 1`, `A(n, 0) = 0` for `n ≥ 1`, and `A(n, k) = A(n, k - f(k)) + f(k) A(n-1, k)`
  for `n, k ≥ 1`.
* Conjecture 1 is stated in `ℚ`, for all `n ≥ 0` and `k > 0`. The exponent `n + f(k) - 2` is a
  natural number except for `n = 0`, `k = 1`, where it would be `-1`; there the only term has
  base `j = 1`, and Lean's truncated subtraction gives `1^0 = 1 = 1^(-1)`, so nothing changes.
* Conjecture 2 is stated in the ring of formal power series over `ℚ`: the series
  `∑_n A(n, k) x^n` times the product is `1`, which says that the series is the reciprocal of
  the product. `[P]` is the Iverson bracket; `f(k+1) - j` is a natural number because
  `j < f(k+1)`.
* Conjecture 3 is the statement of the earlier edition, word for word. `Stirling2` is
  `Nat.stirlingSecond`.

The formula section has a fourth line, given without the word conjecture:
A(n, binomial(k,2)) = Stirling2(n+k, k). It is not stated here, because it is false as printed:
for n = 1, k = 2 the left side is A(1, 1) = 1 and the right side is Stirling2(3, 2) = 3. (With
binomial(k+1, 2) in place of binomial(k, 2) it is the case `r = 0` of the lemma `master` in
the proof file.)

Earlier work. This pair is a Lean formalisation of a result that has already been argued in
writing; what is new here is the Lean proof of conjectures 1 and 2.
Conjecture 3 was proved in Lean on upstream main by @cj-55m (statement in pull request 23297,
proof in pull request 30858, both 2026-11-28; a shorter proof by @eltociear in pull request
46692). That proof contains, as its lemma `key`, the block formula
A(n, T(g) + r) = S(n+g, g) + r S(n+g, g+1), which is the lemma `master` of the proof file here.
A complete written argument for all three conjectures through the same block formula is in
issue 25043 of the public repository the-omega-institute/trureturing (ElonSG, 2026-11-01),
which says itself that no Lean proof was attempted. I could not open that issue or the
comments on the upstream pull requests from here; another session of this project read them
for me and found no Lean proof of conjecture 1 or 2 anywhere. The same issue reads
conjecture 1 as here (k > 0, all n ≥ 0, over the rationals, with 1^(-1) = 1 at n = 0, k = 1)
and notes that the fourth line fails as printed.
The site's review of the earlier edition says that conjectures 1 and 2 are not stated there
and do not follow trivially. The Lean proof here was written without the upstream proof file
of conjecture 3; all three parts come from the block formula: for `k` in position `r` of the
block with `f(k) = F`, `A(n, k)` is the complete homogeneous symmetric polynomial of degree
`n` in the numbers `1, ..., F` with `F - r` left out.

Earlier edition: statements/oeis-a395726.lean (statement submitted by @cj-55m) states
conjecture 3 only; the site flagged it because announcing the entry as solved would overstate
it, conjectures 1 and 2 being left out.
-/

namespace OMA.S_oeis_a395726_c2

/-- A002024 (`k` appears `k` times), for `k ≥ 1`: `(sqrtint(8*k-7)+1)\2`. -/
def f (k : ℕ) : ℕ := (Nat.sqrt (8 * k - 7) + 1) / 2

/-- A002260 (the triangle 1; 1, 2; 1, 2, 3; ...), for `k ≥ 1`: the position of `k` in its
block. -/
def t (k : ℕ) : ℕ := k - f k * (f k - 1) / 2

/-- The array A395726: `A(0, k) = 1`, `A(n, 0) = 0^n`, and
`A(n, k) = A(n, k - f(k)) + f(k) * A(n-1, k)` for `n, k ≥ 1`. -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 => A (n + 1) (k + 1 - f (k + 1)) + f (k + 1) * A n (k + 1)
termination_by n k => (n, k)
decreasing_by
  · apply Prod.Lex.right
    have h : 1 ≤ Nat.sqrt (8 * (k + 1) - 7) := Nat.le_sqrt.mpr (by omega)
    have h2 : 1 ≤ f (k + 1) := by
      unfold f
      omega
    omega
  · apply Prod.Lex.left
    omega

/-- Conjectures 1, 2 and 3 of A395726. -/
theorem main :
    (∀ n k : ℕ, 0 < k →
      (A n k : ℚ) = (∑ j ∈ Finset.Icc 1 (f k),
        ((f k - 1).choose (j - 1) : ℚ) * ((f k : ℚ) - (t k : ℚ) - (j : ℚ)) *
          (j : ℚ) ^ (n + f k - 2) * (-1) ^ (f k + j + 1)) / ((f k - 1).factorial : ℚ)) ∧
    (∀ k : ℕ,
      PowerSeries.mk (fun n => (A n k : ℚ)) *
        ∏ j ∈ Finset.range (f (k + 1)),
          (1 - PowerSeries.C ((j : ℚ) + if t (k + 1) > f (k + 1) - j then 1 else 0) *
            PowerSeries.X) = 1) ∧
    (∀ n k : ℕ, 0 < n →
      A n k = ∑ j ∈ Finset.Icc 1 k, Nat.stirlingSecond (n + f j - 1) (f j)) := by
  sorry

end OMA.S_oeis_a395726_c2
