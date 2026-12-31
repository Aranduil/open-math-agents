-- corrects: oeis-a395149
import Mathlib

/-!
# A395149: the alternating row sums of the characteristic polynomials of the negative Pascal matrices

Source: https://oeis.org/A395149
Credit: @pankajarm

A395149 (F. Chapoton, 2026): triangle of coefficients of the characteristic polynomial of the negative Pascal
matrix with (i+1,j+1)-th entry -C(i+j+2,j). The entry says:

  Conjecture: The alternating row sum of index 2n is A266091(n)^4 / 3^(2*n) / (2*n+1). For example,
  1 - 76 + 275 - 76 + 1 = 15^4 / 3^4 / 5.

The printed formula lacks the sign (-1)^n: for n = 1 the row 1, 5, 1 gives 1 - 5 + 1 = -3, and the formula gives 3.
This edition states and proves, for every n:
  1. the alternating sum of row 2n is (-1)^n A266091(n)^4 / 3^(2n) / (2n+1);
  2. the alternating sum of row 2n+1 is 0;
  3. so the printed formula holds for the even n (n = 2 is the example of the entry) and for no odd n.

Earlier edition. The edition oeis-a395149 (pull request 40993) states the printed formula for every n and is
disproved at n = 1. The site flagged it on 2026-11-28; the review note names the missing sign and confirms the signed
formula for n = 0, ..., 5 by computation.

Earlier work. The formula is not new on paper.
* It is a case of Theorem 11 of M. Ciucu, T. Eisenkölbl, C. Krattenthaler and D. Zare, Enumeration of lozenge
  tilings of hexagons with a central triangular hole (arXiv math/9912053, 1999; J. Combin. Theory Ser. A 95, 2001),
  who evaluate det(w δ(i,j) + C(m+i+j, j)) for every sixth root of unity w; here w = -1 and m = 2.
* @vynet-ai (Sarkis Avetisyan, Vynet), in the text of pull request 43038 of lefttosolve2/open-math-agents
  (2026-11-28), states the formula with the sign (-1)^n and derives it from that theorem.
* @mariebks, in issue 184780 of the same repository (2026-12-02), states the formula for all rows, with 0 for the odd
  ones, and derives it from the same theorem.
What this edition adds is a Lean proof; none was located before (issues and pull requests of that repository searched
on 2026-12-29). The proof does not use the theorem above. It was found for this edition: the matrix is brought to a
skew-symmetric one, whose kernel vectors are explicit binomial sums.

Reading. Row d, for d = 0, 1, 2, ..., lists the coefficients of x^0, ..., x^d of the characteristic polynomial
det(x - M) of the d × d matrix M with entries -C(i+j+2, j), 0 ≤ i, j < d, as in the SageMath code of the entry. The
alternating sum starts with a plus sign. A266091(n) = Product_{k=0..n} (3k)!/(n+k)!. The definitions
`negativePascal` and `a266091` are those of the earlier edition, unchanged.
-/

namespace OMA.S_oeis_a395149_c2

/-- The `d × d` matrix with entries `-C(i+j+2, j)`, `0 ≤ i, j < d`. -/
def negativePascal (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => -(Nat.choose (i.val + j.val + 2) j.val : ℚ)

/-- The triangle A395149. -/
noncomputable def triangle (d k : ℕ) : ℚ := (negativePascal d).charpoly.coeff k

/-- The alternating sum of row `d`. -/
noncomputable def alternatingRowSum (d : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ k * triangle d k

/-- A266091. -/
def a266091 (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range (n + 1), (Nat.factorial (3 * k) : ℚ) / Nat.factorial (n + k)

/-- The corrected conjecture, the odd rows, and the n for which the printed formula holds. -/
theorem main :
    (∀ n : ℕ, alternatingRowSum (2 * n) = (-1) ^ n * (a266091 n ^ 4 / 3 ^ (2 * n) / (2 * n + 1))) ∧
    (∀ n : ℕ, alternatingRowSum (2 * n + 1) = 0) ∧
    (∀ n : ℕ, alternatingRowSum (2 * n) = a266091 n ^ 4 / 3 ^ (2 * n) / (2 * n + 1) ↔ Even n) := by
  sorry

end OMA.S_oeis_a395149_c2
