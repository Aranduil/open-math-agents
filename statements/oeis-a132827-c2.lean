-- corrects: oeis-a132827
import Mathlib

/-!
# A132827 is the dispersion of floor(n*phi + n + 1)

Source: https://oeis.org/A132827
Credit: corrected version by @pankajarm (former edition by @max-otc).

**The entry.** Kenneth J Ramsey (Sep 03 2007) gives a table A(i,j), read by antidiagonals as
1; 3, 2; 8, 6, 4; ..., with the formula A(i,j) = (b(i)+1)*F(2j) + (i-b(i))*F(2j+1), F the Fibonacci
numbers and b the Hofstadter G-sequence A005206, and remarks that each positive integer has a unique
position in the table. Conjecture (Clark Kimberling, Jun 03 2011): the array A132827 is the
dispersion of the sequence f given by f(n) = floor(n*x+n+1), where x = (golden ratio).

**The slip in the formula.** With A005206 for b the formula does not give the table of the entry:
row i = 4 (the fifth) would start 6, 17 where the table has 7, 19. The table of the entry fits
b(i) = i - floor(i/x), which agrees with A005206 at i = 0, 1, 2, 3 and has b(4) = 2 where A005206
has 3. The formula is stated here with this b; part 1 of the theorem says that it then gives all 36
terms listed in the entry. The entry also describes the table by insertion points into the sequence
A132828: n stands in column j if F(2j) - 1 smaller numbers precede n there. With the list of 255
terms given in A132828 this rule puts each n ≤ 255 into the same column as the table stated here
(checked by a short program, not part of the theorem).

**What is stated.** With rows i = 0, 1, 2, ... and columns j = 1, 2, 3, ... as in the entry:
1. the table read by antidiagonals starts with the 36 terms of the entry;
2. it is the dispersion of f: row i starts with the i-th (counted from 0) positive integer that is
   not of the form f(n), n ≥ 1, and each entry is followed in its row by its value under f; this is
   said for the array and for its reading by antidiagonals;
3. each positive integer has exactly one position in the table.

**What changed.** The former edition took b to be A005206, as the formula line says, and is refuted
by its merged disproof at the fifth row, which concerns the formula line and not the table. The
definitions of `f`, `start`, `T` and of the antidiagonal reading `a` are those of the former edition.

**Earlier work.** @jswiergo pointed out in the review reports 110828 and 115216 (November 2026) that
the formula line does not reproduce the data and that the data equal the dispersion of f on all
listed terms. The proof uses the theorem of Rayleigh and Beatty on complementary sequences, which
Mathlib has.
-/

namespace OMA.S_oeis_a132827_c2

/-- b(i) = i - floor(i/phi), phi the golden ratio. -/
noncomputable def b (i : ℕ) : ℕ := i - ⌊(i : ℝ) / ((1 + Real.sqrt 5) / 2)⌋₊

/-- The table A(i,j) = (b(i)+1) F(2j) + (i-b(i)) F(2j+1), i ≥ 0, j ≥ 1. -/
noncomputable def A (i j : ℕ) : ℕ :=
  (b i + 1) * Nat.fib (2 * j) + (i - b i) * Nat.fib (2 * j + 1)

/-- A132827: the table read by antidiagonals, offset 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  let d := (Nat.sqrt (8 * n + 1) - 1) / 2
  let k := n - d * (d + 1) / 2
  A k (d - k + 1)

/-- f(n) = floor(n*phi + n + 1). -/
noncomputable def f (n : ℕ) : ℕ := ⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2) + n + 1⌋₊

/-- Start of row i of the dispersion: the i-th positive integer not of the form f(n), n ≥ 1. -/
noncomputable def start (i : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) i

/-- Entry of the dispersion of f in row i, column j (both counted from 0). -/
noncomputable def T (i j : ℕ) : ℕ := f^[j] (start i)

theorem main :
    (List.range 36).map a =
      [1, 3, 2, 8, 6, 4, 21, 16, 11, 5, 55, 42, 29, 14, 7, 144, 110, 76, 37, 19, 9,
        377, 288, 199, 97, 50, 24, 10, 987, 754, 521, 254, 131, 63, 27, 12] ∧
    (∀ i j : ℕ, A i (j + 1) = T i j) ∧
    (∀ i j : ℕ, a ((i + j) * (i + j + 1) / 2 + i) = T i j) ∧
    (∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, A p.1 (p.2 + 1) = m) := by
  sorry

end OMA.S_oeis_a132827_c2
