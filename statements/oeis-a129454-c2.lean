-- corrects: oeis-a129454
import Mathlib

/-!
# A129454: the prime factorization of the triple gcd product

Source: https://oeis.org/A129454 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@Iraeeee.

A129454 (offset 0): "a(n) = Product{i=1..n-1} Product{j=1..n-1} Product{k=1..n-1} gcd(i,j,k)."
Data: 1, 1, 1, 2, 6, 1536, 7680, 8806025134080, ...

Comment in the entry, with ordp(m,p) the exponent of the prime p in m: "we conjecture that
the prime factorization of a(n) is given by ordp(a(n),p)=(floor(n/p))^3 + (floor(n/p^2))^3 +
(floor(n/p^3))^3 + ...".

Formalization notes.
* `table 3 m` is the product of `gcd(i,j,k)` over `1 ≤ i, j, k ≤ m`, so `a(n + 1) = table 3 n`
  for every `n ≥ 0` (`table 3 0 = 1` is the empty product, `a(1) = 1`).
* The exponent of `p` is `Nat.factorization`.
* The series is cut at `i ≤ n`; the terms with `i > n` are zero, since then `p^i > n`.

What changed. The former edition read the comment with the index of the entry, as
`ordp(a(n), p) = Sum floor(n/p^i)^3` with `a(n)` the product over `1..n-1`. That fails at the
listed terms: `a(4) = 6` has `ordp(6, 2) = 1`, while `floor(4/2)^3 + floor(4/4)^3 = 9`; it was
refuted at `n = 2`, `p = 2`. The sum of the comment is the exponent of `p` in the product over
`1..n`, which is `a(n + 1)`: for instance `9` is the exponent of `2` in `a(5) = 1536 = 2^9 * 3`.
This edition states the comment with that index, `ordp(a(n+1), p) = Sum_{i ≥ 1} floor(n/p^i)^3`
for every `n ≥ 0`, the corrected form named by the project's review of the former edition.
-/

namespace OMA.S_oeis_a129454_c2

/-- Each coordinate encodes one of the integers 1,...,n. -/
def tupleGCD {r n : ℕ} (v : Fin r → Fin n) : ℕ :=
  Finset.univ.gcd (fun i => (v i).val+1)

/-- The product of `gcd(v_1, ..., v_r)` over all `r`-tuples of integers in `1, ..., n`. -/
def table (r n : ℕ) : ℕ := ∏ v : Fin r → Fin n, tupleGCD v

/-- The exponent of the prime `p` in `a(n+1) = table 3 n` is `Sum_{i ≥ 1} floor(n/p^i)^3`. -/
theorem main : ∀ n p : ℕ, p.Prime →
    (table 3 n).factorization p = ∑ i ∈ Finset.Ico 1 (n+1), (n/p^i)^3 := by
  sorry

end OMA.S_oeis_a129454_c2
