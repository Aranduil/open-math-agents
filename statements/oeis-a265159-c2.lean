-- corrects: oeis-a265159
import Mathlib

/-!
# A265159: Conjecture 2 and the row generating function, with the indices of the data

Source: https://oeis.org/A265159 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@ivillar.

A265159 (offset 1,1): rectangular array A read by upward antidiagonals, with
"A(n,k) = 5 + 9*A005836(2^(k - 1)*(2 n - 1)), n,k >= 1"; data (antidiagonals) 5, 32, 14, 86,
95, 41, 113, 257, 284, 122, ... (row 1 is 5, 14, 41, 122, ..., row 2 is 32, 95, 284, ...).
Conjectures recorded in the entry (L. Edson Jeffery, Dec 03 2015):
* "Conjecture 2: A(n,k) = (A055246(n)*3^k + 1)/2"
* "G.f. for row n (conjectured): f(n,x) = x*(A265100(n)-(A265100(n)+1)*x)/((1-x)*(1-3*x))."

Formalization notes.
* A005836 is the sequence of numbers whose base-3 representation contains no digit 2, in
  increasing order, with offset 1 (A005836(1) = 0): `A005836 n = Nat.nth P (n - 1)` for the
  predicate `P m := 2 ∉ Nat.digits 3 m`.
* A265100(n) = 9*A005836(n) + 5 is the definition of A265100, and A055246(n) is taken as
  1 + 6*A005836(n), the formula recorded in A055246.
* Conjecture 2 is stated without division, for all n, k >= 1.
* The g.f. of row n is the series with coefficients A(n,k) for k >= 1 and 0 at k = 0; the
  identity is stated after clearing the denominator (1-x)*(1-3*x), over ℤ, for all n >= 1.

What changed. The former edition asserted that both printed lines fail, which they do in the
first cell: A(1,1) = 5 while (A055246(1)*3 + 1)/2 = 2, and row 2 begins with 32 while
A265100(2) = 14. Both failures are index slips of the entry. This edition states the two lines
with the indices that the example table of the entry obeys, the corrected forms named by the
project's review of the former edition: the exponent `k + 1` in Conjecture 2
((1*9+1)/2 = 5, (1*27+1)/2 = 14, (7*9+1)/2 = 32, (19*9+1)/2 = 86), and `A265100(2n-1)`, which is
the first entry A(n,1) of row n, in the row generating function.
-/

namespace OMA.S_oeis_a265159_c2

open PowerSeries

/-- A005836 (offset 1): the `n`-th number whose base-3 representation contains no digit 2. -/
noncomputable def A005836 (n : ℕ) : ℕ := Nat.nth (fun m => 2 ∉ Nat.digits 3 m) (n - 1)

/-- A265100(n) = 9*A005836(n) + 5. -/
noncomputable def A265100 (n : ℕ) : ℕ := 9 * A005836 n + 5

/-- A055246(n) = 1 + 6*A005836(n). -/
noncomputable def A055246 (n : ℕ) : ℕ := 1 + 6 * A005836 n

/-- The array A265159: A(n,k) = 5 + 9*A005836(2^(k-1)*(2n-1)) for n, k >= 1. -/
noncomputable def A (n k : ℕ) : ℕ := 5 + 9 * A005836 (2 ^ (k - 1) * (2 * n - 1))

/-- Conjecture 2 with the exponent `k + 1`, and the row generating function with
`A265100(2n-1)`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → 2 * A n k = A055246 n * 3 ^ (k + 1) + 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      (1 - X) * (1 - 3 * X) * PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A n k : ℤ)) =
        X * (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) -
          (((A265100 (2 * n - 1) : ℤ) : ℤ⟦X⟧) + 1) * X)) := by
  sorry

end OMA.S_oeis_a265159_c2
