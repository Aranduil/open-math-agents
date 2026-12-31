-- corrects: oeis-a003477
import Mathlib

/-!
# OEIS A003477: Bos's formula, with the sum running down to a(0)

Source: https://oeis.org/A003477 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition.

A003477 (offset 0): "Expansion of 1/((1-2x)(1+x^2)(1-x-2x^3))";
data 1, 3, 6, 14, 33, 71, 150, 318, 665, 1375, ...
Formula section (Arie Bos, Nov 29 2019):
"Conjecture: a(n) = A077854(n) + 2*(a(n-3) + a(n-4) + ... + a(1))."
A077854 (offset 0) is the expansion of 1/((1-x)(1-2x)(1+x^2)): 1, 3, 6, 12, 25, 51, 102, ...

Formalization notes.
* `a n` and `b n` are the coefficients of x^n of the two rational functions; each series is the
  inverse of its denominator (a power series with constant term 1).
* The sum a(n-3) + ... + a(0) is `∑ j ∈ range (n - 2), a j`.
* The identity is stated for every n >= 3, the range in which a(n-3) exists.

What changed. The former edition stopped the sum at a(1), as printed, for n >= 4. That form is
false: it is too small by 2 = 2 * a(0) at every n >= 3 (at n = 4: 33 against 25 + 2 * 3 = 31).
The project's review of the former edition names the form with the sum running down to a(0),
which holds identically; this edition states it. Checks against the data:
a(3) = 14 = 12 + 2 * 1, a(4) = 33 = 25 + 2 * (1 + 3), a(5) = 71 = 51 + 2 * (1 + 3 + 6).
-/

namespace OMA.S_oeis_a003477_c2

open PowerSeries Finset
open scoped PowerSeries

private noncomputable def common : ℤ⟦X⟧ := (1 - C 2 * X) * (1 + X ^ 2)
private noncomputable def firstFactor : ℤ⟦X⟧ := 1 - X - C 2 * X ^ 3
private noncomputable def secondFactor : ℤ⟦X⟧ := 1 - X

private noncomputable def firstSeries : ℤ⟦X⟧ := invOfUnit (common * firstFactor) 1
private noncomputable def secondSeries : ℤ⟦X⟧ := invOfUnit (common * secondFactor) 1

noncomputable def a (n : ℕ) : ℤ := coeff n firstSeries

noncomputable def b (n : ℕ) : ℤ := coeff n secondSeries

theorem main : ∀ n : ℕ, 3 ≤ n →
    a n = b n + 2 * (∑ j ∈ range (n - 2), a j) := by
  sorry

end OMA.S_oeis_a003477_c2
