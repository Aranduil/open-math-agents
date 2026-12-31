-- corrects: oeis-a074355
import Mathlib

/-!
# OEIS A074355: Stephan's generating function, with the denominator (1 - x - 3x^2)^2

Source: https://oeis.org/A074355 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition.

A074355 (offset 0): "Coefficient of q^1 in nu(n), where nu(0)=1, nu(1)=b and, for n>=2,
nu(n)=b*nu(n-1)+lambda*(1+q+q^2+...+q^(n-2))*nu(n-2) with (b,lambda)=(1,3)";
data 0, 0, 0, 3, 15, 45, 147, 402, 1134, 2991, 7917, ...
Formula section (Ralf Stephan, May 09 2004), as the former edition quoted it:
"G.f.: (9x^4+3x^3)/(1-3x-3x^2)^2 (conjectured)". The entry now prints the denominator
(1-x-3x^2)^2 and marks the line as corrected (Dec 01 2026).

Formalization notes.
* `nu b lam n` is a polynomial in q over the integers, with q = `Polynomial.X`; for `n + 2`
  the factor 1 + q + ... + q^n is `∑ i ∈ Finset.range (n + 1), q ^ i`.
* `a n` is the coefficient of q^1 of `nu 1 3 n`.
* The generating function A = Sum_{n >= 0} a(n) x^n is a formal power series over the integers,
  and the identity is stated with the denominator cleared; the denominator has constant term 1.

What changed. The former edition stated the line with the denominator (1 - 3x - 3x^2)^2, which
is false at the coefficient of x^4 (27 against a(4) = 15). With b = 1 the denominator is
(1 - x - 3x^2)^2 (the coefficient of q^0 is A006130, with generating function 1/(1 - x - 3x^2)).
This is the form named by the project's review of the former edition, and it reproduces the
data: (3x^3 + 9x^4)/(1 - x - 3x^2)^2 = 3x^3 + 15x^4 + 45x^5 + 147x^6 + 402x^7 + ...
-/

namespace OMA.S_oeis_a074355_c2

/-- `nu(0) = 1`, `nu(1) = b`, `nu(n) = b*nu(n-1) + lambda*(1+q+...+q^(n-2))*nu(n-2)`. -/
noncomputable def nu (b lam : ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.C b
  | n + 2 => Polynomial.C b * nu b lam (n + 1) +
      Polynomial.C lam * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * nu b lam n

/-- `a(n)` is the coefficient of `q^1` in `nu(n)` for `(b, lambda) = (1, 3)`. -/
noncomputable def a (n : ℕ) : ℤ := (nu 1 3 n).coeff 1

/-- Stephan's g.f. `(9x^4+3x^3)/(1-x-3x^2)^2`, with the denominator cleared. -/
theorem main :
    PowerSeries.mk a * (1 - (PowerSeries.X : PowerSeries ℤ) - 3 * PowerSeries.X ^ 2) ^ 2 =
      9 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3 := by
  sorry

end OMA.S_oeis_a074355_c2
