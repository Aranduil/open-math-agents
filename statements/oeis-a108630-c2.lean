-- corrects: oeis-a108630
import Mathlib

/-!
# OEIS A108630: Mathar's recurrence, with the index shift of the entry

Source: https://oeis.org/A108630 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition.

A108630 (offset 1): "Expansion of g.f.: (1+x-sqrt(1-2*x-7*x^2-8*x^3-4*x^4))/(2*(1+x+x^2))";
data 1, 1, 2, 6, 17, 54, 178, 606, 2116, 7533, 27242, ...
Formula section (R. J. Mathar, Sep 27 2014): "Conjecture: D-finite with recurrence
(n-1)*a(n) = (n-4)*a(n-1) +8*(n-4)*a(n-2) +(17*n-77)*a(n-3) +(19*n-100)*a(n-4)
+12*(n-6)*a(n-5) +4*(n-7)*a(n-6)."

Formalization notes.
* `a n` is the coefficient of x^n of the generating function of the entry's name, over the
  rationals. The square root is the power series with constant term 1: the binomial series
  (1 + X)^(1/2) composed with R - 1, where R = 1 - 2x - 7x^2 - 8x^3 - 4x^4.
* The constant coefficient of the generating function is 0 and the coefficient of x^1 is 1,
  so `a` carries the entry's offset 1: a(1), a(2), ... = 1, 1, 2, 6, 17, 54, 178, ...
* The recurrence is stated for every n >= 7. At n = 7 the last term is 4 * 0 * a(0), so the
  value a(0) = 0 in front of the offset plays no role.

What changed. The former edition copied the printed recurrence with the entry's own indexing,
which fails at every n = 7, ..., 49 (at n = 7 the left side is 6 * 178 = 1068 and the right
side is 1100). The printed recurrence is the true one with the index of every term shifted by
one: it holds when every a(n-j) is replaced by a(n-1-j). This edition states that form, the
one named by the project's review of the former edition; the coefficients are unchanged.
Check at n = 7: 6 * a(6) = 324 = 3 * 17 + 24 * 6 + 42 * 2 + 33 * 1 + 12 * 1 + 0.
-/

namespace OMA.S_oeis_a108630_c2
open PowerSeries
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1 + X - S) * (2 * (1 + X + X ^ 2) : PowerSeries ℚ)⁻¹)
theorem main : ∀ n : ℕ, 7 ≤ n →
    ((n : ℚ) - 1) * a (n - 1) = ((n : ℚ) - 4) * a (n - 2) + 8 * ((n : ℚ) - 4) * a (n - 3)
      + (17 * (n : ℚ) - 77) * a (n - 4) + (19 * (n : ℚ) - 100) * a (n - 5)
      + 12 * ((n : ℚ) - 6) * a (n - 6) + 4 * ((n : ℚ) - 7) * a (n - 7) := by
  sorry
end OMA.S_oeis_a108630_c2
