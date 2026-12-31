-- corrects: oeis-a108946
import Mathlib

/-!
# A108946: Creighton Dement's four identities

Source: https://oeis.org/A108946, with https://oeis.org/A076139 and https://oeis.org/A011943
(OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition on
main, unchanged.

A108946 (offset 0), g.f. "(x^2+x+1)/((1-x)*(x+1)*(x^2+4*x+1))", data 1, -3, 13, -48, 181, ...
Formula section of the entry: "Define c(n) = a(n) - 4*a(n+1) - a(n+2) and d(n) = -a(n) -
4*a(n+1) - a(n+2); Conjectures: I: c(2n) = 24*A076139(n); [...] II: c(2n+1) = -A011943(n+1);
[...] III: d(2n) = -2; IV: d(2n+1) = -1".

Formalization notes.
* The three sequences are the coefficients of the generating functions printed in their
  entries: A108946 as above, A076139 (offset 0: 0, 1, 15, 210, ...) with g.f.
  `x/((1-x)*(1-14*x+x^2))`, and A011943 (offset 1: 1, 7, 97, 1351, ...) with g.f.
  `(1-7*x)/(1-14*x+x^2)` for its terms from the first one on, so that
  `deviation n = A011943(n)` for `n ≥ 1`.
* The identities are stated for every `n ≥ 0`.

What changed. Identity II now has `A011943(n+2)` where the former edition, following the
printed line, had `A011943(n+1)`. With the present offset 1 of A011943 the printed index is
off by one: `c(1) = a(1) - 4*a(2) - a(3) = -3 - 52 + 48 = -7 = -A011943(2)`, while
`A011943(1) = 1`, and `c(3) = -97 = -A011943(3)`. The former edition was refuted at `n = 0`
of identity II for this reason only. The shifted form is the corrected form named by the
project's review of the former edition; identities I, III and IV are unchanged.
-/

namespace OMA.S_oeis_a108946_c2

open PowerSeries

noncomputable def signedSeries : PowerSeries ℚ :=
  (X^2+X+1)*((1-X)*(X+1)*(X^2+4*X+1))⁻¹

noncomputable def triangularSeries : PowerSeries ℚ :=
  X*((1-X)*(1-14*X+X^2))⁻¹

noncomputable def deviationSeries : PowerSeries ℚ :=
  (1-7*X)*(1-14*X+X^2)⁻¹

noncomputable def a (n : ℕ) := coeff n signedSeries
noncomputable def triangular (n : ℕ) := coeff n triangularSeries
noncomputable def deviation (n : ℕ) := coeff (n-1) deviationSeries
noncomputable def c (n : ℕ) := a n-4*a (n+1)-a (n+2)
noncomputable def d (n : ℕ) := -a n-4*a (n+1)-a (n+2)

theorem main : ∀ n : ℕ,
    c (2*n)=24*triangular n ∧ c (2*n+1)= -deviation (n+2) ∧
    d (2*n)= -2 ∧ d (2*n+1)= -1 := by
  sorry

end OMA.S_oeis_a108946_c2
