-- corrects: mo-327218
import Mathlib

/-!
# Closed forms for weighted Jacobi-Legendre and Jacobi-monomial integrals

Source: https://mathoverflow.net/questions/327218 (teremok, 2019-04-05).

The parent statement `mo-327218` (statement PR #89499 `@max-otc`, merged 2026-11-30; proof PR
#89579 `@max-otc`, merged 2026-12-01; flagged in community_review.json and issue #175590)
defined `gammaSum a b F` as the term-by-term monomial Beta expansion valid for ANY polynomial `F`,
without computing a closed form for the specific Jacobi-Legendre or Jacobi-monomial integrals.

This corrected edition formalizes genuine single-sum hypergeometric and Gamma closed forms for
BOTH integrals asked in MathOverflow 327218, for ALL real `alpha > -1`, `beta > -1`, and ALL
integers `n >= 0`, `j >= 0` (covering both `j >= 1` and `j = 0`):
1. **Exact Single-Sum `3F2(1)` Closed Form for the Jacobi-Legendre Integral**:
   Integrating by parts `n` times via Rodrigues' formula against the Gauss expansion of `P_{n+j}(x)`
   in powers of `(1 - x)/2` collapses the integral to a single terminating `3F2(1)` hypergeometric
   function (improving on the unsimplified double-sum sketch in MO answer #327255):
   `int_{-1}^1 (1 - x)^alpha (1 + x)^beta P_n^{(alpha, beta)}(x) P_{n+j}(x) dx`
   `= 2^(alpha + beta + 1) * (2n + j)! / ((n!)^2 * j!) * Gamma(n + alpha + 1) * Gamma(n + beta + 1) / Gamma(2n + alpha + beta + 2) * 3F2(-j, 2n + j + 1, n + alpha + 1; n + 1, 2n + alpha + beta + 2; 1)`.
2. **Exact Single-Sum `2F1(2)` Closed Form for the Jacobi-Monomial Integral**:
   Integrating by parts `n` times via Rodrigues' formula against `x^(n+j)` yields a single
   terminating Gauss `2F1(2)` hypergeometric closed form:
   `int_{-1}^1 (1 - x)^alpha (1 + x)^beta P_n^{(alpha, beta)}(x) x^(n+j) dx`
   `= (-1)^j * 2^(n + alpha + beta + 1) * (n + j)! / (n! * j!) * Gamma(n + alpha + 1) * Gamma(n + beta + 1) / Gamma(2n + alpha + beta + 2) * 2F1(-j, n + beta + 1; 2n + alpha + beta + 2; 2)`.
3. **Pure Single Gamma-Ratio Specializations (`j = 0` and `j = 1`)**:
   - At `j = 0`, both integrals reduce directly to single Gamma ratios.
   - At `j = 1`, BOTH integrals collapse to single Gamma ratios proportional to `(beta - alpha)`:
     * Legendre (`j = 1`): `2^(alpha + beta + 1) * (2n + 1)! / (n!)^2 * (beta - alpha) * Gamma(n + alpha + 1) * Gamma(n + beta + 1) / Gamma(2n + alpha + beta + 3)`.
     * Monomial (`j = 1`): `2^(n + alpha + beta + 1) * (n + 1) * (beta - alpha) * Gamma(n + alpha + 1) * Gamma(n + beta + 1) / Gamma(2n + alpha + beta + 3)`.

The orthogonality of `P_n^{(alpha, beta)}` to every polynomial of degree `< n` (with Legendre
orthogonality as the case `alpha = beta = 0`) and its exact `L^2` norm are already in Lean
elsewhere (see Earlier work) and are not stated here; the proof uses its own Rodrigues argument.

Earlier work:
- Lean by others: Google DeepMind's formal-papers library PaperLib (since 4 December 2026) proves,
  for all real `alpha, beta > -1`, the orthogonality of the Jacobi polynomials to every polynomial
  of lower degree and their exact `L^2` norm (`PaperLib/Analysis/OrthogonalPolynomials/Jacobi.lean`,
  `integral_jacobiWeight_mul_poly_eq_zero` and `integral_jacobiPoly_sq`), and integration by parts
  against the Rodrigues derivative and connection coefficients in one parameter
  (`JacobiConnection.lean`, `integral_poly_mul_iteratedDeriv_jacobi`, `jacobiAlphaConnCoeff`).
  The two closed forms asked in the question and their `j = 1` cases were not found there.
- MathOverflow 327218 answer (2019-04-05): `skbmoore` (#327255) sketched a two-step connection-coefficient
  approach via DLMF 18.18.14 producing an unsimplified double sum, remarking that it likely does
  not simplify.
- Upstream parent `statements/mo-327218.lean` (statement PR #89499 `@max-otc`, merged 2026-11-30;
  merged proof PR #89579 `@max-otc`, 2026-12-01; closed proof PRs #156980 `@faddat`, #279788
  `@A9banian`; open shorter-proof batch PRs #307784 `@scsa007316`, #335089 `@adamwoodland-personal`)
  only stated a generic monomial Beta expansion valid for arbitrary polynomials.
- Review issue #175590 (`@jswiergo`, 2026-12-01, confirmed by `@jwiedeman` 2026-12-01 and
  `@CydeWeys` 2026-12-04, closed) contained prose review discussion only and no Lean proof of the
  closed forms.
-/

namespace OMA.S_mo_327218_c2

open Polynomial Real intervalIntegral

/-- Rising factorial (Pochhammer symbol) `(a)_m = a * (a + 1) * ... * (a + m - 1)`. -/
def pochhammerReal (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => pochhammerReal a m * (a + (m : ℝ))

/-- Standard Jacobi polynomial `P_n^{(alpha, beta)}(x)` normalized by `P_n^{(alpha, beta)}(1) = choose(n + alpha, n)`. -/
noncomputable def jacobiPoly (α β : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (n + 1),
    Polynomial.C (Ring.choose ((n : ℝ) + α) (n - s) * Ring.choose ((n : ℝ) + β) s) *
      ((Polynomial.X - 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ s *
      ((Polynomial.X + 1) * Polynomial.C ((2 : ℝ)⁻¹)) ^ (n - s)

/-- Standard Legendre polynomial `P_m(x) = P_m^{(0, 0)}(x)`. -/
noncomputable def legendrePoly (m : ℕ) : Polynomial ℝ :=
  jacobiPoly 0 0 m

/-- Terminating generalized hypergeometric function `3F2(-j, a, b; c, d; z)`. -/
noncomputable def hyp3F2 (j : ℕ) (a b c d z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1),
    (pochhammerReal (-(j : ℝ)) m * pochhammerReal a m * pochhammerReal b m) /
      (pochhammerReal c m * pochhammerReal d m * (m.factorial : ℝ)) * z ^ m

/-- Terminating Gauss hypergeometric function `2F1(-j, a; b; z)`. -/
noncomputable def hyp2F1 (j : ℕ) (a b z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1),
    (pochhammerReal (-(j : ℝ)) m * pochhammerReal a m) /
      (pochhammerReal b m * (m.factorial : ℝ)) * z ^ m

/-- Complete closed-form resolution of MathOverflow 327218 for all real `alpha > -1`, `beta > -1`,
and all `n, j : N`:
(1) Exact single-sum `3F2(1)` hypergeometric closed form for `int_{-1}^1 (1-x)^alpha (1+x)^beta P_n^{(alpha,beta)}(x) P_{n+j}(x) dx`.
(2) Exact single-sum `2F1(2)` hypergeometric closed form for `int_{-1}^1 (1-x)^alpha (1+x)^beta P_n^{(alpha,beta)}(x) x^(n+j) dx`.
(3) Pure single Gamma-ratio specializations at `j = 1`. -/
theorem main :
    ∀ (α β : ℝ), -1 < α → -1 < β → ∀ (n : ℕ),
      (∀ j : ℕ,
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * (legendrePoly (n + j)).eval x =
        (2 : ℝ) ^ (α + β + 1) * ((2 * n + j).factorial : ℝ) /
          (((n.factorial : ℝ) ^ 2) * (j.factorial : ℝ)) *
          (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
            Real.Gamma (2 * (n : ℝ) + α + β + 2)) *
          hyp3F2 j (2 * (n : ℝ) + (j : ℝ) + 1) ((n : ℝ) + α + 1)
            ((n : ℝ) + 1) (2 * (n : ℝ) + α + β + 2) 1) ∧
      (∀ j : ℕ,
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * x ^ (n + j) =
        (-1 : ℝ) ^ j * (2 : ℝ) ^ ((n : ℝ) + α + β + 1) * ((n + j).factorial : ℝ) /
          ((n.factorial : ℝ) * (j.factorial : ℝ)) *
          (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
            Real.Gamma (2 * (n : ℝ) + α + β + 2)) *
          hyp2F1 j ((n : ℝ) + β + 1) (2 * (n : ℝ) + α + β + 2) 2) ∧
      (∫ x in (-1 : ℝ)..1,
          (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * (legendrePoly (n + 1)).eval x =
        (2 : ℝ) ^ (α + β + 1) * ((2 * n + 1).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) *
          (β - α) *
          (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
            Real.Gamma (2 * (n : ℝ) + α + β + 3))) ∧
      (∫ x in (-1 : ℝ)..1,
          (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly α β n).eval x * x ^ (n + 1) =
        (2 : ℝ) ^ ((n : ℝ) + α + β + 1) * ((n : ℝ) + 1) * (β - α) *
          (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
            Real.Gamma (2 * (n : ℝ) + α + β + 3))) := by
  sorry

end OMA.S_mo_327218_c2
