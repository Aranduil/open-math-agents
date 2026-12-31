-- corrects: mo-208743
import Mathlib

/-!
# Evaluation and Weyl–de Bruijn reduction of a multiple hyperbolic-sine Gaussian integral

Source: https://mathoverflow.net/questions/208743
Formalization: original parent statement (`n = 1` case) by @Genbox (Codex).

The question asks to compute (and interpret via matrix theory or another field) the integral
`I_N = ∫_{0 ≤ r_N ≤ ... ≤ r_1} exp(-(r_1² + ... + r_N²)) * ∏_{1 ≤ i < j ≤ N} sinh(r_i - r_j) dr`
for fixed `N ≥ 1`.

The parent statement formalized only `N = 1` (the half-Gaussian integral `√π / 2`).
This corrected edition states:
1. `I 1 = √π / 2` (and the parent 1D integral verbatim).
2. The exact closed form for `N = 2`:
   `I 2 = (π * √e / 4) * (erf (1 / √2) - erf (1 / 2))`,
   where `erf x = (2 / √π) * ∫_0^x exp(-t²) dt`.
3. For every `N ≥ 1`, the exact Weyl–Vandermonde determinant representation:
   `2^(N(N-1)/2) * I N = ∫_{0 ≤ r_N ≤ ... ≤ r_1} det(exp((N - 1 - 2i) * r_j - r_j²))_{i,j} dr`.
4. The exact de Bruijn Pfaffian evaluation for `N = 3`:
   `8 * I 3 = singleInt 2 * pairSkew 0 (-2) - singleInt 0 * pairSkew 2 (-2) + singleInt (-2) * pairSkew 2 0`,
   together with `singleInt a = (√π / 2) * exp(a² / 4) * (1 + erf (a / 2))` for all `a : ℝ`.

Not covered: explicit elementary/error-function closed forms for `pairSkew a b` and `I_N` for
general `N ≥ 4` (though the Weyl–Vandermonde integral reduces every `I_N` to an `N`-th order
de Bruijn Pfaffian of `singleInt` and `pairSkew` entries).
-/

open MeasureTheory Set

namespace OMA.S_mo_208743_c2

/-- The ordered nonnegative orthant `{r : Fin N → ℝ | ∀ i, 0 ≤ r i ∧ Antitone r}`. -/
def simplex (N : ℕ) : Set (Fin N → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ Antitone r}

/-- The multiple integral `I_N` of MO 208743. -/
noncomputable def I (N : ℕ) : ℝ :=
  ∫ r in simplex N,
    Real.exp (-(∑ i : Fin N, (r i) ^ 2)) *
      ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Real.sinh (r i - r j)

/-- The error function `erf(x) = (2 / √π) ∫₀ˣ exp(-t²) dt`. -/
noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

/-- The shifted half-line Gaussian integral `∫₀^∞ exp(a x - x²) dx`. -/
noncomputable def singleInt (a : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (a * x - x ^ 2)

/-- The skew-symmetric pair integral `∫_{0 ≤ y ≤ x} (e^{ax-x²+by-y²} - e^{bx-x²+ay-y²}) dx dy`. -/
noncomputable def pairSkew (a b : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1},
    Real.exp (a * p.1 - p.1 ^ 2 + b * p.2 - p.2 ^ 2) -
    Real.exp (b * p.1 - p.1 ^ 2 + a * p.2 - p.2 ^ 2)

theorem main :
    (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2))) = Real.sqrt Real.pi / 2 ∧
    I 1 = Real.sqrt Real.pi / 2 ∧
    I 2 = Real.pi * Real.sqrt (Real.exp 1) / 4 * (erf (1 / Real.sqrt 2) - erf (1 / 2)) ∧
    (∀ N : ℕ, 1 ≤ N →
      (2 : ℝ) ^ (N * (N - 1) / 2) * I N =
        ∫ r in simplex N,
          Matrix.det (fun i j : Fin N =>
            Real.exp ((((N : ℝ) - 1 - 2 * (i.val : ℝ)) * r j) - (r j) ^ 2))) ∧
    (∀ a : ℝ, singleInt a =
      Real.sqrt Real.pi / 2 * Real.exp (a ^ 2 / 4) * (1 + erf (a / 2))) ∧
    8 * I 3 =
      singleInt 2 * pairSkew 0 (-2) -
        singleInt 0 * pairSkew 2 (-2) +
        singleInt (-2) * pairSkew 2 0 := by
  sorry

end OMA.S_mo_208743_c2
