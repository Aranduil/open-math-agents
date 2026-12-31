-- corrects: mo-182628
import Mathlib

/-!
# Orthonormal polynomials for the weight ln(1/x) on (0, 1): exact moments, no Pearson equation, explicit low degrees, and the three-term recurrence with Hankel-determinant coefficients

Source: https://mathoverflow.net/questions/182628 (Twi, 2014-10-05).
Credit: @pankajarm

The problem text on Left to Solve, word for word:

> Let $(p_n)_{n\ge0}$ be the orthonormal polynomials on $(0,1)$ for the weight $\ln(1/x)$:
> $$\int_0^1p_n(x)p_m(x)\ln(1/x)\,dx=\delta_{mn}.$$
> Determine the coefficients of their three-term recurrence, and other properties of $p_n$; literature references are welcome.
>
> **Notes (from the source)**
> - The family does not seem to belong to the Askey scheme.

Everything below is stated for the true Lebesgue inner product
`logInner f g = int_0^1 f(x) g(x) ln(1/x) dx`.

**What is specific to this weight.**
1. *Moments.* For every `k : N`, `x^k ln(1/x)` is Lebesgue integrable on `(0, 1)` and its
   integral is `logMoment k = 1 / (k + 1)^2`. So the moment Hankel matrix `hankelMat n` is
   `(1 / (i + j + 1)^2)_{0 <= i, j < n}`.
2. *No Pearson equation.* No pair of polynomials `(sigma, tau)`, not both zero and of any
   degrees, satisfies the Pearson equation `(sigma w)' = tau w` on `(0, 1)` for
   `w(x) = ln(1/x)`. The weights of the classical families (Jacobi, Laguerre, Hermite, Bessel)
   satisfy such an equation, so this family is none of them. That is how far this goes toward the
   source's note on the Askey scheme: it says nothing about the families of the scheme whose
   weights satisfy a difference equation instead, and it does not rule out a closed form for the
   recurrence coefficients.
3. *Explicit low degrees.*
   `p_0 = 1`, `p_1 = (12 / sqrt 7) (X - 1/4)`,
   `p_2 = 180 sqrt(7 / 647) (X^2 - (5/7) X + 17/252)`,
   `a_0 = 1/4`, `b_0^2 = 7/144`, `a_1 = 13/28`, `b_1^2 = 647/11025`,
   `a_2 = 8795/18116`, `b_2^2 = 71180289/1172105200`.

**The three-term recurrence, with its coefficients as Hankel determinants of these moments.**
There is exactly one orthonormal sequence `(p_n)_{n >= 0}` with `deg p_n = n` and
`leadingCoeff p_n > 0`, and exactly one pair of sequences `a_n`, `b_n` with
`X p_0 = b_0 p_1 + a_0 p_0` and `X p_{n+1} = b_{n+1} p_{n+2} + a_{n+1} p_{n+1} + b_n p_n`; then
`b_n > 0` and, with `D_n = hankelDet n = det (1 / (i + j + 1)^2)_{i, j < n}` and
`G_n = shiftedColDet n` (the same matrix with its last column shifted by one, `G_0 = 0`),
  `leadingCoeff(p_n)^2 = D_n / D_{n+1}`,
  `b_n^2 = D_{n+2} D_n / D_{n+1}^2`,
  `a_n = G_{n+1} / D_{n+1} - G_n / D_n`.
These are the formulas of Teschl, *Jacobi Operators*, eqs. (2.109), (2.113), (2.118), which
Christian Remling's answer #182647 points to; the asker replied that this is how they had found
the polynomials, but that they could not evaluate the determinants. They are not evaluated here
either, except for `n <= 2`.

**General facts, stated here for this weight.** Each of these holds for every orthogonality
measure concentrated on `[0, 1]`. Except for the strict bounds marked below, each is already
proved in Lean 4 for every such measure in the Tau Ceti project
(`TauCetiProject/TauCeti`, folder `TauCeti/Analysis/OrthogonalPolynomials`, read at `main`
commit `301569e5a470` on 2026-12-30). For this weight each follows from the Tau Ceti theorems
named next to it, applied to `ln(1/x) dx` on `(0, 1)`. The proof file of this edition does not
import Tau Ceti and proves them again for this weight.
- `logInner` is positive definite on `Polynomial R`, every `hankelMat n` is positive definite,
  and `0 < D_n`: follows from `isOrthogonalityMeasure_withDensity` and
  `isOrthogonalityMeasure_iff_pairing_self_pos` (`Basic.lean`) and `hankelDet_pos`
  (`Hankel.lean`).
- Existence and uniqueness of `p_n`: follows from `orthonormal_spec` and `isOrthogonal_iff`
  (`System.lean`).
- The three-term recurrence and the uniqueness of its coefficients: follows from
  `X_mul_orthonormal` (`MonicRecurrence.lean`) and `X_mul_eq_recurrence` (`Recurrence.lean`);
  in Tau Ceti's notation `a_n = alpha n` and `b_n^2 = beta (n + 1)` (`recB_orthonormal`,
  `recA_orthonormal`).
- The three Hankel-determinant formulas above: follow from `normSq_monic_eq`,
  `beta_succ_eq_hankelDet`, `alpha_eq_hankelDet` and `alpha_beta_eq_hankel` (`Hankel.lean`),
  whose `hankelDet'` is the `G_n` here.
- The Christoffel-Darboux identity
  `(x - y) sum_{k <= n} p_k(x) p_k(y) = b_n (p_{n+1}(x) p_n(y) - p_n(x) p_{n+1}(y))`:
  follows from `sub_mul_cdKernel` and `cdKernel_eq` (`ChristoffelDarboux.lean`).
- `0 < a_n < 1` and `b_n <= 1/2`: follow from `alpha_mem_Ioo_beta_le` and
  `beta_succ_le_sq_half_length` (`CoefficientBounds.lean`). The strict forms `b_n < 1/2`,
  `b_0^2 < a_0 (1 - a_0)` and `b_{n+1}^2 + b_n^2 < a_{n+1} (1 - a_{n+1})` say that
  `int_0^1 x (1 - x) p_n(x)^2 ln(1/x) dx > 0`; they hold for every measure on `[0, 1]` with
  infinite support, and we did not find them in Tau Ceti.
- `p_n` has `n` distinct simple zeros, all in `(0, 1)`, and `(-1)^n p_n(0) > 0`: follows from
  `IsOrthogonalityMeasure.zeros_spec` and `IsOrthogonalityMeasure.zeros_mem_Ioo` (`Zeros.lean`).
- The zeros of `p_n` and `p_{n+1}` strictly interlace: follows from
  `IsOrthogonalityMeasure.zeros_interlace` (`Interlacing.lean`).

Not stated here: a closed form of `a_n` and `b_n` for all `n`, or their asymptotics. The
asymptotics are known, and not formalized here: T. O. Conway and P. Deift, SIGMA 14 (2018), 056,
treat the weights `log(2k/(1-x))` on `(-1, 1)` for `k > 1` and leave `k = 1` open, which is this
weight (`ln(1/x)` on `(0, 1)` after an affine change of variable); P. Deift and M. Piorkowski,
*Recurrence coefficients for orthogonal polynomials with a logarithmic weight function*, SIGMA 20
(2024), 004 (arXiv:2307.09277), prove an asymptotic formula for the recurrence coefficients in
that case, by the Riemann-Hilbert method.

Earlier work:
- MathOverflow 182628 (Twi, 2014-10-05; comments 2014-10-05 by Joonas Ilmavirta, Christian Remling,
  and Twi clarifying uniqueness via `deg p_n = n`, positive leading coefficient, and non-vanishing
  at zero; 2019-06-02 by `mamiladi`; 2021-03-22 by Fedor Petrov citing Conway-Deift SIGMA 2018;
  answer #182647 on 2014-10-05 by Christian Remling giving `m_n = 1/(n+1)^2`, pointing to Teschl's
  Jacobi Operators eqs. (2.109), (2.113), (2.118) for Hankel-determinant formulas and W. Gautschi,
  SIAM J. Sci. Statist. Comput. 3 (1982), 289-317 for numerical tables, with 2014-10-06 comments by
  Twi and Pietro Majer; answer #387127 on 2021-03-22 by `user111` citing T. O. Conway & P. Deift,
  SIGMA 14 (2018), 056, noting that the `k = 1` case `-ln x` on `[0, 1]` was left open there;
  P. Deift & M. Piorkowski, SIGMA 20 (2024), 004, later proved the asymptotics in that case).
- Tau Ceti, `TauCeti/Analysis/OrthogonalPolynomials` (files and theorems named above): the
  general theory of orthogonal polynomials for an orthogonality measure in Lean 4, including the
  Hankel-determinant formulas `alpha_beta_eq_hankel`, Christoffel-Darboux, zeros and interlacing,
  adapting in part B. Braams's `lean-DLMF`. Every general fact of this edition comes out of it as
  described above; what this edition adds is the weight `ln(1/x)` itself: its moments, the
  explicit values for `n <= 2`, the strict bounds above, and the absence of a Pearson equation.
- Upstream parent `mo-182628` (`statements/mo-182628.lean`, merged PR #82257 `@max-otc`,
  2026-11-29, head `a9d8bf3a76`, merge `877e1b3299`; `proofs/mo-182628.lean`, merged PR #82293
  `@max-otc`, 2026-11-29 to 2026-12-01, head `391e23662f`, merge `f4f83418bc`, live `main` blob
  `9184a01f7756`, holding solver credit; closed unmerged PR #130361 `@unbowedgod`, 2026-11-30;
  open batch PR #333947 `@adamwoodland-personal`, 2026-12-22, unmerged shorter-proof edit
  modifying `proofs/mo-182628.lean`) assumed both orthonormality and the three-term recurrence as
  hypotheses and proved in Lean the generic Stieltjes projection identity recovering
  `(a_n, b_{n+1})` for the monomial functional `x^j |-> 1/(j+1)^2`, without connecting
  `1/(j+1)^2` to the Lebesgue integral against `ln(1/x)`.
- Review issue #188953 (`@CydeWeys`, 2026-12-04, confirmed by `@jswiergo` 2026-12-04 and `@poyih`
  2026-12-04, closed and recorded in `content/community_review.json` 2026-12-24; prose review
  discussion only, no Lean proof of a corrected statement was posted).
-/

namespace OMA.S_mo_182628_c2

open Polynomial MeasureTheory

/-- The `k`-th moment `m_k = 1 / (k + 1)^2` of the logarithmic weight `ln(1/x)` on `(0, 1)`. -/
noncomputable def logMoment (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ 2

/-- Lebesgue inner product of polynomials with respect to the logarithmic weight `ln(1/x)` on
`(0, 1)`. -/
noncomputable def logInner (f g : Polynomial ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, f.eval x * g.eval x * Real.log (1 / x)

/-- The `n x n` moment Hankel matrix `(m_{i+j})_{0 <= i, j < n}` for `ln(1/x)` on `(0, 1)`. -/
noncomputable def hankelMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => logMoment (i.1 + j.1)

/-- The `n x n` Hankel determinant `D_n = det(hankelMat n)` (`D_0 = 1`). -/
noncomputable def hankelDet (n : ℕ) : ℝ :=
  (hankelMat n).det

/-- The `n x n` Hankel matrix with last column shifted by `+1` (`j = n - 1` gets `m_{i+n}`). -/
noncomputable def shiftedColMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j.1 + 1 < n then logMoment (i.1 + j.1) else logMoment (i.1 + n)

/-- The shifted-column Hankel determinant `G_n` (`G_0 = 0`, `G_n = det(shiftedColMat n)` for
`n >= 1`). -/
noncomputable def shiftedColDet (n : ℕ) : ℝ :=
  if n = 0 then 0 else (shiftedColMat n).det

/-- Orthonormal polynomial sequence for `ln(1/x)` on `(0, 1)` normalized by `deg p_n = n` and
positive leading coefficient. -/
def IsLogOrthonormal (p : ℕ → Polynomial ℝ) : Prop :=
  (∀ n, (p n).natDegree = n) ∧
  (∀ n, 0 < (p n).leadingCoeff) ∧
  (∀ n m, logInner (p n) (p m) = if n = m then 1 else 0)

/-- Structural answer to MathOverflow 182628 for the logarithmic weight `ln(1/x)` on
`(0, 1)`. -/
theorem main :
    ((∀ k : ℕ,
        IntegrableOn (fun x : ℝ => x ^ k * Real.log (1 / x)) (Set.Ioo 0 1) volume ∧
        (∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * Real.log (1 / x)) = logMoment k) ∧
      (∀ f : Polynomial ℝ, 0 ≤ logInner f f ∧ (logInner f f = 0 ↔ f = 0)) ∧
      (∀ n : ℕ,
        (∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * hankelMat n i j * v j) ∧
        0 < hankelDet n)) ∧
    (∃ p : ℕ → Polynomial ℝ,
      IsLogOrthonormal p ∧
      (∀ q : ℕ → Polynomial ℝ, IsLogOrthonormal q → q = p) ∧
      ∃ a b : ℕ → ℝ,
        (∀ n, 0 < b n) ∧
        X * p 0 = b 0 • p 1 + a 0 • p 0 ∧
        (∀ n, X * p (n + 1) = b (n + 1) • p (n + 2) + a (n + 1) • p (n + 1) + b n • p n) ∧
        (∀ a' b' : ℕ → ℝ,
          X * p 0 = b' 0 • p 1 + a' 0 • p 0 →
          (∀ n, X * p (n + 1) = b' (n + 1) • p (n + 2) + a' (n + 1) • p (n + 1) + b' n • p n) →
          a' = a ∧ b' = b) ∧
        (∀ n, (p n).leadingCoeff ^ 2 = hankelDet n / hankelDet (n + 1)) ∧
        (∀ n, (b n) ^ 2 = hankelDet (n + 2) * hankelDet n / (hankelDet (n + 1)) ^ 2) ∧
        (∀ n, a n = shiftedColDet (n + 1) / hankelDet (n + 1) - shiftedColDet n / hankelDet n) ∧
        (∀ n x y,
          (x - y) * (∑ k ∈ Finset.range (n + 1), (p k).eval x * (p k).eval y) =
            b n * ((p (n + 1)).eval x * (p n).eval y - (p n).eval x * (p (n + 1)).eval y)) ∧
        p 0 = 1 ∧
        p 1 = (12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ)) ∧
        p 2 = (180 * Real.sqrt (7 / 647)) • (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) ∧
        a 0 = 1 / 4 ∧ b 0 ^ 2 = 7 / 144 ∧
        a 1 = 13 / 28 ∧ b 1 ^ 2 = 647 / 11025 ∧
        a 2 = 8795 / 18116 ∧ b 2 ^ 2 = 71180289 / 1172105200 ∧
        (∀ n, 0 < a n ∧ a n < 1 ∧ 0 < b n ∧ b n < 1 / 2) ∧
        b 0 ^ 2 < a 0 * (1 - a 0) ∧
        (∀ n, b (n + 1) ^ 2 + b n ^ 2 < a (n + 1) * (1 - a (n + 1))) ∧
        (∀ n, ∃ r : Fin n → ℝ,
          StrictMono r ∧
          (∀ i, 0 < r i ∧ r i < 1) ∧
          p n = C (p n).leadingCoeff * ∏ i : Fin n, (X - C (r i))) ∧
        (∀ n, 0 < (-1 : ℝ) ^ n * (p n).eval 0) ∧
        (∀ (n : ℕ) (r : Fin n → ℝ) (s : Fin (n + 1) → ℝ),
          StrictMono r → StrictMono s →
          p n = C (p n).leadingCoeff * ∏ i : Fin n, (X - C (r i)) →
          p (n + 1) = C (p (n + 1)).leadingCoeff * ∏ j : Fin (n + 1), (X - C (s j)) →
          ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ)) ∧
    (¬ ∃ σ τ : Polynomial ℝ,
      (σ ≠ 0 ∨ τ ≠ 0) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        σ.eval x * (-1 / x) + (Polynomial.derivative σ).eval x * Real.log (1 / x) =
          τ.eval x * Real.log (1 / x)) := by
  sorry

end OMA.S_mo_182628_c2
