-- corrects: mo-229254
import Mathlib

/-!
# When the locus "some k roots have product 1" has a linear term at the origin

Source: https://mathoverflow.net/questions/229254 (asked 2016-01-25).
Credit: @pankajarm

## The question

The site shows, word for word:

> For $n\ge 2$ consider the polynomial equation with complex coefficients
> $$x^n-\Big(a_1+\tbinom{n}{1}\Big)x^{n-1}+\dots+(-1)^k\Big(a_k+\tbinom{n}{k}\Big)x^{n-k}+\dots+(-1)^{n-1}\Big(a_{n-1}+\tbinom{n}{n-1}\Big)x+(-1)^n=0,$$
> whose roots have product $1$ (Vieta); for $a=0$ it is $(x-1)^n=0$. Fix $1\le k\le n-1$. The
> condition that some $k$ of the $n$ roots (counted with multiplicity) have product $1$ defines a
> hypersurface $V(P)\subset\mathbb{A}^{n-1}$, given by a polynomial
> $P\in\mathbb{C}[a_1,\dots,a_{n-1}]$ with zero constant term. For which $(n,k)$ does $P$ have a
> nonzero linear term, equivalently, when is $V(P)$ smooth at the origin $(0,\dots,0)$?
>
> **Known** (from the source)
> - $k=1$: some root equals $1$; substituting $x=1$ gives $P=\sum_{i=1}^{n-1}(-1)^ia_i$, whose
>   linear term is nonzero.
> - $k=2$, $n=3$ or $4$: $P$ also has a nonzero linear term (as far as the truncated source shows).
>
> **What counts as a solution**: a characterization of the pairs $(n,k)$ (or the conditions) for
> which the linear term of $P$ is nonzero, with proof.

## What is stated

For every `n ≥ 2` and `1 ≤ k ≤ n - 1` there is a polynomial `P` in `a₁, ..., a_(n-1)` with:
* `P ≠ 0`, and `V = {P = 0}`, where `V` is the set of `a` for which some sub-multiset of size `k`
  of the roots (with multiplicity) has product `1`;
* `P` divides every polynomial that vanishes on `V` (so `P` generates the ideal of `V`, and `P` is
  unique up to a nonzero constant: it is the reduced equation of the question);
* `P(0) = 0`;
* `P` has a nonzero linear term if and only if `k = 1`, `k = n - 1`, or `(n, k) = (4, 2)`.

Reading choices: `a j` stands for `a_(j+1)`; "linear term" means a nonzero coefficient of some
`a_j` alone. `P` is the reduced equation: the site's own list of known cases says that
`(n, k) = (4, 2)` has a linear term, which holds only for the reduced equation (there the product
`∏_T (x_T - 1)` over `k`-subsets is the square of `P` up to a unit). The range `1 ≤ k ≤ n - 1` is
the site's; `k = n` is excluded because all `n` roots always have product `1`.

## Credit and earlier work

* The answer is the asker's own guess. The question ends: "My guess is that, if $k\geq 2$ and
  $n-k\geq$ 2, then $P$ does not have nonzero linear term, except the case $k=2$, $n=4$." The
  guess is proved here; it was not found here.
* Hagen von Eitzen's answer of 2016-01-17 to the same question on Mathematics Stack Exchange
  (https://math.stackexchange.com/questions/1613158) gives a partial approach for `k = 2`
  through the resultant of `f` and its reversal.
* The parent statement `mo-229254` checks only the asker's two displayed polynomials for
  `(n, k) = (5, 2)` and `(6, 3)`; both have no linear term, as stated here.
* The MathOverflow page had no answer when this was written (2026-12-30).

## How it is settled

`k = 1` and `k = n - 1`: `a₁ - a₂ + ... ± a_(n-1)` vanishes on `V` (some root is `1`).
`(4, 2)`: `a₁ - a₃` vanishes on `V` (if `x₁x₂ = 1` then `x₃x₄ = 1` and `e₁ = e₃`).
`V(n, k) = V(n, n - k)`, since all roots have product `1`, so for the other pairs take
`2 ≤ k ≤ n/2`. Then `V` contains the curves
`t ↦ ((x-1)^k + t u) ((x-1)^(n-k) - t (x-1)^(n-2k) u + t² v)` for suitable polynomials `u`, `v`;
they pass through `0` with no first-order term, and their `t²` and `t³` coefficients show that the
linear part of any polynomial vanishing on `V` is `0`.
`P` itself is the squarefree part of `∏_T (x_T - 1)` written in the coefficients (fundamental
theorem of symmetric polynomials), and Hilbert's Nullstellensatz gives the divisibility.
-/

namespace OMA.S_mo_229254_c2

open Polynomial

/-- The polynomial of the question,
`x^n - (a₁ + C(n,1)) x^(n-1) + ... + (-1)^(n-1) (a_(n-1) + C(n,n-1)) x + (-1)^n`,
where `a j` stands for `a_(j+1)`. -/
noncomputable def poly (n : ℕ) (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  X ^ n + ∑ j : Fin (n - 1),
      C ((-1 : ℂ) ^ (j.val + 1) * (a j + (n.choose (j.val + 1) : ℂ))) * X ^ (n - (j.val + 1)) +
    C ((-1 : ℂ) ^ n)

/-- The locus of the question: the parameters `a` for which some `k` of the roots of `poly n a`,
counted with multiplicity, have product `1`. -/
def V (n k : ℕ) : Set (Fin (n - 1) → ℂ) :=
  {a | ∃ s : Multiset ℂ, s ≤ (poly n a).roots ∧ Multiset.card s = k ∧ s.prod = 1}

theorem main :
    ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n - 1 →
    ∃ P : MvPolynomial (Fin (n - 1)) ℂ,
      P ≠ 0 ∧
      (∀ a, a ∈ V n k ↔ MvPolynomial.eval a P = 0) ∧
      (∀ h : MvPolynomial (Fin (n - 1)) ℂ, (∀ a ∈ V n k, MvPolynomial.eval a h = 0) → P ∣ h) ∧
      MvPolynomial.constantCoeff P = 0 ∧
      ((∃ j : Fin (n - 1), MvPolynomial.coeff (Finsupp.single j 1) P ≠ 0) ↔
        (k = 1 ∨ k = n - 1 ∨ (n = 4 ∧ k = 2))) := by
  sorry

end OMA.S_mo_229254_c2
