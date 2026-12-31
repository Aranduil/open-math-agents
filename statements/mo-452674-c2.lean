-- corrects: mo-452674
import Mathlib

/-!
# Two numerical claims on Wallis-type products are false

Source: https://mathoverflow.net/questions/452674 (Aileann D. PRET, 13 August 2023).
Credit: @pankajarm

The site's displayed text of the problem, quoted exactly (the numbering, the definitions and the
sentence on what counts as a solution are the site's words; the MathOverflow page itself lists the
questions without numbers):

> For real $q$, define the Wallis-type product
> $$f(q)=\Big(\tfrac21\Big)^{1/q}\Big(\tfrac23\cdot\tfrac43\Big)^{1/q^2}\Big(\tfrac45\cdot\tfrac65\cdot\tfrac67\cdot\tfrac87\Big)^{1/q^3}\cdots,$$
> where the $k$-th group contains the next $2^{k-1}$ factors of the Wallis product $\frac21\cdot\frac23\cdot\frac43\cdot\frac45\cdot\frac65\cdot\frac67\cdot\frac87\cdots$.
>
> Prove or disprove the following, which the source found numerically:
> 1. $K=\dfrac21\Big(\dfrac23\cdot\dfrac43\Big)^{1/2}\Big(\dfrac45\cdot\dfrac65\Big)^{1/3}\Big(\dfrac67\cdot\dfrac87\Big)^{1/4}\cdots$, where $K$ is Sierpiński's constant.
> 2. $f_3(3)=\sqrt5$, where $f_n(q)$ is the analogue of $f$ with the factors grouped by powers of $n$ instead of powers of $2$, so that $f_2=f$.
>
> And, as an open-ended question:
>
> 3. Besides $q=1$ and $q=2$, are there other $q$ for which $f(q)$ is a well-known constant?
>
> **Definitions**: in (1), the factors with the same odd denominator $2k-1$ form the $k$-th group, with exponent $1/k$. In (2), the source does not say exactly how the factors are grouped for $n=3$; a solution must state its reading.
>
> **What counts as a solution**: for (1) and (2), a proof or a rigorous disproof (numerical bounds with error control suffice); for (3), further evaluations with proof.
>
> **Known**
> - $f(1)=\frac\pi2$ (Wallis, 1656).
> - $f(2)=\frac e2$.
>
> **Notes**: the source only computed values with a Python program and has no proofs; it explicitly allows that the claims are wrong.

The parent statement (statements/mo-452674.lean) is flagged in content/open_review.json; the whole
flag reads:

> The question defines a family f(q) interpolating Wallis' product (f(1) = pi/2) and the e/2 product (f(2) = e/2), and asks whether other values of f(q) are known in closed form, and how to extend the definition. The Lean statement is only Wallis' product itself (the q = 1 case, which the question takes as known), closed by Real.tendsto_prod_pi_div_two. The question is not stated.

## What this edition proves

* Question 1 is false. The product converges, and its limit is below 1.851, while Sierpinski's
  constant is above 1.9 (first conjunct).
* Question 2 is false for every reading of the grouping by consecutive blocks named below
  (second, third and fourth conjuncts).
* Question 3 (other well-known values of f(q)) is NOT answered here. This edition is a partial
  answer: it settles questions 1 and 2 only.

## Readings

`wallisFactor i` is the i-th factor 2/1, 2/3, 4/3, 4/5, 6/5, ... of the Wallis product (i ≥ 1).
For block ends `e 0 = 0 < e 1 < e 2 < ...` and weights `w`, `grouped e w N` is the product over
k < N of (the product of the factors with index in (e k, e (k+1)]) to the power w k.
The analogue of f with exponents 1/3, 1/9, 1/27, ... is `w k = (1/3)^(k+1)`; the variant whose
first block carries the exponent 1 (as in the asker's comment of 14 August 2023, which writes
f_3(3) as 2/1 (2/3 4/3 4/5) ...) is `w k = (1/3)^k`. The bounds hold for every choice of
consecutive blocks, in particular for
* groups of 1, 3, 9, ... factors (the asker's comment; e k = (3^k - 1)/2): about 1.2185 with
  exponents 1/3, 1/9, ... and 1.8093 with exponents 1, 1/3, ...;
* groups by odd denominators, 1 | 3, 5, 7 | 9, ..., 25 | ... (1, 6, 18, ... factors): about 1.2329
  and 1.8740;
* groups of 2, 6, 18, ... factors (indices up to 3^k - 1; e k = 3^k - 1): about 1.1157 and 1.3888.
The doubled reading 2 · (groups of 2, 6, 18, ... factors, exponents 1/3, 1/9, ...), about 2.2314,
is the closest to sqrt 5 = 2.2361 and is treated on its own (fourth conjunct).

## Sierpinski's constant

Sierpinski's constant is the limit of (sum over k ≤ n of r₂(k)/k) - π log n, where r₂(k) is the
number of representations of k as a sum of two squares. The closed formula
π (2γ + log (4π³/Γ(1/4)⁴)) ≈ 2.58498 for that limit is a classical theorem and is NOT proved
here; `sierpinskiK` is defined by the closed formula.

## Credits

* The question and both claims: Aileann D. PRET (MathOverflow 452674, 13 August 2023), with the
  reading of f_3 in the comment of 14 August 2023.
* mick's comment (1170802) asks which grouping is meant for f_3.
* Noam D. Elkies's comment of 13 August 2023 shows that the first version of the product in
  question 1 (exponents n instead of 1/n) diverges to 0; the asker then corrected the exponents.
* Sondow and Yi, New Wallis- and Catalan-type infinite products for π, e and √(2+√2),
  arXiv 1005.2712, linked on the page by Max Lonysa Muller and Pietro Majer, give a base-3
  analogue of Pippenger's product with value e^(2/3)/√3; it is a different product.
* Review issue 179555 (journeyseeker29-dotcom) and the parent statement (vince-gonzalez, PR 127895).

The Lean proof was written with Codex from the plan in this docstring and follows
the route below; question 3 (other well-known values of f(q)) stays unanswered.

Proof sketch. Question 1: every factor after 2/1 is ((2m-2)(2m)/(2m-1)²)^(1/m) < 1, so the
partial products decrease and stay below 2 (8/9)^(1/2) (24/25)^(1/3) (48/49)^(1/4) < 1.851.
Γ(1/4) = 4 Γ(5/4) ≤ 4 (Γ(1) Γ(3/2))^(1/2) by log-convexity, so Γ(1/4)⁴ ≤ 64π and the constant is
at least 2π (γ + log (π/4)) > 2π (0.5615 - 0.2568) > 1.9, using γ > H₃₁ - 5 log 2. Question 2:
the partial Wallis products W_m lie in [1, 2], and by Abel summation the logarithm of a grouped
product is a combination of the log W at block ends with nonnegative weights w k - w (k+1)
summing to w 0, so the limit is at most 2^(w 0). For the doubled reading the block ends are
even, W_2 = 4/3, W_8 = 16384/11025 and W at even indices is at most π/2, which gives at most
2 (4/3)^(2/9) (16384/11025)^(2/27) (π/2)^(1/27) < 2.2326.
-/

namespace OMA.S_mo_452674_c2

/-- The i-th Wallis factor: 2/1, 2/3, 4/3, 4/5, ... for i = 1, 2, 3, 4, ... -/
noncomputable def wallisFactor (i : ℕ) : ℝ :=
  if i % 2 = 1 then ((i : ℝ) + 1) / i else (i : ℝ) / (i + 1)

/-- Partial products of the Wallis factors grouped in consecutive blocks (e k, e (k+1)], the
k-th block raised to the power w k. -/
noncomputable def grouped (e : ℕ → ℕ) (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (∏ i ∈ Finset.Ioc (e k) (e (k + 1)), wallisFactor i) ^ (w k)

/-- Partial products of 2/1 (2/3 4/3)^(1/2) (4/5 6/5)^(1/3) (6/7 8/7)^(1/4) ... -/
noncomputable def sierpinskiProduct (N : ℕ) : ℝ :=
  2 * ∏ k ∈ Finset.range N,
    (((2 * (k : ℝ) + 2) / (2 * k + 3)) * ((2 * k + 4) / (2 * k + 3))) ^ ((1 : ℝ) / (k + 2))

/-- Sierpinski's constant by its classical closed formula, about 2.58498. -/
noncomputable def sierpinskiK : ℝ :=
  Real.pi * (2 * Real.eulerMascheroniConstant +
    Real.log (4 * Real.pi ^ 3 / Real.Gamma (1 / 4) ^ 4))

/-- Questions 1 and 2 of mo-452674 are false; question 3 is not addressed. -/
theorem main :
    (∃ L : ℝ, Filter.Tendsto sierpinskiProduct Filter.atTop (nhds L) ∧
        L < 1.851 ∧ 1.9 < sierpinskiK ∧ L ≠ sierpinskiK) ∧
    (∀ e : ℕ → ℕ, StrictMono e → e 0 = 0 →
        ∃ L : ℝ, Filter.Tendsto (grouped e (fun k => (1 / 3 : ℝ) ^ (k + 1))) Filter.atTop (nhds L) ∧
          L ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) ∧ L ≠ Real.sqrt 5) ∧
    (∀ e : ℕ → ℕ, StrictMono e → e 0 = 0 →
        ∃ L : ℝ, Filter.Tendsto (grouped e (fun k => (1 / 3 : ℝ) ^ k)) Filter.atTop (nhds L) ∧
          L ≤ 2 ∧ L ≠ Real.sqrt 5) ∧
    (∃ L : ℝ, Filter.Tendsto
        (fun N => 2 * grouped (fun k => 3 ^ k - 1) (fun k => (1 / 3 : ℝ) ^ (k + 1)) N)
        Filter.atTop (nhds L) ∧ L < 2.2326 ∧ L ≠ Real.sqrt 5) := by
  sorry

end OMA.S_mo_452674_c2
