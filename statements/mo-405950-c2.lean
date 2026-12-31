-- corrects: mo-405950
import Mathlib

/-!
# Series taking (q/π)^i to π^i in a p-adic field

Source: user474, *Existence of nth root function which is analytic*,
https://mathoverflow.net/questions/405950 (2021-10-11). The page has no answer. Its two
comments (Wojowu and user474, 2021-10-11) note that q/π is a power of π only up to a unit, and
the asker accepts that the series need only take the stated values.

The problem text, word for word from the MathOverflow question (the upstream rewrite shard
that would hold this id, content/rewrites/s0555.json.gz, is not on main):

> Let $K$ be a finite extension of $Q_p$. Let $q$ be the size of the residue field of $K$, and
> let $\pi$ be a uniformizer of $K$. Then $q/\pi$ is some power of $\pi$ up to a unit $u$ in
> $K$, say $q/\pi = u\pi^n$. The question is does there exist a power series or even a Laurent
> series $f(X)$ with coefficients in $K$ such that $f$ takes $(q/\pi)^i$ to $\pi^i$ for each
> $i \ge 0$? If such $f$ exists then it is essentially acting as an $n$-th root function on
> certain values in the maximal ideal of $\mathcal{O}_K$. If it is not the case that such $f$
> exists then we can relax the conditions a little and ask a similar question: for each
> $N > 0$ does there exist $f_N(X)$ such that $f_N((q/\pi)^i) = \pi^i$ for all $i \le N$? A
> positive answer to this question would be just as useful to me as a positive answer to the
> first question. I have tried to find such functions by taking
> $\text{exp}_p(\frac{1}{n}\text{log}_p(1+X))$, the only issue with doing this is that it only
> allows for taking $n$-th roots on principal units, while I need to take $n$-th roots of
> values in the maximal ideal.

A Laurent series is read in both usual ways below: with finitely many negative powers, and with
two tails that both converge at every point where it is evaluated.

How the source is encoded. `K` is a complete, locally compact (proper) field with an
ultrametric absolute value, `π` has `0 < ‖π‖ < 1`, `p` is a prime with `‖p‖ = ‖π‖ ^ e` for some
`e ≥ 1`, and `q = p ^ f` with `f ≥ 1`. Every finite extension of `ℚ_[p]`, with the absolute
value extending the `p`-adic one, any uniformizer `π`, `e` the ramification index and `f` the
residue degree, satisfies these hypotheses, so the theorem covers every case of the question.
Then `‖q / π‖ = ‖π‖ ^ (e * f - 1)`, so `q / π` is a unit exactly when `e = f = 1`, that is
`n = 0` in the question's terms.

What is stated here, with `a = q / π`:

1. A power series converging at every `a ^ i` with `f(a ^ i) = π ^ i` exists exactly when
   `q = π ^ 2` (then `f(X) = X` works). The same holds for a Laurent series with finitely many
   negative powers.
2. A Laurent series with possibly infinitely many negative powers, both tails converging at
   every `a ^ i`, exists exactly when `(e, f) ≠ (1, 1)`. In that case one can even take a series
   in `1 / X` alone that converges at every point of `K` after the substitution `z = 1 / X`.
   When `e = f = 1` no such series exists, for any uniformizer.
Not stated here: the relaxed question for each `N` (a function `f_N` with `f_N(a ^ i) = π ^ i`
for `i ≤ N`). It is settled by the first conjunct of the parent statement `mo-405950`, which holds
for every field (statement by jaredwilder, pull request 111434, 2026-11-29; proof by AndrewG179,
pull request 174539, 2026-12-01): a polynomial fit exists exactly when `a ^ i = a ^ j` forces
`π ^ i = π ^ j` for `i, j ≤ N`, which here means `a ^ j ≠ 1` for `1 ≤ j ≤ N`. Also not stated: any
description of the set of all such series, and any claim about series with coefficients
outside `K`.

Earlier work. The finite question is the parent's first conjunct, proved on main by AndrewG179
(see above), and is left out of the theorem for that reason. The review issue 187629 (CydeWeys, 2026-12-03; comments by
jswiergo and jerry102039 that day and tox5tox5 on 2026-12-14) notes that the parent settles the
infinite question only in the degenerate instance `q = π = 2` in `ℚ_[2]`. Parts 1 and 2 were not
found in the earlier work. The construction in part 2 uses the classical Euler product
`∏ (1 - a ^ k z)` as an auxiliary series; a related Euler product identity is in public Lean as
`TauCeti.hasProd_inv_one_sub_pow_mul_X`.
-/

namespace OMA.S_mo_405950_c2

variable {K : Type*} [NormedField K]

/-- A power series `∑ c j X ^ j` converging at every `a ^ i` with value `b ^ i`. -/
def power (a b : K) : Prop :=
  ∃ c : ℕ → K, ∀ i : ℕ, HasSum (fun j => c j * (a ^ i) ^ j) (b ^ i)

/-- A Laurent series `∑ c j X ^ j + ∑_{j < m} d j X ^ (-(j+1))` with finitely many negative
powers, converging at every `a ^ i` with value `b ^ i`. -/
def pole (a b : K) : Prop :=
  ∃ (m : ℕ) (c d : ℕ → K), ∀ i : ℕ, ∃ u : K,
    HasSum (fun j => c j * (a ^ i) ^ j) u ∧
    u + ∑ j ∈ Finset.range m, d j * ((a ^ i)⁻¹) ^ (j + 1) = b ^ i

/-- A Laurent series `∑ c j X ^ j + ∑ d j X ^ (-(j+1))` whose two tails both converge at every
`a ^ i`, with value `b ^ i`. -/
def laurent (a b : K) : Prop :=
  ∃ c d : ℕ → K, ∀ i : ℕ, ∃ u v : K,
    HasSum (fun j => c j * (a ^ i) ^ j) u ∧
    HasSum (fun j => d j * ((a ^ i)⁻¹) ^ (j + 1)) v ∧ u + v = b ^ i

/-- A series `∑ c j z ^ j` converging for every `z`, with value `b ^ i` at `z = (a ^ i)⁻¹`. -/
def inverseEntire (a b : K) : Prop :=
  ∃ c : ℕ → K, (∀ z : K, Summable fun j => c j * z ^ j) ∧
    ∀ i : ℕ, HasSum (fun j => c j * ((a ^ i)⁻¹) ^ j) (b ^ i)

theorem main :
    ∀ (K : Type) [NormedField K] [CompleteSpace K] [ProperSpace K] [IsUltrametricDist K]
      (p e f : ℕ) (π : K), p.Prime → 1 ≤ e → 1 ≤ f → 0 < ‖π‖ → ‖π‖ < 1 →
      ‖(p : K)‖ = ‖π‖ ^ e →
      (power (((p ^ f : ℕ) : K) / π) π ↔ ((p ^ f : ℕ) : K) = π ^ 2) ∧
      (pole (((p ^ f : ℕ) : K) / π) π ↔ ((p ^ f : ℕ) : K) = π ^ 2) ∧
      (laurent (((p ^ f : ℕ) : K) / π) π ↔ ¬ (e = 1 ∧ f = 1)) ∧
      (inverseEntire (((p ^ f : ℕ) : K) / π) π ↔ ¬ (e = 1 ∧ f = 1)) := by
  sorry

end OMA.S_mo_405950_c2
