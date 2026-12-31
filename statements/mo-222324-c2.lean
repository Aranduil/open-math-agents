-- corrects: mo-222324
import Mathlib

/-!
# Primes at which four integers have small positive residues

Source: user76479, *A problem on prime numbers*, https://mathoverflow.net/questions/222324
(2015-10-31). The page has no answer and no comment.

Upstream content/rewrites has no entry for this id (shard s0316 runs from mo-221867 to
mo-222689 without it), so the problem text is the MathOverflow question, word for word:

> Given integers $a,b,c,d\in[2^n,2^m]$ with $m>n>1$, how many primes $p$ are there in
> $[n^\alpha,n^\beta]$ for some $1<\alpha<\beta$ such that
> $$0<a\bmod p<n^{\alpha/k}$$
> $$0<b\bmod p<n^{\alpha/k}$$
> $$0<c\bmod p<n^{\alpha/l}$$
> $$0<d\bmod p<n^{\alpha/l}$$
> holds where $k,l>2$ is fixed? Assume $n,m,\alpha,\beta,k,l$ are fixed. Heuristically we can
> solve for average case of choice of $a,b,c,d$ following way:
> $$\frac{|\{p:a\bmod p<n^{\alpha/k}\}|}{|\{p:p\in[n^\alpha,n^\beta]\}|}\approx\frac{|\{p:b\bmod p<n^{\alpha/k}\}|}{|\{p:p\in[n^\alpha,n^\beta]\}|}\approx\frac{n^{\alpha/k}}{(n^{\beta}-n^\alpha)/\log(n^{\beta}-n^\alpha)}$$
> $$\frac{|\{p:c\bmod p<n^{\alpha/l}\}|}{|\{p:p\in[n^\alpha,n^\beta]\}|}\approx\frac{|\{p:d\bmod p<n^{\alpha/l}\}|}{|\{p:p\in[n^\alpha,n^\beta]\}|}\approx\frac{n^{\alpha/l}}{(n^{\beta}-n^\alpha)/\log(n^{\beta}-n^\alpha)}$$
> So
> $$\mathsf{Prob}(a\bmod p<n^{\alpha/k},b\bmod p<n^{\alpha/k},c\bmod p<n^{\alpha/l},d\bmod p<n^{\alpha/l})\underbrace{\approx}_{\mathsf{assuming}\mbox{ }\mathsf{independence}\mbox{ }\mathsf{of}\mbox{ }a,b,c,d}\frac{n^{2\alpha(1/k+1/l)}}{((n^{\beta}-n^\alpha)/\log(n^{\beta}-n^\alpha))^4}$$
> So I think we should have approximately
> $$\frac{n^{2\alpha(1/k+1/l)}}{((n^{\beta}-n^\alpha)/\log(n^{\beta}-n^\alpha))^3}\ll1$$
> such prime numbers if $2\alpha(1/k+1/l)<3\beta$ which is if $\beta/\alpha>(1/k+1/l)/1.5$.
> Since $\beta/\alpha>1>(1/k+1/l)/1.5$ holds at every $k>1$ we have just $o(1)$ prime numbers.
> Am I correct? Thus average case analysis shows such primes $p$ are unlikely for a generic
> $a,b,c,d$. However could there be as many as $\Omega(n^{\alpha\gamma})$ special quadruples
> of $a,b,c,d$ such that each quadruple has $\Omega(n^{\alpha\delta})$ of such primes for some
> $\gamma,\delta\in(0,1]$?

The question thus asks for a correct estimate in the average (generic) case and whether
special quadruples with many such primes exist.

Write $X = n^\alpha$, $Y = n^\beta$, $s = n^{\alpha/k}$, $t = n^{\alpha/l}$, and
$R(n) = s^2 t^2 / (X^3 \log X)$.

What is stated here, for fixed $\alpha,\beta,k,l$ as in the question.

1. The generic case. For all large $n$ and every $m > n$, the average of $N$ over all
   quadruples in $[2^n,2^m]^4$ (each counted once) lies between $R/2^{24}$ and $128 R$, and the
   proportion of quadruples with $N \ge 1$ is at most $128 R$. Moreover $R(n) \to 0$, while
   $R(n)$ divided by the question's heuristic count
   $s^2t^2 \log(Y-X)^3/(Y-X)^3$ tends to infinity. So the heuristic is right that such
   primes are rare for generic quadruples, but its order of magnitude is too small by a factor
   that grows like a power of $n$: the average is governed by the primes near $X$, not by an
   average over all of $[X,Y]$.
2. The special quadruples. For every $\delta$ with $0 < \delta < 1/\alpha$, for all large $n$
   and every $m > n$, at least $n^\alpha$ quadruples have $N \ge n^{\alpha\delta}$. So the answer
   to the question is yes, with $\gamma = 1$ and any $\delta < 1/\alpha$.

How weak this is. The constants $2^{-24}$ and $128$ are crude and are not optimized. In part 2
the number of hits is only $n^{\alpha\delta}$ for $\delta < 1/\alpha$, that is, at most
$n^{1-\varepsilon}$ primes out of the roughly $n^\beta/\log n$ primes in the range, and the
witnesses are only the diagonal quadruples $(x,x,x,x)$ with $x \equiv 1$ modulo a product of
primes just above $n^\alpha$ (Chinese remainder theorem). Nothing is claimed for
$\delta \ge 1/\alpha$, no upper bound on the number of special quadruples is given, and no
estimate of $N$ for an individual quadruple is claimed.

Earlier work. The parent statement and proof (AndrewG179, pull request 171151, 2026-12-01)
give the exact finite identity exchanging the sum over primes and the sum over quadruples. The
review issue 187958 (CydeWeys, 2026-12-03, confirmed by jwiedeman and jswiergo the same day)
notes that it settles neither size question. The prime counting used for part 1 is the
classical Chebyshev bound on $\theta(x)$; the size estimates and the construction were not found
in the earlier work.
-/

namespace OMA.S_mo_222324_c2

open Finset Filter
open scoped Classical

/-- A quadruple `(a, b, c, d)`, written `((a, b), (c, d))`. -/
abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

/-- All quadruples with entries in `[2 ^ n, 2 ^ m]`. -/
def box (n m : ℕ) : Finset Quad :=
  (Icc (2 ^ n) (2 ^ m) ×ˢ Icc (2 ^ n) (2 ^ m)) ×ˢ (Icc (2 ^ n) (2 ^ m) ×ˢ Icc (2 ^ n) (2 ^ m))

/-- The power `n ^ e` as a real number. -/
noncomputable def pw (e : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ e

/-- The primes `p` with `X ≤ p ≤ Y`. -/
noncomputable def primesIn (X Y : ℝ) : Finset ℕ :=
  (range (⌊Y⌋₊ + 1)).filter fun p => p.Prime ∧ X ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y

/-- `0 < a mod p < z`. -/
def small (p : ℕ) (z : ℝ) (a : ℕ) : Prop := 0 < a % p ∧ ((a % p : ℕ) : ℝ) < z

/-- The count `N(a, b, c, d)` of the question, for the prime set `P` and thresholds `s, t`. -/
noncomputable def hits (P : Finset ℕ) (s t : ℝ) (q : Quad) : ℕ :=
  (P.filter fun p => small p s q.1.1 ∧ small p s q.1.2 ∧ small p t q.2.1 ∧ small p t q.2.2).card

/-- `N` for the parameters of the question. -/
noncomputable def count (α β k l : ℝ) (n : ℕ) (q : Quad) : ℕ :=
  hits (primesIn (pw α n) (pw β n)) (pw (α / k) n) (pw (α / l) n) q

/-- The average of `N` over the box. -/
noncomputable def mean (α β k l : ℝ) (n m : ℕ) : ℝ :=
  (∑ q ∈ box n m, (count α β k l n q : ℝ)) / (box n m).card

/-- The order `s ^ 2 * t ^ 2 / (X ^ 3 * log X)`. -/
noncomputable def order (α k l : ℝ) (n : ℕ) : ℝ :=
  pw (α / k) n ^ 2 * pw (α / l) n ^ 2 / (pw α n ^ 3 * Real.log (pw α n))

/-- The heuristic count of the question, `s ^ 2 * t ^ 2 / ((Y - X) / log (Y - X)) ^ 3`. -/
noncomputable def heuristic (α β k l : ℝ) (n : ℕ) : ℝ :=
  pw (α / k) n ^ 2 * pw (α / l) n ^ 2 /
    ((pw β n - pw α n) / Real.log (pw β n - pw α n)) ^ 3

theorem main :
    (∀ α β k l : ℝ, 1 < α → α < β → 2 < k → 2 < l →
      (∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
        order α k l n / 2 ^ 24 ≤ mean α β k l n m ∧
        mean α β k l n m ≤ 128 * order α k l n ∧
        (((box n m).filter fun q => 0 < count α β k l n q).card : ℝ) / (box n m).card ≤
          128 * order α k l n) ∧
      Tendsto (order α k l) atTop (nhds 0) ∧
      Tendsto (fun n => order α k l n / heuristic α β k l n) atTop atTop) ∧
    (∀ α β k l δ : ℝ, 1 < α → α < β → 2 < k → 2 < l → 0 < δ → δ < 1 / α →
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
        pw α n ≤
          (((box n m).filter fun q => pw (α * δ) n ≤ (count α β k l n q : ℝ)).card : ℝ)) := by
  sorry

end OMA.S_mo_222324_c2
