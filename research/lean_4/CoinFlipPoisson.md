# Coin-flip limits and irrationality

For fixed nonnegative integers \(r,s\), start with \(m+r\) heads and \(m-r\) tails among \(2m\) coins. Flip each independently with probability \(1/(2m)\). The probability of gaining exactly \(s\) heads tends to
\[
 f_s=e^{-1}\sum_{k\ge0}\frac{1}{2^{2k+s}k!(k+s)!}=e^{-1}I_s(1).
\]
The limit is independent of \(r\). The distribution is the difference of two independent Poisson variables of mean \(1/2\), the Skellam distribution.

**Priority.** Mike Spivey identified the \(s=0\) Bessel limit in the [original linked answer](https://math.stackexchange.com/questions/276035). Desk note 807885 by davidNbreslauer gave the general Poisson limit, a coupling estimate and the transcendence argument by Beukers lifting and half-integer asymptotics. Ashikul's [PR 174718](https://github.com/lefttosolve2/open-math-agents/pull/174718) formalized the finite experiment and reduced irrationality to convergence and linear independence. The accompanying proof fills that exact convergence hypothesis without assumptions and proves additional parts of the linear-independence input. The original source is [MathOverflow 119134](https://mathoverflow.net/questions/119134).

## Exact convergence

For each fixed \(k\), asymptotics of binomial coefficients and \((1-1/(2m))^{2m}\to e^{-1}\) give the \(k\)-th summand limit \(e^{-1}/(2^{2k+s}k!(k+s)!)\). Outside the original finite range use zero. For all \(m>r\), from \(\binom nj\le n^j\) and \(0\le1-1/(2m)\le1\), every summand is bounded by
\[
 \left(\frac{m+r}{2m}\right)^k
 \left(\frac{m-r}{2m}\right)^{k+s}\le 2^{-k}.
\]
Tannery's theorem justifies the exchange with the infinite sum. The exact convergence predicate \(\mathrm{OMA.R\_mo\_119134\_R1.H1}\) is kernel-checked without any assumed analysis beyond Mathlib.

## The independence input

For integers \(a,b\), not both zero, the stronger input asked for by PR 174718 says \(a f_0+b f_1\) is irrational. A zero value needs special treatment, because the nonhomogeneous lifting argument by itself only excludes a *nonzero* algebraic value.

The coefficients of the factorial series give \(f_{s+2}=f_s-2(s+1)f_{s+1}\) (the accompanying file reuses ashikul's credited coefficient-shift proof). Also \(0<f_s\le 2e^{-1}2^{-s}\). If \(a f_0+b f_1=0\), then \(b\ne0\). Multiplying \(f_s\) by \(b/f_0\) produces an integer sequence: the first two values are \(b,-a\), and the recurrence has integer coefficients. Its entries are nonzero and tend to zero, a contradiction. This argument and the actual nonvanishing of every nontrivial integer combination of the first two factorial sums are unconditionally checked.

Take \(F=e^{-z}I_0(z)\), \(G=e^{-z}I_1(z)\). They are E-functions: the \(n!\)-normalized nonzero coefficients of \(I_s\) have form \(\binom nk/2^n\) with \(n=2k+s\), and E-functions are closed under products. Together with 1 they satisfy a rational first-order system with its only finite possible singularity at zero: \(F'=G-F,\ G'=F-(1+1/z)G\). If the real number \(aF(1)+bG(1)=c\) is algebraic, the degree-one lifting theorem applied at 1 gives polynomials \(P,Q,R\) such that \(P(1)=-c\) and \(P+QF+RG=0\) identically. Taking real parts on the positive real axis allows real coefficients. See [Frits Beukers, Annals of Mathematics 163 (2006), Theorems 1.2–1.3](https://annals.math.princeton.edu/2006/163-1/p08) and the [DLMF derivative formulas](https://dlmf.nist.gov/10.29).

The expansions of \(e^{-z}I_j(z)\) at positive infinity have descending powers \(-1/2,-3/2,\ldots\). Thus after putting \(z=t^2\), the polynomial part of \(Q(t^2)F(t^2)\) has the form \(tV(t^2)\), with a remainder tending to zero. Indeed each monomial \(z^i\) gives the finite sum of positive powers \(t^{2i-1-2k}\) followed by \(O(t^{-1})\). The same holds for \(RG\). Consequently the polynomial \(P(t^2)+t(V+W)(t^2)\) tends to zero as \(t\to+\infty\), hence is identically zero. Evaluating at \(t=1,-1\) forces \(P(1)=0\), hence \(c=0\), already ruled out by the recurrence. This proves even transcendence of every nonzero integer combination and in particular the exact irrationality input. The asymptotic formula used is [DLMF 10.40.1](https://dlmf.nist.gov/10.40#E1).

The Lean proof accepts the degree-one specialization of Beukers' theorem and the polynomial-part consequences of the two published asymptotic expansions as explicit hypotheses. It checks the parity argument, the exact reduction's H2 under those hypotheses, and the original conclusion under the same hypotheses. The analytic input theorems themselves remain on paper. The source imports the credited statement and reduction from the verified pending PR head. Reproduce in this workspace with `bash work/lean_4/CoinLimitCheck.sh`.
