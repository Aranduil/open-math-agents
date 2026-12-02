# How far can both endpoints be for A078611?

For a prime \(p>3\), consider all pairs of primes \(q<p<r\) with \(q+r=2p\). A078611 asks whether this set is nonempty for every \(p>3\). The following unconditional estimate concerns the distribution of centers. All logarithms are natural.

## The exceptional-set bound

Let \(X\) be a sufficiently large integer and \(1\le H,Y\le X^{1/3}\). Count a prime \(p\le X\) in \(B(X;H,Y)\) if at least one of the following holds.

* No pair exists with \(q\equiv r\equiv p\pmod 8\).
* Some pair has \(p-q\le H\).
* Some pair has \(q\le Y\).

There is an absolute \(\eta>0\) such that, uniformly in \(H,Y\),
\[
 B(X;H,Y)\ll \pi(\sqrt X)+X^{1-\eta}
       +\frac{XH}{(\log X)^3}
       +\frac{X\pi(Y)}{(\log X)^2}.
\]
The two size conditions range over every pair, with no congruence restriction.

**Consequences.** For each \(0<\delta<1\) there is a constant \(c_\delta>0\) such that a set of primes of lower relative density at least \(1-\delta\) has a pair in its own residue class modulo 8, and every pair at each of these centers satisfies
\[
  p-q>c_\delta(\log p)^2,\qquad
  q>c_\delta\log p\,\log\log p .
\]
Indeed, set \(H=c_\delta(\log X)^2\), \(Y=c_\delta\log X\log\log X\), rounding down. The prime number theorem gives \(\pi(Y)\sim c_\delta\log X\) for each fixed positive \(c_\delta\); both relative error terms are then \(O(c_\delta)\) with absolute implied constants. The thresholds are eventually increasing, so the bounds at \(X\) imply those at \(p\le X\). Taking instead \(H=(\log X)^2/\log\log X\) and \(Y=\log X\sqrt{\log\log X}\) gives relative density one for these two smaller thresholds simultaneously.

## Proof

We may discard \(p\le\sqrt X\). For any fixed odd \(u\bmod 16\), put \(b=u+8\bmod 16\). If \(p\equiv u\bmod 16\), then \(2p\equiv2b\bmod16\). For modulus 16 the exceptional-set theorem of M.-C. Liu and T. Zhan gives at most \(O(X^{1-\eta})\) exceptions up to \(2X\) to representation by primes both congruent to \(b\bmod16\). The map \(p\mapsto2p\) is injective. Since \(p\not\equiv b\bmod16\), this representation has distinct endpoints, both congruent to \(p\bmod8\). Sum over the eight odd residues. [Liu and Zhan, original paper](https://doi.org/10.1017/CBO9780511666179.016); [statement of the exceptional-set estimate, equation (1.2)](https://www.impan.pl/shop/publication/transaction/download/product/82349#page=1).

For the two upper bounds we use Green and Tao's Theorem 1.1 at exponent 3. For an admissible tuple of \(t\) distinct linear forms of nonzero discriminant with coefficients bounded by \(X\), their estimate implies an upper bound \(C_t\mathfrak S X/(\log X)^t\) for the number of simultaneous prime values on \(1\le n\le X\); \(\mathfrak S\) denotes its singular series. Indeed, the real part of the unweighted exponential sum is at least half the count on \(|\theta|\le 1/(10X)\), so its \(L^3\) norm is at least a constant times the count times \(X^{-1/3}\). The theorem's upper bound has a constant independent of the coefficients. [Green and Tao, Theorem 1.1](https://arxiv.org/pdf/math/0405581#page=4).

For fixed \(k=p-q\) with \(1\le k\le H\), the forms are \(p-k,p,p+k\). To give them positive constant terms one may take \(n=p-k-1\). Modulo a prime \(\ell>3\) they have three distinct roots when \(\ell\nmid k\), giving a local factor at most 1. When \(\ell\mid k\) there is one root, giving \( (1-1/\ell)^{-2}\). The factors at 2 and 3 are bounded absolutely. A nonadmissible tuple forces an endpoint or center to be 2 or 3, which is impossible for \(p>\sqrt X\) and \(k\le X^{1/3}\) once \(X\) is large. Thus the relevant singular series is bounded by an absolute constant times
\[
 g(k)=\prod_{\ell\mid k,\,\ell>3}(1-1/\ell)^{-2}.
\]
Write \(a_\ell=(1-1/\ell)^{-2}-1=O(1/\ell)\) for primes \(\ell>3\). Expanding the product and using \(\lfloor H/d\rfloor\le H/d\) for squarefree divisors gives
\[
  \sum_{k\le H}g(k)\le H\prod_{\ell>3}(1+a_\ell/\ell)\ll H .
\]
The Euler product converges since \(\sum_\ell\ell^{-2}<\infty\). Summing the uniform three-form bound gives \(O(XH/(\log X)^3)\).

For fixed odd prime \(q\le Y\), apply the two-form bound to \(p,2p-q\), with variable \(n=p-q\). At primes \(\ell\nmid 2q\) the two roots are distinct and the local factor is at most 1. At \(\ell=q\) the factor is \(q/(q-1)\le3/2\), and at 2 it is 2. Thus the singular series is bounded uniformly in \(q\). If \(q=2\), the other endpoint is even and exceeds 2. Summing over the remaining primes \(q\le Y\) gives \(O(X\pi(Y)/(\log X)^2)\). The union bound proves the estimate.

## Formal verification and the open case

This density estimate is an analytic proof. The accompanying Lean archive checks a different quantitative result, at least \(X^{1-\varepsilon}\) centers for arbitrarily large \(X\) at each fixed logarithmic threshold, with its published analytic inputs explicit in the theorem statement. It also contains an unconditional finite certificate through \(p=8\,388\,608\) and a conditional reduction for the remaining primes. The pointwise hypotheses in that reduction remain open. [Upstream Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/183962).