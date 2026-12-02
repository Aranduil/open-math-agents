# The line-bundle metric in the averaged Christoffel function

The fiberwise absolute value in [MathOverflow 478956](https://mathoverflow.net/questions/478956) requires a Hermitian metric on the ample line bundle. With any fixed continuous metric the upper exponential rate is finite. For a metric induced by a projective embedding it is at most zero. If the constant is required to depend only on the unmetrized variety, the algebraic line bundle and the measure, the proposed bound fails already on the real projective line with its usual smooth probability measure.

Write \(K=X(\mathbb R)\), using the real structure implicit in the question, and assume \(\mu(K)=1\). Write \(h\) for the fiber **norm**, so that multiplication by \(e^{-\phi}\) changes the norm rather than its square. Use its tensor powers in each degree.

## Fixed metric and an explicit upper bound

Choose \(m>0\) with \(L^m\) very ample and use the pullback of a Fubini–Study metric along the corresponding projective embedding. Its positive \(m\)-th root is a metric \(h_0\) on \(L\). For each \(x\in K\) a unit linear form on the embedding space can be chosen to attain norm one at \(x\). The resulting section \(\sigma_x\) of \(L^m\) satisfies \(|\sigma_x(x)|_{h_0^m}=1\) and \(|\sigma_x(y)|_{h_0^m}\le1\) everywhere. This is the equality case of Cauchy–Schwarz applied to a unit vector representing \(x\).

All sufficiently large powers of \(L\) are globally generated. Choose one such degree \(r\) in each residue class modulo \(m\), all above this threshold. For each of these finitely many \(r\), choose a spanning family \(t_1,\ldots,t_s\) without a common zero. By compactness, \(\max_i |t_i(x)|_{h_0^r}\) has a positive minimum and the sup norms of the \(t_i\) have a finite common maximum. Thus at every \(x\) some \(t\) has \(\sup_K|t|/|t(x)|\le C_0\), uniformly in \(r,x\). For all sufficiently large \(d\), write \(d=km+r\), \(k\ge0\), and use \(\sigma_x^k t\) as test section. It follows that \(\delta_{d,h_0}(x)\le C_0\). No regularity of the probability measure is needed. See [Stacks Project, ample invertible sheaves, Proposition 28.27.13](https://stacks.math.columbia.edu/tag/01PR).

For an arbitrary continuous \(h=e^{-\phi}h_0\) on the compact locus, the very same sections give
\[
 \delta_{d,h}(x)\le C_0e^{d(\phi(x)-\min_K\phi)},\qquad
 \limsup_{d\to\infty}\frac{\log\Delta_{d,h}}d\le\max_K\phi-\min_K\phi.
\]
Thus the comparison with a projective metric supplies a concrete geometric quantity. A constant positive upper bound as asked follows for any fixed metrized bundle, including when this oscillation is zero.

## No uniform bound over metrics

Fix \(X=\mathbb P^1\), \(L=\mathcal O(1)\), and let \(\mu\) be the usual smooth probability measure \(dt/(\pi(1+t^2))\) on the affine chart of \(\mathbb {RP}^1\). Take \(I=[-1,1]\), \(J=[2,3]\), and a smooth function \(b:\mathbb {RP}^1\to[0,1]\) equal to zero on \(I\) and to one on \(J\). It may also be extended smoothly to the complex projective line. For \(M>0\), set \(h_M=e^{-Mb}h_{\rm FS}\). A degree-\(d\) section is a polynomial \(P(t)\) of degree at most \(d\) with norm \(e^{-dMb(t)}|P(t)|(1+t^2)^{-d/2}\).

Let \(d\nu=dt/\sqrt{1-t^2}\) on \(I\). The Chebyshev polynomials \(T_k\) have pairwise orthogonal squared norms \(\pi,\pi/2,\pi/2,\ldots\) in \(L^2(\nu)\). If \(Q=\sum_{k\le D}a_kT_k\), Parseval gives \(|a_k|\le\sqrt{2/\pi}\|Q\|_{L^2(\nu)}\). The recurrence \(T_{k+2}=2tT_{k+1}-T_k\) implies \(|T_k(t)|\le7^k\) for \(|t|\le3\), by induction. Hence
\[
 \sup_{|t|\le3}|Q(t)|\le(D+1)7^D\sqrt{2/\pi}\,\|Q\|_{L^2(\nu)} .
\]
This holds for complex coefficients as well by Hermitian orthogonality (or by taking the real part after rotating the value at the chosen point). The pinned Mathlib provides the exact normalized orthogonality in [Chebyshev.Orthogonality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Orthogonality.html). The same orthogonality follows directly from \(\int_0^\pi\cos(m\theta)\cos(n\theta)\,d\theta\).

Apply this inequality to \(Q=(1-t^2)P\), \(D=d+2\). On \(I\), \((1-t^2)^{3/2}\le1\), and \(d\mu\ge dt/(2\pi)\). Therefore
\[
 \|Q\|_{L^2(\nu)}^2\le\int_I|P|^2\,dt\le 2\pi\,2^d\,\|s\|_{L^2(\mu,h_M^d)}^2 .
\]
On \(J\), \(|1-t^2|\ge3\), while the Fubini–Study weight is at most one. Every section consequently satisfies
\[
 |s(t)|_{h_M^d}\le \frac{98}{3}(d+3)
        (7\sqrt2\,e^{-M})^d\,\|s\|_{L^2(\mu,h_M^d)}\qquad(t\in J).
\]
Taking the infimum of the reciprocal, then averaging over the fixed positive-mass interval \(J\), yields
\[
 \liminf_{d\to\infty}\frac{\log\Delta_{d,h_M}}d \ge M-\log(7\sqrt2).
\]
The right side is arbitrarily large with the same \(X,L,\mu\), Riemannian volume and density. Smoothness and positivity of the density therefore do not resolve the missing metric dependence. Positivity of the *curvature* of an arbitrary metric was not assumed in the original problem.

The accompanying Lean file proves the Chebyshev growth bound for every real polynomial. It also formalizes the averaged counterexample for the fixed absolutely continuous probability giving equal mass to the arcsine probability on the first interval and uniform probability on the second. In the common affine frame a smooth Hermitian metric can have norm one on the first interval and any prescribed positive norm ρ on the second. These intervals are disjoint, and the metric extends smoothly across their complement. Lean defines the section cost as a genuine infimum over all real polynomials of degree at most d, proves its upper semicontinuity, and integrates it. For each real K, choosing ρ=exp(−K)/56 gives Δ_d ≥ exp(dK) for every d≥1. For complex polynomials, rotating the value at the evaluation point and taking real parts preserves the value there and decreases its norm. This identifies the two infima. The globally generated line-bundle construction and the smooth-density strengthening are proved above on paper. Reproduce in this workspace with `bash work/lean_4/checklean.sh work/lean_4/ChristoffelMetrics.lean`.
