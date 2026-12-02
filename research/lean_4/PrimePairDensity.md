# Almost all primes have many A337121 representations

For an odd prime \(q\), let \(A(q)\) count pairs of odd primes \(p_2<p_1<q\) satisfying \(q=p_1+p_2-M(p_1-p_2)\), where \(M(d)\) is the largest odd prime factor of \(d\), with value 1 for a power of 2. Thus \(A(p_n)\) is A337121 at the \(n\)-th prime. The OEIS conjecture asks for positivity at every prime \(q\ge7\). [OEIS A337121](https://oeis.org/A337121)

**Theorem.** There are absolute constants \(b,c>0\) such that, for all sufficiently large \(X\),
\[
\#\{q\le X:\ q\text{ prime},\ A(q)<bq/(\log q)^3\}
\ \ll\ \frac{X}{\log X\,(\log\log X)^c}.
\]
In particular, the conjectured positivity holds for a set of primes of relative density one. The exceptional-set bound allows infinitely many exceptions.

## The prime configurations

Let \(I=[4N,5N]\), \(J=[17N/10,19N/10]\), and write \(V=|J|=N/5\) for its real length. Integer sums below run over the lattice points of the indicated intervals. For \(q\in I,\ t\in J\), set
\[
p_2=t,\qquad r=q-2t,\qquad p_1=2q-3t.
\]
We have \(q/3<t<q/2\), so \(r>0\) and \(p_2<p_1<q\). If \(t,r,p_1\) are primes, then all three are odd for sufficiently large \(N\). Also \(p_1-p_2=2r\) and \(p_1+p_2-r=q\). Every such \(t\) supplies a distinct pair counted by \(A(q)\).

Let \(\lambda(m)=\log m\) when \(m\) is prime and \(0\) otherwise. Write
\[
T(q)=\sum_{t\in J}\lambda(t)\lambda(q-2t)\lambda(2q-3t).
\]
Since all three forms are positive and smaller than \(q\), \(A(q)\ge T(q)/(\log q)^3\).

## The local factors of both moments

Apply the quantitative finite-complexity linear-forms theorem to the following three systems on \(I\), \(I\times J\) and \(I\times J\times J\), respectively.
\[
(q),\qquad (q,t,q-2t,2q-3t),\qquad
(q,t,q-2t,2q-3t,u,q-2u,2q-3u).
\]
In each system the coefficient vectors are pairwise nonproportional over \(\mathbb Q\). The boxes are convex, the coefficients are fixed and every displayed form is positive there. Replacing the theorem's von Mangoldt function by \(\lambda\) changes each \(d\)-dimensional sum by \(O(N^{d-1/2}(\log N)^{O(1)})\). Indeed, there are \(O(\sqrt N\log N)\) proper prime powers of size \(O(N)\), each fiber of a nonzero linear form contains \(O(N^{d-1})\) points of the box, and the product of weights is polylogarithmic. [Tao and Teräväinen, Theorem 1.6](https://arxiv.org/pdf/2107.02158#page=5)

At a prime \(\ell\), the local factor for \(q\) alone is one. Conditional on \(q\ne0\bmod\ell\), scaling \(t\) by \(q^{-1}\) turns the three local restrictions into the nonvanishing of \(v,\ 1-2v,\ 2-3v\). Their normalized local factor is
\[
g_2=4,\qquad g_3=\frac98,\qquad
g_\ell=\frac{1-3/\ell}{(1-1/\ell)^3}\quad(\ell\ge5).
\]
Indeed, there is one allowed residue at each of 2 and 3. At \(\ell\ge5\) the excluded residues \(0,1/2,2/3\) are distinct. The two moment variables \(t,u\) are independent modulo \(\ell\) once \(q\) is fixed. Their conditional local factors are constant over nonzero \(q\). Hence the local factors of the three systems are \(1,g_\ell,g_\ell^2\). The product \(G=\prod_\ell g_\ell\) is strictly positive and converges, since the factors at \(\ell\ge5\) equal \(1+O(\ell^{-2})\).

## Bounding the exceptional set

For some \(c>0\), put \(E=(\log\log N)^{-c}\), taking the smallest exponent from the three applications of the theorem. Their conclusions are
\[
\begin{aligned}
\sum_{q\in I}\lambda(q)&=N+O(NE),\\
\sum_{q\in I}\lambda(q)T(q)&=NVG+O(N^2E),\\
\sum_{q\in I}\lambda(q)T(q)^2&=NV^2G^2+O(N^3E).
\end{aligned}
\]
The main terms cancel in the centered second moment, yielding
\[
\sum_{q\in I}\lambda(q)(T(q)-VG)^2\ll N^3E.
\]
A prime in \(I\) with \(T(q)<VG/2\) contributes \(\gg N^2\log N\). There are \(O(NE/\log N)\) such primes. All other primes in \(I\) satisfy \(A(q)\ge Gq/(50(\log q)^3)\), since \(VG/2=GN/10\) and \(q\le5N\). Finally cover \([\sqrt X,X]\) by successive intervals with endpoint ratio \(5/4\) and sum the bounds geometrically. The logarithmic factors on this range are comparable to those at \(X\), and the \(O(\sqrt X)\) smaller integers fit the bound. This proves the theorem.
