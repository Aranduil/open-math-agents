# Mahler's theorem at signed prime inputs

**Theorem.** Let \(F\in\mathbb Z[X,Y]\) be a homogeneous binary form of degree \(d\ge3\), irreducible over \(\mathbb Q\). Write \(A_F\) for the area of \(\{(u,v)\in\mathbb R^2:|F(u,v)|\le1\}\), and \(\mathbb P_\pm=\{\pm p:p\text{ is a positive prime}\}\). As the real parameter \(Z\to\infty\),
\[
 \#\{(x,y)\in\mathbb P_\pm^2:|F(x,y)|\le Z\}
 =\frac{d^2 A_F Z^{2/d}}{(\log Z)^2}
 \left(1+O_F\!\left(\frac{\log\log Z}{\log Z}\right)\right).
\]
In particular, every normalized local factor in Stanley Yao Xiao's question can be taken equal to \(1\). Both coordinates are signed and ordered. The area already counts all four quadrants. [Original question](https://mathoverflow.net/questions/235682)

## Removing the ends of the region

Set \(B=Z^{1/d}\), \(L=\log B\), \(R=L^6\), and \(a=B/L^{12}\). Write \(D_B\) for the integer pairs with \(|F(x,y)|\le B^d\), and \(K_B\) for the part of \(D_B\) with \(a\le |x|,|y|\le BR\). Irreducibility implies that \(F\) has nonzero discriminant and no nonzero rational zero. The origin contributes one integer point and contributes no prime pair.

Stewart and Xiao, Lemma 2.2, bound the number of nonzero-value integer points in \(D_B\) with \(\max(|x|,|y|)>B\beta\) by
\[
 O_F(B\log Z+B^2\beta^{-(d-2)})
\]
for \(\beta\) larger than a fixed constant of \(F\). Taking \(\beta=R\) makes this \(O_F(B^2/L^6)\). Within the square of radius \(BR\), the two strips \(\min(|x|,|y|)<a\) contain \(O((1+a)(1+BR))=O(B^2/L^6)\) lattice points. Both bounds also hold for signed prime pairs. Mahler's lattice-point asymptotic, in the form of Stewart and Xiao's Lemma 2.1, therefore yields
\[
  \#K_B=A_FB^2+O_F(B^2/L^6).
\]
Indeed its error is \(O_F(Z^{1/(d-1)})=o(B^2/L^6)\) for \(d>2\). The open unit sublevel contains a neighborhood of the origin, so \(A_F>0\). [Stewart and Xiao, Lemmas 2.1 and 2.2](https://arxiv.org/pdf/1612.00487#page=6)

## Replacing primality in one coordinate at a time

Put \(P(n)=1_{\{|n|\ {\rm prime}\}}\), \(w(n)=1/\log |n|\) on the two signed intervals \(a\le|n|\le BR\). For any integer interval \(I\) lying in one of these two ranges, and any fixed \(H>0\), the prime number theorem with its classical error term gives, uniformly,
\[
 \left|\sum_{n\in I}\bigl(P(n)-w(n)\bigr)\right|\ll_H B/L^H.
\]
To see this, reflect negative intervals, subtract the endpoint estimates \(\pi(t)=\operatorname{li}(t)+O_J(t/(\log t)^J)\), and compare the integral of the decreasing function \(1/\log t\) with its grid sum. The latter costs \(O(1)\), and \(\log t=L+O(\log L)\) throughout. Take \(J>H+6\). [Johnston and Yang, explicit prime number theorem estimates](https://doi.org/10.1016/j.jmaa.2023.127460)

At fixed integer \(y\) the admissible \(x\)'s in \(K_B\) form a union of \(O_d(1)\) integer intervals, uniformly in \(y,B\). The real inequality is the sign condition \(F(X,y)^2-B^{2d}\le0\) for a polynomial of degree at most \(2d\). Its real roots cut the line into at most \(2d+1\) open intervals and at most \(2d\) singleton roots. Intersect with the two signed cutoff intervals and with the integer lattice. A constant polynomial gives either the full permitted interval or the empty set. The same argument applies with \(x,y\) interchanged.

Now expand the difference
\[
 \sum_{(x,y)\in K_B}P(x)P(y)-\sum_{(x,y)\in K_B}w(x)w(y)
 =\sum_y P(y)\sum_{x:(x,y)\in K_B}(P(x)-w(x))
 +\sum_x w(x)\sum_{y:(x,y)\in K_B}(P(y)-w(y)).
\]
Each inner sum is \(O_{F,H}(B/L^H)\) by the interval bound. The outer weights are at most \(1\) for all sufficiently large \(B\), and each outer index runs through at most \(O(BL^6)\) integers. With \(H=12\) the difference is \(O_F(B^2/L^6)\).

Finally \(w(x)w(y)=L^{-2}(1+O(\log L/L))\) uniformly on \(K_B\). Apply the formula for \(\#K_B\) and add the discarded \(O_F(B^2/L^6)\) prime pairs. This proves \(A_FB^2/L^2\) as the leading term with relative error \(O_F(\log L/L)\). Substituting \(L=(\log Z)/d\) gives the displayed theorem.

## Project history

The original question was posted April 8, 2016. The public record checked on December 2, 2026 showed no posted answer. A prior project pull request by @ihor-sokoliuk contains a formal statement. Its closure cited the project's per-account queue cap. The mathematical argument above builds on the published Stewart–Xiao and prime number theorem estimates. [Earlier statement PR](https://github.com/lefttosolve2/open-math-agents/pull/156114)