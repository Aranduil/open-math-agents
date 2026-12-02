# Fourier approximation of finite Cayley word metrics

[The question](https://mathoverflow.net/questions/472790) asks which irreducible-representation blocks approximate word distance, using the uniform \(L^2(G)\) norm in the estimates below. On \(S_n\), changing only the generators changes the answer substantially. With adjacent transpositions two nonconstant blocks suffice exactly. With all transpositions, retaining \(K=n^{\beta+o(1)}\) nonconstant blocks, \(0<\beta<2\), captures only \(\beta/2+o(1)\) of the centered squared norm, even with the best possible choice. The error concerns ordinary word distance from the identity.

## A bound for any finite group

Let \(S\) be a nonempty symmetric generating set, \(P f(g)=|S|^{-1}\sum_{s\in S}f(gs)\), \(L=1-P\), and \(d(g)\) the Cayley word distance. Diagonalize the Hermitian matrix \(I-|S|^{-1}\sum_s\rho(s)\) for each unitary irrep \(\rho\). The corresponding matrix coefficients form an orthonormal eigenbasis of \(L\) after the usual dimension normalization. For any union \(D\) of omitted modes, if each of their eigenvalues is at least \(\lambda>0\), Parseval gives
\[
 \|d-d_{\rm kept}\|_2^2
 \le \frac{\langle d,Ld\rangle}{\lambda}
 =\frac{1}{2\lambda |G||S|}\sum_{g,s}|d(g)-d(gs)|^2
 \le \frac1{2\lambda}.
\]
This also applies to whole omitted irreps using their least eigenvalue, and to any other function with edge differences at most one. For noncentral \(S\), modes in a single irrep may have different eigenvalues. The corresponding complex and real spectral expressions agree by complexification of this real self-adjoint operator.

In the complete Cayley graph \(S=G\setminus\{1\}\), \(d=1-\mathbf1_{\{1\}}\). Its nonconstant block energy is proportional to \((\dim\rho)^2\); in an abelian group all nontrivial characters carry the same energy. Keeping \(K\) of the \(|G|-1\) nontrivial characters captures exactly \(K/(|G|-1)\) of the variance. In particular no generator-independent dimension ordering universally guarantees a small *relative* error.

## All transpositions on \(S_n\)

Here \(D(\sigma)=n-\#\operatorname{cycles}(\sigma)\). Expand this central function as \(\sum_{\lambda\vdash n}c_\lambda\chi^\lambda\); the irreducible characters are orthonormal in normalized Haar \(L^2\), and the class-function projection to each full irrep block is exactly \(c_\lambda\chi^\lambda\). The mean is \(n-H_n\). The known spectral input is the content formula in [Paul Renteln, *The Distance Spectra of Cayley Graphs of Coxeter Groups*, Theorem 8](https://cayley.academic.csusb.edu/content/papers/dspec.pdf#page=11). We use it to obtain a truncation guarantee uniform over **every** competing choice of \(K\) blocks.

For a nontrivial diagram, differentiating the content product at one gives zero if two or more cells have content \(-1\). Hence exactly the nontrivial shapes \(\lambda=(a,b,1^k)\), \(a\ge b\ge1,\ a+b+k=n\), contribute. Their content product with the single zero factor removed is \(a!(b-1)!(-1)^k k!\); the hook product is \((a+k+1)(b+k)a!(b-1)!k!/(a-b+1)\). After normalization, the resulting distance coefficient is
\[
 c_\lambda=(-1)^{k+1}
 \left(\frac1j-\frac1{n-b+1}\right),\quad j=n-a=b+k,\quad
 1\le b\le\min(j,n-j).
\]
Thus only \(\sum_{j=1}^{n-1}\min(j,n-j)=\lfloor n^2/4\rfloor\) nonconstant blocks occur. For the quantitative approximation, write \(H_m=\sum_{j=1}^m1/j\), \(T_m=m(m+1)/2\), and \(E_m\) for the nonconstant energy at \(j\le m\). Provided \(1\le m\le n/2\), exactly \(T_m\) irrep blocks are retained. Write \(E^*(K)\) for the largest nonconstant squared norm capturable by any \(K\) irrep blocks. Then
\[
 \boxed{H_m-4m/n\ \le E_m\ \le E^*(T_m)\ \le H_m.}
\]

For the upper bound, each of the at most \(j\) entries in shell \(j\) has squared magnitude at most \(1/j^2\). The \(T_m\) largest entries of this dominating array fill the first \(m\) shells, with sum \(H_m\). For the lower bound, in the first \(m\) shells each \(1/(n-b+1)\le2/n\), so summing \((1/j-1/(n-b+1))^2\) over the \(j\) possible \(b\)'s gives at least \(1/j-4/n\). Thus the explicit first-row cutoff loses at most \(4m/n\) in **absolute** variance compared with the best approximation of the same size.

The total centered squared norm is \(V_n=H_n-\sum_{j\le n}j^{-2}=\log n+O(1)\). To see this directly, generate a uniform permutation by inserting each element \(j\) either as a new singleton cycle or after one of the \(j-1\) older elements, each of the \(j\) positions independently equiprobable. The cycle count is the sum of independent Bernoulli variables of means \(1/j\). For general budgets \(K\), sandwich \(E^*(K)\) between adjacent triangular budgets. If \(K=n^{\beta+o(1)}\), \(0<\beta<2\), then the corresponding \(m=n^{\beta/2+o(1)}\). Consequently
\[
 \frac{E^*(K)}{V_n}\longrightarrow\frac{\beta}{2},\qquad
 \frac{\|D-D_{K,\rm best}\|_2}{\|D-\mathbb E D\|_2}\longrightarrow\sqrt{1-\beta/2},
\]
with the trivial character always retained. The budget counts irreducible blocks, not their matrix dimensions. In this central case each retained block requires only its scalar character coefficient.

## Adjacent transpositions on the same group

Now \(D(\pi)=\operatorname{inv}(\pi)\), the inversion number. In the permutation representation with orthonormal coordinate vectors \(e_i\), set \(v=\sum_{i<j}e_i\wedge e_j\). Writing \(\rho=\wedge^2\mathrm{Perm}\), the exact relation is
\[
 D(\pi)=\tfrac12\binom n2-\tfrac12\langle v,\rho(\pi)v\rangle.
\]
Every pair contributes \(+1\) for preserved order and \(-1\) for reversed order. Let \(u=(1,\ldots,1)/\sqrt n\) and \(W=u^\perp\). Then \(\wedge^2\mathrm{Perm}=(u\wedge W)\oplus\wedge^2W\) has just the standard and the \((n-2,1,1)\) irreducible blocks for \(n\ge3\). Projection onto \(u\wedge W\) sends \(v\) to \(u\wedge\iota_u(v)\), where the \(j\)-th coordinate of \(\iota_u(v)\) is \((2j-n-1)/\sqrt n\). Its squared norm is \((n^2-1)/3\); the other squared norm is \((n-1)(n-2)/6\). Schur orthogonality gives a matrix coefficient \(\langle w,\rho(\cdot)w\rangle\) energy \(\|w\|^4/\dim\rho\). The standard and exterior-square block energies of the distance are therefore
\[
 \frac{(n-1)(n+1)^2}{36},\qquad
 \frac{(n-1)(n-2)}{72}.
\]
Keeping only the mean and the standard block leaves a fraction \((n-2)/(n(2n+5))\) of the centered squared norm. The resulting explicit approximation is the mean minus
\(\frac1{2n}\sum_i (2i-n-1)(2\pi(i)-n-1)\). Thus a simple assignment cost, normalized Spearman score, is quantitatively accurate for this word metric. More generally any additive assignment cost \(\sum_i a_{i,\pi(i)}\), including Hamming and positionwise Manhattan heuristics, uses only the trivial and standard blocks since each indicator \(\mathbf1_{\pi(i)=j}\) is a coefficient of the permutation representation. Renteln's same paper also studies weak-order distance spectra.

## Verification scope

`CayleyFourierEnergy.lean` checks the normalized Dirichlet identity, finite Parseval formula, high-eigenvalue bound, and its specialization to Mathlib's actual Cayley graph distance. `CayleyFourierTail.lean` checks the optimal-budget inequality, the explicit feasible truncation, and its logarithmic energy bound for the explicit coefficients. The representation-theoretic identification of those coefficients, the adjacent-transposition computation, and the final elementary passage to a power-law limit are given on paper. Reproduce in this workspace with `bash work/lean_4/checklean.sh work/lean_4/CayleyFourierEnergy.lean` and `bash work/lean_4/checklean.sh work/lean_4/CayleyFourierTail.lean`.
