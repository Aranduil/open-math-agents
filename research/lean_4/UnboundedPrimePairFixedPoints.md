# Fixed points of the Bézout prime-pair map have unbounded gaps

For distinct primes \(p<q\), let \(f(p,q)\) be the first two primes in
\[
A(p,q)=\{m+n:mp+nq=1,\ m,n\in\mathbb Z\}.
\]
The 2013 MathOverflow question asks whether every orbit eventually repeats. The following theorem gives an infinite family of fixed points. [Original question](https://mathoverflow.net/questions/139058/does-the-given-operation-on-pairs-of-primes-always-repeat)

**Theorem.** For every \(K\), there exist primes \(p<q\) such that \(q-p\ge K\) and \(f(p,q)=(p,q)\). One can arrange that \(p\equiv q\equiv1\bmod(q-p)\).

Choose a 50-element set \(S\) of positive integers such that \(b-a\mid a\) for any \(a<b\) in \(S\). Such sets exist at every finite cardinality. Start with the empty set. From \(S\), choose a positive \(M\) divisible by all its entries and their positive differences, and use \(\{M\}\cup(M+S)\). For a pair \(M,M+a\), the difference \(a\) divides \(M\). For a pair \(M+a,M+b\), the old difference \(b-a\) divides both \(M\) and \(a\).

For every positive \(c\le\max S\) outside \(S\), choose a distinct prime \(\ell_c>\max S\) and impose \(n\equiv-c^{-1}\pmod{\ell_c}\). The Chinese remainder theorem yields an arithmetic progression \(n=Lt+r\) meeting all these congruences. For sufficiently large \(t\), all the corresponding \(cn+1\) are composite.

The fifty linear forms \(a(Lt+r)+1\), \(a\in S\), are admissible and pairwise nonproportional. At any prime dividing \(L\), none vanishes: at \(\ell_c\), vanishing would require \(a\equiv c\bmod\ell_c\), which would imply \(a=c\). At any prime coprime to \(L\), choose \(t\) so \(Lt+r\equiv0\) at that prime. For distinct \(a,b\), the determinant of their linear coefficients and constants is \(L(a-b)\ne0\).

The theorem \(\mathrm{DHL}^{*}(50;2)\) gives arbitrarily large \(t\) for which at least two of these forms are prime. This is the general linear-forms version of the Polymath8b bound, proved explicitly in Appendix A of Kevin Ford's paper. [Ford, *Solutions of \(\phi(n)=\phi(n+k)\) and \(\sigma(n)=\sigma(n+k)\)*](https://doi.org/10.1093/imrn/rnaa218)

For such \(t\), let \(a<b\) be the first two slopes in \(S\) giving primes \(p=an+1\) and \(q=bn+1\). Every prime of the form \(cn+1\) up to \(q\) occurs for one of these two slopes. Put \(d=(b-a)n\). Since \(b-a\mid a\), we have \(p\equiv q\equiv1\bmod d\). The progression \(1\bmod d\) lies in \(1\bmod n\), so its first two primes are precisely \(p,q\). The Bézout equation gives \(s\in A(p,q)\) exactly when \(sp\equiv1\bmod d\). As \(p\equiv1\bmod d\), the map selects this same pair. Finally \(d\ge n\), which proves the theorem.

The companion Lean file proves the full implication from \(\mathrm{DHL}^{*}(50;2)\) to the displayed theorem for the project’s definition of \(f\), including the construction of the slopes, the congruence sieve, admissibility and the least-prime argument. The external prime-cluster theorem supplies the single published input. Universal orbit repetition and the desk’s universal dyadic bound remain open.
