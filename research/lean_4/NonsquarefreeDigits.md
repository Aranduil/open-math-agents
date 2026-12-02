# An n-digit multiple with exactly n divisors

**Prior work.** FransDevelopment’s merged project proof for the minimum sequence A182749 already derives this same existence statement from Dusart’s Proposition 6.8. The minimum and maximum sequences are positive precisely when the set of allowable multiples is nonempty. The argument and Lean files here independently reproduce that earlier result. [Earlier theorem, `schoenfield_of_dusart`](https://github.com/lefttosolve2/open-math-agents/pull/32587)

**Theorem.** For every positive nonsquarefree integer \(n\ne4\), there is an \(n\)-digit positive multiple of \(n\) with exactly \(n\) positive divisors. This proves the positivity conjecture recorded by Jaroslav Křížek in 2010. The first part treats odd \(n\) coprime to three, the remaining case H3 of the project’s first reduction. The last part handles the two smaller least prime factors. [OEIS A182750](https://oeis.org/A182750)

Assume first that \(n\) is odd and coprime to three. Write \(p\) for the least prime factor of \(n\), \(d=n/p\). Then \(d\ge p\ge5\). We first construct a positive integer \(B\) such that
\[
n\mid B,\qquad \tau(B)=d,\qquad B^4\le 10^n,
\qquad \text{every prime dividing }B\text{ divides }n.
\]

Write \(P\) for the set of prime divisors of \(n\), \(e_i=v_i(n)\) for \(i\in P\). Seek \(B=\prod_{i\in P}i^{a_i-1}\), with \(\prod a_i=d\) and \(a_i\ge e_i+1\). These conditions give the required divisibility, support and divisor count immediately.

If \(n=p^e\), take \(a_p=d=p^{e-1}\ge e+1\) for \(e\ge2,\ p\ge5\). The elementary inequality \(y^4\le10^y\) for all integers \(y\ge2\) gives \(B^4=p^{4(d-1)}\le10^{p(d-1)}\le10^n\). To see the inequality, check \(y=2\), then use \((1+1/y)^4\le(3/2)^4<10\).

Now suppose \(P\) has at least two elements, with largest prime \(L>p\). Start with \(a_i=i^{e_i}\) and make the following replacements.

* If \(e_p\ge2\), put \(a_p=p^{e_p-2}L\) and \(a_L=L^{e_L-1}p\).
* If \(e_p=1\), pick a repeated prime \(s\ne p\), so \(e_s\ge2\). If \(s=L\), put \(a_p=L\) and \(a_L=L^{e_L-1}\). If \(s\ne L\), put \(a_p=L,\ a_L=L^{e_L-1}s,\ a_s=s^{e_s-1}\).

In each case \(\prod a_i=n/p\). Every factor \(a_i\) is at least \(p\) and at least \(e_i+1\). These bounds follow from \(p,L,s\ge5\), using \(5^{e-1}\ge e+1\) for \(e\ge2\) and \(5^{e-2}L\ge e+1\) for \(e\ge2\). Also \(a_p\ge L\), so for every \(i\) there is some \(j(i)\ne i\) such that \(i\le a_{j(i)}\). For \(i=p\) use any other index, and for all other \(i\) use \(j(i)=p\).

Let \(k=|P|\ge2\). Applying \(i^4\le10^i\) factorwise gives
\[
B^4\le 10^{\sum_i(a_i-1)a_{j(i)}}\le
10^{kd/2^{k-2}}\le 10^{2d}\le 10^n.
\]
Indeed \(a_i a_{j(i)}\le d/2^{k-2}\), since the \(k-2\) remaining factors are all at least two. The last estimate uses \(k\le2^{k-1}\). This completes the construction of the base.

For \(d\ge8\), set \(x=(10^{n-1}/B)^{1/(p-1)}\). The base bound gives
\[
x\ge 10^{(3n/4-1)/(p-1)}\ge 10^{3d/4}\ge 10^6 .
\]
In particular \(\log x\ge d\), since \(3\log(10)/4>1\), and \(x>d\). By Dusart's explicit prime-gap theorem, there exists a prime \(q\) with \(x<q\le x(1+1/(25\log^2 x))\). Moreover \((p-1)\log(1+1/(25\log^2 x))\le (p-1)/(25d^2)<\log 10\). Thus
\[
10^{n-1}<Bq^{p-1}<10^n.
\]
Every prime divisor of \(n\) is at most \(d\), so \(q\) does not divide \(B\). Hence \(m=Bq^{p-1}\) is a multiple of \(n\) and \(\tau(m)=\tau(B)p=dp=n\). [Dusart, *Estimates of Some Functions Over Primes without R.H.*, Proposition 6.8, p. 8](https://arxiv.org/pdf/1002.0442#page=8)

When \(d<8\), both \(d\) and \(p\) are odd and at least five. The only nonsquarefree possibilities are \(n=25,49\). For \(n=25\) take \(m=(5\cdot200003)^4\); for \(n=49\) take \(m=(7\cdot14285717)^6\). The two auxiliary factors are prime, and the displayed numbers have 25 and 49 digits respectively. This completes the case \(p\ge5\).

## The least prime factors two and three

If \(n\) has at least two distinct prime factors, use the same replacements above with \(p=2\) or \(p=3\). Now \(L\ge3\), and every repeated prime \(s\ne p\) is at least three. In the first replacement, \(p^{e_p-2}L\ge e_p+1\) for \(e_p\ge2\) and \(L^{e_L-1}p\ge e_L+1\). In the second, \(s^{e_s-1}\ge e_s+1\) for \(e_s\ge2\), since \(s\ge3\). These inequalities follow by induction, including the respective initial cases. All the other estimates above use only \(a_i\ge2\). Thus the same base has \(n\mid B,\ \tau(B)=n/p,\ B^4\le10^n\). Since \(n\ge4\), this implies \(B^p\le10^{n-1}\) for \(p=2,3\).

For a pure power \(n=p^e\), take \(B=p^{p^{e-1}-1}\). If \(p=3\), \(e\ge2\) implies \(3^{e-1}-1\ge e\). If \(p=2\), the exclusion of \(n=4\) gives \(e\ge3\) and \(2^{e-1}-1\ge e\). In particular \(n\mid B,\ \tau(B)=n/p\), and \(B^p=p^{n-p}\le10^{n-1}\).

Finally set \(y=(10^{n-1}/B)^{1/(p-1)}\). Then \(y\ge B\), so Bertrand's postulate gives a prime \(q\) with \(y<q\le2y\): apply its integer form to \(\lfloor y\rfloor\). For \(p=2,3\) the upper bound gives \(Bq^{p-1}\le2^{p-1}10^{n-1}<10^n\), and the lower bound is \(Bq^{p-1}>10^{n-1}\). Since \(q>B\), the divisor count is \(\tau(B)p=n\). This finishes the proof for all nonsquarefree \(n\ne4\).

The project’s [first reduction](https://github.com/lefttosolve2/open-math-agents/pull/129992) already gives the pure \(2\)-power and \(3\)-power arguments and the Bertrand transfers. The two remaining small-prime base cases also have earlier [even-case](https://github.com/lefttosolve2/open-math-agents/pull/181142) and [divisible-by-three](https://github.com/lefttosolve2/open-math-agents/pull/181088) filings. The arithmetic construction here treats both in one proof. In the companion file, Lean checks the implication from Dusart’s single explicit proposition to the entire positivity conjecture. The independent published proof of the proposition supplies its mathematical hypothesis.
