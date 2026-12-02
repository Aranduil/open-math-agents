# The expected prime-only mean in MathOverflow 401855

Roland Bacher defines α(p)=(log p)²Σ_{q prime, q≠p}(p−q)⁻². Write A(X)=Σ_{p≤X}α(p)/π(X). Assuming the Hardy–Littlewood prime-pair asymptotic for each fixed even gap, one obtains

A(X) ~ (π²/3) ArtinConstant · log X.

Thus the finite unnormalized prime-only limit asked about in the source is incompatible even with the usual quantitative twin-prime conjecture. The proposed coefficient is about 1.23027. Relative to the coefficient π²/3 in the all-integer average, the factor is Artin's constant, about 0.373956.

**A single gap suffices for divergence.** Let T(M,X) count p with M≤p≤X and both p,p+2 prime. Each contributes at least (log M)²/4, using only the neighbor p+2. Hence Σ_{p≤X}α(p) ≥ T(M,X)(log M)²/4. The quantitative twin-prime conjecture gives T(X/2,X) asymptotic to a positive constant times X/(log X)². With the prime number theorem the lower bound for A(X) grows proportionally to log X. Conversely boundedness of A(X) would imply T(X/2,X)=O(X/(log X)³), and summation over dyadic intervals gives the same order bound up to X. The accompanying Lean file proves the exact finite lower bound using the canonical α and the resulting general divergence implication; it assumes no prime-pair theorem.

**All fixed gaps give the coefficient.** For nonzero integral h put B_h(X)=X⁻¹ Σ_{p≤X, p+h prime} (log p)². For each fixed h, partial summation under the Hardy–Littlewood pair asymptotic gives B_h(X)→S(h). For odd h the limit vanishes, and for h=±2k one has S(h)=2C₂∏_{r|k, r odd prime}(r−1)/(r−2), with twin-prime constant C₂=∏_{r>2}(1−1/(r−1)²). Siebert's unconditional uniform upper-bound sieve, applied to the smaller prime for negative shifts, gives B_h(X) bounded by a constant times ∏_{r|h, r>2}(r−1)/(r−2) for even h. For odd h at least one of a pair is 2, giving a uniform O(1) bound. After division by h² this is summable by the Euler product below, justifying dominated convergence in both directions. The original source includes primes q>X; positive h includes them here. The prime number theorem then gives

A(X)/log X → Σ_{h≠0} S(h)/h² = C₂ ζ(2) ∏_{r>2} (1+1/(r²(r−2))).

At each odd prime the factors from C₂ and the last product combine to 1−1/[r(r−1)]. The missing factor at r=2 in Artin's product is 1/2, so the value equals 2ζ(2) ArtinConstant.

Terry Tao's comment on the original question identified the prime-pair correlation approach. https://mathoverflow.net/questions/401855/#comment1027242_401855

The uniform sieve input is H. Siebert, Montgomery's weighted sieve for dimension two, Monatshefte für Mathematik 82 (1976), 327–336. https://doi.org/10.1007/BF01351768
