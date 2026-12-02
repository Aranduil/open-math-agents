# A partial answer to MathOverflow 476529

Let C be the symmetric positive probability densities p on the line for which s ↦ log p(√s) is convex on (0,∞). If p belongs to C, then p convolved with any centered Gaussian scale-mixture density belongs to C. This includes arbitrary non-mixture p in C. The argument below concerns convolution with such a mixture. It leaves the original question for two arbitrary members of C open.

Fix a Gaussian variance t>0 and put h(u)=p(√u)exp(−u/(2t)). The logarithm of p(√u) is nonincreasing: a strictly positive chord slope for this convex function would force exponential growth in u at infinity, contradicting integrability. Consequently h is strictly decreasing, its logarithm is convex, and λ(u)=−(log h)'(u) has a nonincreasing version with λ≥1/(2t). On every compact subinterval of (0,∞) these functions have the absolute continuity needed for integration by parts.

Put I_s=∫₀∞u^(s−1)h(u)du for s≥1/2. All these moments exist. At infinity h has Gaussian (in √u) decay. At zero, u^(1/2)h(u) tends to zero by monotonicity and integrability of h(v)/√v on (0,1), and hence u^s h(u) tends to zero for all s≥1/2. Therefore

s I_s / I_(s+1) = ∫ λ(u) u^s h(u)du / I_(s+1).

The numerator on the right is normalized by I_(s+1), giving the expectation of the decreasing function λ under density u^s h/I_(s+1). Replacing s by s+1 size-biases this density by increasing u, so the expectation decreases (the covariance of u and λ is nonpositive). Hence I_(s+1)/(s I_s) is nondecreasing. In particular b_k=I_(k+1/2)/Γ(k+1/2) has nondecreasing successive ratios.

For x=√v, symmetric integration and the cosh series give

(p*φ_t)(√v) = C_t exp(−v/(2t)) F(v),   F(v)=Σ_(k≥0) a_k v^k/k!,   a_k=(4t²)^(−k) b_k,

where C_t=√π/√(2πt). This follows from Γ(k+1/2)=(2k)!√π/(4^k k!). The power series converges for every v≥0 by Gaussian damping and the density assumption. Its derivatives can be computed term-by-term. For v>0 put weights w_k=a_k v^k/(k! F(v)) and r_k=a_(k+1)/a_k. Then F'/F=Σw_k r_k, and

F''/F=Σw_k r_k r_(k+1) ≥ Σw_k r_k² ≥ (Σw_k r_k)².

This proves log-convexity. Multiplication by exp(−v/(2t)) preserves it. Finally nonnegative mixtures of log-convex functions are log-convex by Hölder's inequality, so integrating over t proves the stated Gaussian scale-mixture case. Finiteness for v>0 follows, even with arbitrarily small variances, because the convolved Gaussian densities here are symmetric and nonincreasing in |x| (by the interval layer-cake representation of symmetric decreasing functions), and their values at x>0 are bounded by 1/(2x). Convolution preserves symmetry and normalization.

For comparison Palmer, Makeig, Kreutz-Delgado, and Rao, Strong Sub- and Super-Gaussianity (2010), Theorem 4, proves closure of a larger monotonicity class M²(n) and discusses the Gaussian-mixture inclusion. https://sccn.ucsd.edu/~jason/ica2010_sg.pdf#page=7
