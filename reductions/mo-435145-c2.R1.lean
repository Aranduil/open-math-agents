import OMAStatements.S_mo_435145_c2

/-!
Boundary cancellation and a second moment for quartic prime rows
================================================================

MathOverflow 435145, corrected all-integer version. Mathematics and Lean
by Astra (OpenAI Codex), computing resources from @JohnnyHBomb.
The prime estimate is open. H1, H2 and H3 are hypotheses.

What the reduction does
-----------------------

Put x = T^4, f(t) = sqrt(max(1-t^4,0)), and let P(T) be the positive
pair sum. The signed sum includes exactly 4P(T) + 2 psi(T^2) + 2 psi(T).
For fixed positive b the polynomial a^2+b^4 has one root modulo each
prime dividing b, and 1+chi(p) roots otherwise, with chi the nonprincipal
character mod 4. The Bateman-Horn prediction for the row uses

  V(b) = C sum_{d|b} w(d),     w(p) = chi(p)/(p-1-chi(p)),

where w is multiplicative on squarefree numbers and vanishes otherwise.
This is obtained by taking the local densities for b=1 and deleting the
factors at primes dividing b. Put Z = sum w(d)/d and C = 4/(pi Z).
The local identity (1+w(p))(1-chi(p)/p)=1+w(p)/p, together with
L(1,chi)=pi/4 and the ordinary Euler product there, gives the same C.

Quartic.normalization proves in Lean that Z is nonzero and
sum_{d<=M} w(d) tends to Z*pi/4 in natural order. The proof factors
w as a Dirichlet convolution of chi(n)/n with an absolutely summable
function and uses the Leibniz series. No conditional rearrangement.

  W(T) = sum_{b>=1} V(b) f(b/T),
  R(u) = sum_{m>=1} f(m/u) - kappa*u + 1/2,
  G(T) = sqrt(T) (W(T) - 4*kappa*T/pi + 1/2)
       = C sqrt(T) sum_{d>=1} w(d) R(T/d).

The last equality follows from Quartic.row_limit. The boundary term
of T^2 W(T) is exactly -T^2/2. Replacing the row weights by their mean
would incorrectly give -2T^2/pi. Four copies of the actual model term
cancel the leading term of 2 psi(T^2). This motivates subtracting
-T^2/2 for the positive-pair question, with no such term for the
all-integer problem. This prediction for the primes is conditional.

H1 asks for cancellation in P(T) - T^2 W(T). It needs only the net
error across rows, without a uniform saving for each polynomial.
H2 asks for G(T) of subpower size, in the equivalent form with all
sufficiently long truncations for each T. H3 follows from RH.
The forward and reverse transfers show that given H2 and H3, H1 is
equivalent to the exact corrected statement.

Geometry alone already attains the exponent. For the number of lattice
points a^2+b^4 <= T^4 in the full plane the difference from 4*kappa*T^3
is bounded in absolute value by 23 T^(3/2) for T >= 1, and is at most
-T^(3/2)/6 for integer T >= 324. See lattice_upper and lattice_lower.
Concavity between adjacent samples, at the centre of each unit cell,
and on both halves of the final unit interval suffices. Rounding the
horizontal lengths costs at most 3T. This is an unweighted theorem.

Further analysis of H2 (ordinary mathematics beyond the Lean proof)
-------------------------------------------------------------------

In fact G(T) is O_epsilon(T^(theta+epsilon)), theta = 94971/871936.
The exponent pair conjecture implies H2. Unconditionally one has

  X^(-1) integral_X^{2X} G(T)^2 dT  asymptotic to  c log X,
  c = (2 zeta(3)/pi^4) product_p (1-1/p)(1+B(p)^2(1-p^(-3))/p),
  B(p) = p w(p)/(1+w(p)/p).

Thus bounded G is impossible, but H2 holds in mean square up to
arbitrarily small powers. Here are proof details for a step solver.

Write a(d)=d w(d), e(t)=exp(2 pi i t). On the level of coefficients,

  a(d) = sum_{j r^2 m=d, r odd} k(j) mu(r) chi(m),

where sum |k(j)| j^(-s) converges for every real s>0. Indeed the
Euler factors defining k are (1+a(p)z)/(1+chi(p)z), z=p^(-s),
and a(p)-chi(p)=O(1/p). Hence summing a to D gives O(sqrt D), by
summing chi first. Also sum_{d<=D} |a(d)|^2 = O(D) by bounding the
square by product_{p|d}(1+O(1/p)) and expanding. In G on [X,2X] we
may insert a smooth cutoff d<=X equal to one for d<=X/2 at cost O(1).
This follows by summation by parts since R has bounded variation on
[0,4] with its continuous value at zero.

Poisson summation of the even f gives
  R(u) = u sum_{h>=1} Fourier(f)(hu),
  Fourier(f)(v) = v^(-3/2) Re[A(v)e(v)]   for v>=1.
Here A(v) = exp(-3 pi i/4)/(sqrt(2) pi) + O(1/v), and the jth
derivative of the error is O_j(v^(-1-j)). To see this, insert smooth
cutoffs at the two ends. At t=-1+s the integrand is 2 sqrt(s) times
a smooth factor equal to 1 at zero. Subtract 2 sqrt(s) exp(-s), whose
transform after removing the endpoint phase is
2 Gamma(3/2)(1+2 pi i v)^(-3/2). The remainder and its derivatives
have the corresponding bounds of a symbol s^(3/2) at zero. After
j differentiations in v split at 1/v and integrate by parts j+3 times
above that split. The interior transform is rapidly decreasing.
The Fourier series used for Poisson summation is absolutely convergent.

We must estimate the sums
  S_h = sum_{d<=X} a(d)/sqrt(d) A(hT/d) e(hT/d)
with the smooth cutoff understood. G is C times the real part of the
sum with weights h^(-3/2), up to O(1).

For the pointwise bound put Y=hT/(jr^2). On m of size M below a
small multiple of sqrt Y, split into the two odd residue classes.
An exponent pair (k,l) gives, after normalization by sqrt M,
  O((Y/M^2)^k M^(l-1/2)).
Indeed the derivative of -Y/(4n+b) is a shifted multiple of n^(-2)
with relative errors O(1/n) through each fixed derivative. Partial
summation permits the smooth factors. At M comparable to sqrt Y the
second derivative test gives O(1) and at larger M the phases
Y/m ± m/4 have derivative separated from the integers, giving
O(1/sqrt M). Interpolate the first two pairs in Trudgian and Yang,
arXiv:2306.05599, Lemma 1.1, with weight 1961613/3487744 on the
first. Apart from epsilon this gives k=theta, l=1/2+2 theta.
Sum the geometric losses (or absorb the logarithms into epsilon)
with weights |k(j)|/(sqrt(j) r), then sum over h. The conjectural
pairs (epsilon,1/2+epsilon) give H2 by the same argument.

Mean square proof
-----------------

Use the norm from dT/X on [X,2X], y=hX and L=log(3y). We show
uniformly that S_h has norm O(sqrt L). For fixed h it differs in
that norm by o(sqrt L) from the sum for d<=sqrt X/log^4 X with
A replaced by its constant lead. This step is needed because
reciprocal frequencies with large denominators need not be separated.

Use smooth dyadic blocks d of size D. For d up to a constant times
sqrt y we can freeze A at total pointwise cost O(y^(-1/4)), using
the bound for the squares of a(d). These frequencies in T/X are
separated by an absolute constant. The square norm is O(L) on this
whole range, O(1) on each dyadic block. Here and below the separated
frequency bound follows by majorizing the interval by a smooth bump,
integrating by parts twice and bounding the row sums. Uniformly smooth
bounded amplitudes in T/X are allowed. For fixed h the intermediate
blocks from sqrt X/log^4 X to this cutoff cost O(log L) in norm.

For D above sqrt y put U=y/D. We may take U>=1 up to constant factors.
Expand a(d) as above, fix j, take r of size R0 and m of size
M=D/(j R0^2). The weight outside is |k(j)|/sqrt j, that on r is
at most 1/r and that on m has size 1/sqrt M. When M exceeds a large
constant times U, the first derivative argument gives O(1/sqrt M)
after summing r in its block. These bounds total O(1/sqrt U) for
each D and j, hence O(1) over D. When M is at most that multiple of
U, the frequencies y/(j r^2 m) for fixed j,r have separation at least
a constant times U/M. Thus each r block costs O(1) in norm. There
are O(log(2U)) such blocks for each D and j.

The terms j>L^40 now cost O(L^(-8)) by absolute summation over j.
The blocks with U<=L^80 cost O((log L)^2) in total. For j<=L^40,
R0<=L^40 and M at most a constant times U we have D/U=O(L^120).
This again costs O((log L)^2), since there are O(log L) choices
of D and O(log L) choices of R0. It remains to save on the ranges
U>L^80 and R0>L^40.

For these ranges take Mellin transforms in T/X. With z=(T/X)/(d/D),
the kernel is a smooth cutoff in z times A(Uz)e(Uz), the cutoff
supported in a fixed compact subinterval of the positive reals and
equal to one on the required range. Its Mellin transform is
  O(U^(-1/2) (1+|t|/U)^(-5)).
Indeed the second derivative of the phase in log z has size U and
outside |t| <= const U one integrates by parts. The smooth factor
in d/D is separated in r,m by Mellin inversion, with rapidly decreasing
coefficients in a shift v. Place an auxiliary smooth cutoff V(m/M)
equal to one on the support. By Plancherel and Cauchy it suffices on
|t|<=Q, Q>=U, to multiply the normalized fourth norms of
  sum_{r of size R0, odd} mu(r) r^(-1+2i(t+v)),
  sum_m chi(m) m^(-1/2+i(t+v)) V(m/M).
The ranges Q=2^n U carry an extra factor O(2^(-9n/2)) in norm.

The first norm is O(log(2R0)(R0^(-1/2)+Q^(-1/4))). Square the
polynomial and use log frequency spacing >> 1/R0^2 and the divisor
square sum O(N log^3(2N)) through N. The second norm is
O((1+|v|) log(2Q)). Indeed Mellin inversion on the critical line
expresses it as a rapidly weighted integral of shifts of L(s,chi)
with unimodular factors. Shift from absolute convergence, crossing
no pole. Use the fixed-character fourth moment on [-Q,Q], bounded by
O(Q log^4(2Q)), for example Wu, arXiv:2004.00504, Theorem 1.6 with
q=4, which has just one primitive character. Enlarge the interval for
shifts. Thus a block costs O(L^2(R0^(-1/2)+U^(-1/4))), sufficient
after summing all O(L^2) blocks. This proves both norm assertions.

Finally truncate h at a fixed H. The omitted norm divided by sqrt(log X)
tends to zero uniformly in X as H grows, by summability of
h^(-3/2) sqrt(log(3h)). Distinct reduced positive frequencies r/q
are separated in T/X by at least log^8 X, so the off-diagonal
terms give o(log X) even by integrating directly and using harmonic
row sums. Real parts give a factor 1/2. Put D0=sqrt X/log^4 X.
The grouped complex coefficient before the factor C A(infinity) is
  (1/(sqrt(q) r^(3/2))) sum_{l<=min(H/r,D0/q)} a(ql)/l^2.
One may complete this coefficient before computing the limiting
diagonal. For squarefree q, |a(ql)|<=|a(q)a(l)|, and for other q
it vanishes. The error in the inner sum is at most a constant times
|a(q)| (sqrt(r/H)+sqrt(q/D0)) for r<=H and q<=D0. Square and sum
with weights 1/(q r^3), obtaining O(log(2D0)/H+1), including r>H.
The complete inner sum is Z times B(q), with B multiplicative on
squarefree numbers and zero elsewhere. The coprimality restriction
on r gives zeta(3) times the product of (1-p^(-3)) over p dividing q.
The sum of B(q)^2 times this product divided by q is asymptotic to
log D0 times the convergent Euler product displayed in c. Factor
off the harmonic series, leaving an absolutely summable convolution
kernel since the prime coefficients are 1+O(1/p) for odd primes.
Now C Z=4/pi, |A(infinity)|^2=1/(2 pi^2), log D0 ~ (log X)/2.
This proves the asserted constant for the model, without asserting
a corresponding mean square for primes.

For a numerical comparison, at T=4096 the positive pairs give
2,398,826,959 prime values and 266 higher prime powers, counting
representations. The observed (P(T)-4*kappa*T^3/pi)/T^2 is -0.430601.
These data are only illustrative.
-/

namespace OMA.R_mo_435145_c2_R1

open Finset Filter Topology
open OMA.S_mo_435145_c2

namespace Quartic

theorem weight (n : ℕ) : mangoldt n = ArithmeticFunction.vonMangoldt n := by
  classical
  rw [ArithmeticFunction.vonMangoldt_apply]
  unfold mangoldt
  simp only [isPrimePow_nat_iff, eq_comm]

theorem split_zero (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (N+1), f n = f 0 + ∑ n ∈ Ioc 0 N, f n := by
  have e : range (N+1) = insert 0 (Ioc 0 N) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [e, sum_insert (by simp)]

theorem axis {N : ℕ} {y : ℝ} (hy : 0 ≤ y) (hn : ⌊y⌋₊ ≤ N) {k : ℕ} (hk : k ≠ 0) :
    (∑ n ∈ Ioc 0 N, if ((n^k : ℕ) : ℝ) ≤ y^k then 2 * mangoldt (n^k) else 0) =
      2 * Chebyshev.psi y := by
  have e : (Ioc 0 N).filter (fun n => ((n^k : ℕ) : ℝ) ≤ y^k) = Ioc 0 ⌊y⌋₊ := by
    ext n
    simp only [mem_filter, mem_Ioc, Nat.cast_pow, pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hy hk,
      ← Nat.le_floor_iff hy]
    omega
  rw [← sum_filter, e, Chebyshev.psi, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [weight, ArithmeticFunction.vonMangoldt_apply_pow hk]

theorem axes {T : ℝ} (h : 1 ≤ T) :
    weightedSum (T^4) = 4 * (∑ a ∈ Ioc 0 ⌊T^4⌋₊, ∑ b ∈ Ioc 0 ⌊T^4⌋₊,
        if ((a^2 + b^4 : ℕ) : ℝ) ≤ T^4 then mangoldt (a^2+b^4) else 0) +
      2 * Chebyshev.psi (T^2) + 2 * Chebyshev.psi T := by
  have ht : 0 < T := by linarith
  have hs : T^2 ≤ T^4 := pow_le_pow_right₀ h (by decide)
  have hd : T ≤ T^4 := le_self_pow₀ h (by decide)
  unfold weightedSum
  rw [split_zero]
  conv_lhs =>
    arg 1
    rw [split_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      lt_self_iff_false, false_and, if_false, zero_add, true_or, if_true]
  have b0 : (∑ b ∈ Ioc 0 ⌊T^4⌋₊,
      if 0 < b^4 ∧ ((b^4 : ℕ) : ℝ) ≤ T^4 then 2 * mangoldt (b^4) else 0) =
      2 * Chebyshev.psi T := by
    rw [← axis (N := ⌊T^4⌋₊) ht.le (Nat.floor_mono hd) (show 4 ≠ 0 by decide)]
    apply sum_congr rfl
    intro b hb
    have hh := (mem_Ioc.mp hb).1
    simp only [pow_pos hh, true_and]
  have a0 := axis (N := ⌊T^4⌋₊) (sq_nonneg T) (Nat.floor_mono hs) (show 2 ≠ 0 by decide)
  rw [← pow_mul, show 2*2 = 4 by decide] at a0
  rw [b0, add_comm, ← a0, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have h1 := (mem_Ioc.mp ha).1
  rw [split_zero, add_comm, mul_sum]
  congr 1
  · refine sum_congr rfl fun b hb => ?_
    have h2 := (mem_Ioc.mp hb).1
    have h3 : 0 < a^2+b^4 := by positivity
    simp only [h3, true_and, h1.ne', h2.ne', or_self, if_false, mul_ite, mul_zero]
  · simp [pow_pos h1]

end Quartic

namespace Quartic

open Finset Filter Topology

theorem character :
    let χ := fun n : ℕ => if n % 4 = 1 then (1:ℝ) else if n % 4 = 3 then -1 else 0
    χ 0 = 0 ∧ χ 1 = 1 ∧ (∀ m n : ℕ, χ (m*n) = χ m * χ n) ∧
      Tendsto (fun N => ∑ n ∈ Ioc 0 N, χ n / (n:ℝ)) atTop (𝓝 (Real.pi/4)) := by
  intro χ
  have h0 : χ 0 = 0 := by norm_num [χ]
  have h1 : χ 1 = 1 := by norm_num [χ]
  refine ⟨h0,h1,?_,?_⟩
  · intro m n
    have hm := Nat.mod_lt m (show 0 < 4 by decide)
    have hn := Nat.mod_lt n (show 0 < 4 by decide)
    unfold χ
    rw [Nat.mul_mod]
    interval_cases m % 4 <;> interval_cases n % 4 <;> norm_num
  have he (m : ℕ) : χ (2*m) = 0 := by
    have : 2*m%4 = 0 ∨ 2*m%4 = 2 := by omega
    rcases this with t|t <;> simp [χ,t]
  have ho (m : ℕ) : χ (2*m+1) = (-1:ℝ)^m := by
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, ← ih]
      have : (2*m+1)%4 = 1 ∧ (2*(m+1)+1)%4 = 3 ∨
          (2*m+1)%4 = 3 ∧ (2*(m+1)+1)%4 = 1 := by omega
      rcases this with ⟨u,v⟩|⟨u,v⟩ <;> norm_num [χ,u,v]
  have hev (k : ℕ) : (∑ n ∈ range (2*k), χ n / (n:ℝ)) =
      ∑ i ∈ range k, (-1:ℝ)^i / (2*i+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ,
        sum_range_succ, ih, ho, he]
      push_cast
      ring
  have top : Tendsto (fun N : ℕ => (N+1)/2) atTop atTop :=
    tendsto_atTop.2 fun k => eventually_atTop.2 ⟨2*k, fun n hn => by omega⟩
  apply (Real.tendsto_sum_pi_div_four.comp top).congr'
  refine Eventually.of_forall fun N => ?_
  change (∑ i ∈ range ((N+1)/2), (-1:ℝ)^i / (2*i+1)) = _
  rw [← hev]
  have eq := split_zero N (fun n => χ n / (n:ℝ))
  simp only [h0, zero_div, zero_add] at eq
  dsimp only
  rw [← eq]
  generalize hk : (N+1)/2 = k
  have : N+1 = 2*k ∨ N+1 = 2*k+1 := by omega
  rcases this with h|h
  · rw [h]
  · rw [h, sum_range_succ, he, zero_div, add_zero]

end Quartic

namespace Quartic

open Finset Filter Topology
open ArithmeticFunction

theorem squarefree_product (f : ℕ → ℝ) :
    ∃ w : ArithmeticFunction ℝ, w.IsMultiplicative ∧
      (∀ d : ℕ, w d = if Squarefree d then ∏ p ∈ d.primeFactors, f p else 0) ∧
      ∀ p : ℕ, p.Prime → w p = f p ∧ ∀ k : ℕ, w (p^(k+2)) = 0 := by
  let w : ArithmeticFunction ℝ := ⟨fun d => if Squarefree d then
    ∏ p ∈ d.primeFactors, f p else 0, by simp⟩
  refine ⟨w,⟨by simp [w],?_⟩,fun d => rfl,?_⟩
  · intro m n h
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [w, coe_mk, Nat.squarefree_mul h, Nat.primeFactors_mul hm hn,
      prod_union h.disjoint_primeFactors]
    split_ifs <;> simp_all
  · intro p hp
    constructor
    · simp [w, (Nat.prime_iff.mp hp).squarefree, hp.primeFactors]
    · intro k
      simp [w, Nat.squarefree_pow_iff hp.ne_one (by omega : k+2 ≠ 0)]

theorem twist_inverse (r : ArithmeticFunction ℝ) (h1 : r 1 = 1)
    (hr : ∀ n m : ℕ, r (n*m) = r n * r m) :
    ((moebius : ArithmeticFunction ℝ).pmul r) * r = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  calc
    _ = (∑ x ∈ n.divisorsAntidiagonal,
        (moebius : ArithmeticFunction ℝ) x.1 * (zeta : ArithmeticFunction ℝ) x.2) * r n := by
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨h,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hy : x.2 ≠ 0 := by intro he; simp [he] at h; exact hne h.symm
      rw [pmul_apply, ← h, hr]
      simp [hy,mul_assoc]
    _ = _ := by
      rw [← ArithmeticFunction.mul_apply, coe_moebius_mul_coe_zeta, one_apply]
      split_ifs with hn
      · simp [hn,h1]
      · simp

theorem correction_values (r w : ArithmeticFunction ℝ)
    (hr : r 1 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (w * (moebius : ArithmeticFunction ℝ).pmul r) (p^(k+1)) =
      w (p^(k+1)) - r p * w (p^k) := by
  let a := (moebius : ArithmeticFunction ℝ).pmul r
  rw [mul_comm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => a i * w j),
    Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have tail : (∑ i ∈ range k, a (p^(i+1+1)) * w (p^(k+1)/p^(i+1+1))) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp [a,pmul_apply,intCoe_apply, moebius_apply_prime_pow hp]
  rw [tail, pow_zero, pow_one, zero_add]
  have hd : p^(k+1)/p = p^k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [hd]
  simp [a,pmul_apply,intCoe_apply,moebius_apply_prime hp, hr]
  ring

end Quartic

namespace Quartic

open Finset Filter Topology
open ArithmeticFunction

theorem three_terms (f : ℕ → ℝ) (h : ∀ n : ℕ, f (n+3) = 0) :
    (∑' i, f i) = f 0 + f 1 + f 2 := by
  rw [tsum_eq_sum (s := range 3)]
  · simp [sum_range_succ]
  · intro b hb
    have := not_lt.mp (mt mem_range.mpr hb)
    exact (show b-3+3 = b by omega) ▸ h (b-3)

theorem euler_test (f : ArithmeticFunction ℝ) (hm : f.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → (|f p| + |f (p^2)| ≤ 10 * (1/(p:ℝ)^2)) ∧
      ∀ k : ℕ, f (p^(k+3)) = 0) :
    Summable (fun x => ‖f x‖) := by
  classical
  let G (n : ℕ) := 10 * (1/(n:ℝ)^2)
  have hg : Summable G := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 10
  let F (n : ℕ) := ‖f n‖
  have h1 : F 1 = 1 := by simp [F,hm.1]
  have hp {p : ℕ} (h' : p.Prime) : Summable fun k : ℕ => ‖F (p^k)‖ := by
    refine summable_of_ne_finset_zero (s := range 3) fun k hk => ?_
    have := not_lt.mp (mt mem_range.mpr hk)
    have ez := (h p h').2 (k-3)
    rw [show k-3+3 = k by omega] at ez
    simp [F,ez]
  apply summable_of_sum_range_le (c := Real.exp (∑' n, G n)) (fun n => norm_nonneg _)
  intro N
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum h1
    (fun {m n} hmn => by simp [F,hm.2 hmn]) hp N).2
  let g := (Nat.smoothNumbers N).indicator F
  have hs : Function.support g ⊆ Nat.smoothNumbers N := Set.support_indicator_subset ..
  have hh : HasSum g (∏ p ∈ N.primesBelow, ∑' i, F (p^i)) := by
    apply (hasSum_subtype_iff_of_support_subset hs).mp
    have hh' : g ∘ (Subtype.val : N.smoothNumbers → ℕ) =
        (fun m : N.smoothNumbers => F m.val) := funext fun m => Set.indicator_of_mem m.property F
    rw [hh']
    exact he
  calc
    _ = ∑ n ∈ range N, g n := by
      refine sum_congr rfl fun n hn => ?_
      by_cases hz : n = 0
      · simp [g,Set.indicator, F,hz]
      · exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hz)
          (mem_range.mp hn)) F).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' i, F (p^i) := by
      rw [← hh.tsum_eq]
      exact hh.summable.sum_le_tsum _ fun n _ =>
        Set.indicator_nonneg (fun n _ => norm_nonneg _) n
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (G p) := by
      refine prod_le_prod (fun p _ => tsum_nonneg fun i => norm_nonneg _) fun p hmem => ?_
      obtain ⟨hb,hz⟩ := h p (Nat.prime_of_mem_primesBelow hmem)
      rw [three_terms _ (fun k => by simp [F,hz k]), pow_zero, h1, pow_one]
      exact le_trans (by simpa only [F,G,Real.norm_eq_abs,add_assoc,add_left_comm,add_comm] using add_le_add_right hb 1)
        (Real.add_one_le_exp (G p))
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hg.sum_le_tsum _ (fun n _ => by unfold G; positivity))

end Quartic

namespace Quartic

open Finset Filter Topology
open ArithmeticFunction

theorem local_weight {p : ℕ} (hp : p.Prime) :
    let χ := fun n : ℕ => if n % 4 = 1 then (1:ℝ) else if n % 4 = 3 then -1 else 0
    let r := χ p / (p:ℝ)
    let z := χ p / ((p:ℝ) - 1 - χ p)
    let b := z / (p:ℝ)
    z - r + (0 - r * z) = b ∧ 1 + b ≠ 0 ∧ |b| ≤ 10 * (1/(p:ℝ)^2) ∧
      |z-r| + |0-r*z| ≤ 10 * (1/(p:ℝ)^2) := by
  intro χ r z b
  have ht : 2 ≤ p := hp.two_le
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast ht
  have hx : 0 < (p:ℝ) := by linarith
  by_cases h1 : p%4 = 1
  · have hf : 5 ≤ (p:ℝ) := by exact_mod_cast (show 5 ≤ p by omega)
    have hn : 0 < (p:ℝ)-1-1 := by linarith
    have hr : 0 ≤ r := by simp only [r,χ,h1,if_true]; positivity
    have hz : 0 ≤ z := by simp only [z,χ,h1,if_true]; positivity
    have hrz : r ≤ z := by
      simp only [r,z,χ,h1,if_true]
      exact one_div_le_one_div_of_le hn (by linarith)
    refine ⟨?_,(add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hz hx.le)).ne',?_,?_⟩
    · simp only [b,z,r,χ,h1,if_true]
      field_simp
      ring
    · rw [abs_of_nonneg (show 0 ≤ b from div_nonneg hz hx.le)]
      simp only [b,z,χ,h1,if_true]
      field_simp
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hrz), zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg hr hz)]
      simp only [z,r,χ,h1,if_true]
      field_simp
      linarith
  · by_cases h3 : p%4 = 3
    · have hz : z = -1/(p:ℝ) := by norm_num [z,χ,h1,h3]
      have hr : r = z := by simp [r,hz,χ,h3]
      have he : b = -(1/(p:ℝ)^2) := by rw [show b = z / (p:ℝ) from rfl,hz]; ring
      rw [hr,hz,he, sub_self, abs_zero, zero_add, zero_sub, abs_neg, abs_neg,
        abs_of_pos (by positivity : (0:ℝ) < 1/(p:ℝ)^2),
        abs_of_nonneg (mul_self_nonneg _)]
      refine ⟨by ring,?_,?_,?_⟩
      · apply ne_of_gt
        field_simp
        nlinarith
      · field_simp
        norm_num
      · field_simp
        norm_num
    · simp [b,z,r,χ,h1,h3]

end Quartic

namespace Quartic

open Finset Filter Topology
open ArithmeticFunction

theorem hyperbola (G : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, G x.1 x.2) =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), G d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun z _ => ⟨z.2.1,z.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n,d,m⟩ hz
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at hz ⊢
    have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hz; omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hz; omega)
    refine ⟨⟨hd,?_⟩,hm,(Nat.le_div_iff_mul_le hd).mpr ?_⟩
    · exact (Nat.le_mul_of_pos_right d hm).trans (by omega)
    · rw [mul_comm]
      omega
  · rintro ⟨n,d,m⟩ hn ⟨b,e,k⟩ hb h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at hn hb
    change (⟨d,m⟩ : Σ _ : ℕ, ℕ) = ⟨e,k⟩ at h
    have h1 := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) h
    have h2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
    change d = e at h1
    change m = k at h2
    subst e k
    have h3 : n = b := by omega
    subst b
    rfl
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Ioc] at h
    refine ⟨⟨d*m,d,m⟩,?_,rfl⟩
    have hd := h.1.1
    have hm := h.2.1
    have he := (Nat.le_div_iff_mul_le hd).mp h.2.2
    rw [mul_comm] at he
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨by positivity,he⟩,trivial,by positivity⟩

theorem convolve_limit {e r : ArithmeticFunction ℝ} {L : ℝ}
    (he : Summable fun n => ‖e n‖)
    (hr : Tendsto (fun N => ∑ i ∈ Ioc 0 N, r i) atTop (𝓝 L)) :
    Tendsto (fun N => ∑ n ∈ Ioc 0 N, (e*r) n) atTop (𝓝 ((∑' d, e d) * L)) := by
  let S (N : ℕ) := ∑ i ∈ Ioc 0 N, r i
  obtain ⟨B,hB⟩ := hr.norm.bddAbove_range
  let F (N d : ℕ) := e d * S (N/d)
  have lim (d : ℕ) : Tendsto (fun N => F N d) atTop (𝓝 (e d * L)) := by
    by_cases hd : d = 0
    · simp [hd,F]
    have top : Tendsto (fun N : ℕ => N/d) atTop atTop := tendsto_atTop.2 fun b =>
      eventually_atTop.2 ⟨b*d, fun N hN => (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr hN⟩
    exact (hr.comp top).const_mul _
  have bound : ∀ᶠ N in atTop, ∀ d, ‖F N d‖ ≤ ‖e d‖ * B := by
    refine Eventually.of_forall fun N d => ?_
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨N/d,rfl⟩) (norm_nonneg _)
  have h := tendsto_tsum_of_dominated_convergence (he.mul_right B) lim bound
  rw [← tsum_mul_right]
  apply h.congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  simp only [ArithmeticFunction.mul_apply]
  rw [hyperbola (fun d m => e d * r m) N, tsum_eq_sum (s := Ioc 0 N)]
  · refine sum_congr rfl fun d _ => ?_
    simp [F,S,mul_sum]
  · intro b hb
    by_cases hz : b = 0
    · simp [F,hz]
    have ht : N < b := by simp only [mem_Ioc] at hb; omega
    simp [F,S,Nat.div_eq_of_lt ht]

end Quartic

namespace Quartic

open Finset Filter Topology
open ArithmeticFunction

theorem local_to_global (b e : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative) (he : e.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime →
      (∀ k : ℕ, b (p^(k+2)) = 0) ∧ (∀ k : ℕ, e (p^(k+3)) = 0) ∧
      e p + e (p^2) = b p ∧ 1+b p ≠ 0 ∧
      |b p| ≤ 10 * (1/(p:ℝ)^2) ∧ |e p| + |e (p^2)| ≤ 10 * (1/(p:ℝ)^2)) :
    Summable (fun n => ‖e n‖) ∧ Summable (fun n => ‖b n‖) ∧
      (∑' d, e d) = (∑' d, b d) ∧ (∑' d, b d) ≠ 0 := by
  have sb := euler_test b hb fun p hp => by
    obtain ⟨h1,_,_,_,h2,_⟩ := h p hp
    exact ⟨by simpa only [h1 0,abs_zero,add_zero] using h2,fun k => h1 (k+1)⟩
  have se := euler_test e he fun p hp => by
    obtain ⟨_,h1,_,_,_,h2⟩ := h p hp
    exact ⟨h2,h1⟩
  have hb' : HasProd (fun p : Nat.Primes => 1+b p) (∑' n, b n) := by
    have eq : (fun p : Nat.Primes => ∑' k : ℕ, b (p.val^k)) = fun p : Nat.Primes => 1 + b p.val := by
      funext p
      have hz := (h p p.property).1
      rw [three_terms _ (fun k => hz (k+1)), pow_zero, pow_one, hb.1, hz 0, add_zero]
    rw [← eq]
    exact EulerProduct.eulerProduct_hasProd hb.1 hb.2 sb b.map_zero
  have he' : HasProd (fun p : Nat.Primes => 1+b p) (∑' n, e n) := by
    have eq : (fun p : Nat.Primes => ∑' k : ℕ, e (p.val^k)) = fun p : Nat.Primes => 1 + b p.val := by
      funext p
      obtain ⟨_,hz,hu,_⟩ := h p p.property
      rw [three_terms _ hz, pow_zero, pow_one, he.1, add_assoc, hu]
    rw [← eq]
    exact EulerProduct.eulerProduct_hasProd he.1 he.2 se e.map_zero
  refine ⟨se,sb,he'.unique hb',?_⟩
  rw [← hb'.tprod_eq]
  exact tprod_one_add_ne_zero_of_summable (fun p => (h p p.property).2.2.2.1)
    (sb.comp_injective Nat.Primes.coe_nat_injective)

end Quartic

namespace Quartic

open Finset Filter Topology
open ArithmeticFunction

set_option maxHeartbeats 800000 in
theorem normalization :
    let χ := fun n : ℕ => if n % 4 = 1 then (1:ℝ) else if n % 4 = 3 then -1 else 0
    let w := fun d : ℕ => if Squarefree d then
      ∏ p ∈ d.primeFactors, χ p / ((p:ℝ) - 1 - χ p) else 0
    let Z := ∑' d : ℕ, w d / (d:ℝ)
    Z ≠ 0 ∧ (Tendsto (fun N => ∑ d ∈ Ioc 0 N, w d / (d:ℝ)) atTop (𝓝 Z)) ∧
      Tendsto (fun N => ∑ d ∈ Ioc 0 N, w d) atTop (𝓝 (Z * (Real.pi/4))) := by
  intro χ w Z
  obtain ⟨_,h1,hm,hl⟩ := character
  change χ 1 = 1 at h1
  change ∀ m n : ℕ, χ (m*n) = χ m * χ n at hm
  let r : ArithmeticFunction ℝ := ⟨fun n => χ n / (n:ℝ), by simp⟩
  have hr1 : r 1 = 1 := by simp only [r,coe_mk,h1,Nat.cast_one,div_one]
  have hr (m n : ℕ) : r (m*n) = r m * r n := by
    simp only [r,coe_mk,hm,Nat.cast_mul,div_mul_div_comm]
  let f := fun p : ℕ => χ p / ((p:ℝ) - 1 - χ p)
  obtain ⟨W,hW,hW',hprime⟩ := squarefree_product f
  change ∀ d : ℕ, W d = w d at hW'
  let b : ArithmeticFunction ℝ := ⟨fun n => W n / (n:ℝ), by simp⟩
  let a := (moebius : ArithmeticFunction ℝ).pmul r
  let e := W * a
  have hb : b.IsMultiplicative := by
    refine ⟨by simp [b,hW.1],?_⟩
    intro m n hmn
    simp only [b,coe_mk,hW.2 hmn,Nat.cast_mul,div_mul_div_comm]
  have he : e.IsMultiplicative :=
    hW.mul (isMultiplicative_moebius.intCast.pmul ⟨hr1,fun {m n} _ => hr m n⟩)
  have all := local_to_global b e hb he (by
    intro p hp
    obtain ⟨hw,hz⟩ := hprime p hp
    have hcor (n : ℕ) : e (p^(n+1)) = W (p^(n+1)) - r p * W (p^n) :=
      correction_values r W hr1 hp n
    have hzero (k : ℕ) : e (p^(k+3)) = 0 := by
      rw [hcor (k+2), hz (k+1), hz k, mul_zero, sub_zero]
    refine ⟨fun k => by simp [b,hz k], hzero, ?_⟩
    have ep := hcor 0
    rw [pow_one, pow_zero, hW.1, mul_one, hw] at ep
    have ep' := hcor 1
    rw [hz 0,pow_one,hw] at ep'
    have bp : b p = f p / (p:ℝ) := by simp [b,hw]
    rw [ep,ep',bp]
    exact local_weight hp)
  obtain ⟨se,sb,eq,ne⟩ := all
  have ew : e*r = W := by
    change W * ((moebius : ArithmeticFunction ℝ).pmul r) * r = W
    rw [mul_assoc,twist_inverse r hr1 hr,mul_one]
  have ez : (∑' d, b d) = Z := by simp only [b,coe_mk,hW',Z]
  refine ⟨ez ▸ ne,?_,?_⟩
  · have lim := sb.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [ez] at lim
    apply lim.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply,split_zero,b.map_zero,zero_add]
    exact sum_congr rfl fun d _ => by simp only [b,coe_mk,hW']
  · have lim := convolve_limit (e := e) (r := r) se hl
    rw [eq,ez,ew] at lim
    simpa only [hW'] using lim

end Quartic

namespace Quartic

open Finset Filter Topology
open OMA.S_mo_435145_c2

theorem collect (w F : ℕ → ℝ) {N M : ℕ} (hm : N ≤ M) :
    (∑ d ∈ Ioc 0 M, w d * ∑ m ∈ Ioc 0 (N / d), F (d*m)) =
      ∑ b ∈ Ioc 0 N, F b * ∑ d ∈ b.divisors, w d := by
  rw [← sum_subset (Ioc_subset_Ioc (le_refl 0) hm)]
  · simp only [mul_sum]
    rw [← hyperbola (fun d m => w d * F (d*m)) N]
    refine sum_congr rfl fun b hb => ?_
    rw [Nat.sum_divisorsAntidiagonal (fun d m => w d * F (d*m))]
    refine sum_congr rfl fun d hd => ?_
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, mul_comm]
  · intro d hd h
    have hnd : N < d := by simp only [mem_Ioc] at hd h; omega
    simp [Nat.div_eq_of_lt hnd]

theorem arithmetic_transfer (w F : ℕ → ℝ) (T Z : ℝ) (hZ : Z ≠ 0)
    (h1 : Tendsto (fun N => ∑ d ∈ Ioc 0 N, w d / (d:ℝ)) atTop (𝓝 Z))
    (h2 : Tendsto (fun N => ∑ d ∈ Ioc 0 N, w d) atTop (𝓝 (Z * (Real.pi/4)))) :
    Tendsto (fun M => 4 / (Real.pi * Z) * ∑ d ∈ Ioc 0 M, w d *
          ((∑ m ∈ Ioc 0 (⌊T⌋₊ / d), F (d*m)) - kappa * T / (d:ℝ) + 1/2)) atTop
      (𝓝 ((4 / (Real.pi * Z) * ∑ b ∈ Ioc 0 ⌊T⌋₊, F b * ∑ d ∈ b.divisors, w d) -
        (4 / Real.pi * kappa * T - 1/2))) := by
  let A := ∑ b ∈ Ioc 0 ⌊T⌋₊, F b * ∑ d ∈ b.divisors, w d
  have lim := ((tendsto_const_nhds (x := A) |>.sub (h1.const_mul (kappa*T))).add
    (h2.mul_const (1/2))).const_mul (4 / (Real.pi*Z))
  rw [show 4 / (Real.pi * Z) * (A - kappa*T*Z + Z * (Real.pi/4) * (1/2)) =
    4 / (Real.pi * Z) * A - (4 / Real.pi * kappa * T - 1/2) by
      have := Real.pi_ne_zero
      field_simp
      ring] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop ⌊T⌋₊] with M hm
  congr 1
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, collect w F hm]
  unfold A
  rw [mul_sum (Ioc 0 M) _ (kappa*T), sum_mul (Ioc 0 M)]
  have e : (∑ d ∈ Ioc 0 M, w d * (kappa*T / (d:ℝ))) =
      ∑ d ∈ Ioc 0 M, kappa*T * (w d / (d:ℝ)) :=
    sum_congr rfl fun _ _ => by ring
  rw [e]

theorem row_limit (T : ℝ) :
    let χ := fun n : ℕ => if n % 4 = 1 then (1:ℝ) else if n % 4 = 3 then -1 else 0
    let w := fun d : ℕ => if Squarefree d then
      ∏ p ∈ d.primeFactors, χ p / ((p:ℝ) - 1 - χ p) else 0
    let Z := ∑' d : ℕ, w d / (d:ℝ)
    let F := fun b : ℕ => Real.sqrt (1 - ((b:ℝ) / T)^4)
    Tendsto (fun M => 4 / (Real.pi * Z) * ∑ d ∈ Ioc 0 M, w d *
          ((∑ m ∈ Ioc 0 (⌊T⌋₊ / d), F (d*m)) - kappa * T / (d:ℝ) + 1/2)) atTop
      (𝓝 ((4 / (Real.pi * Z) * ∑ b ∈ Ioc 0 ⌊T⌋₊, F b * ∑ d ∈ b.divisors, w d) -
        (4 / Real.pi * kappa * T - 1/2))) := by
  intro χ w Z F
  obtain ⟨hz,hb,hw⟩ := normalization
  exact arithmetic_transfer w F T Z hz hb hw

end Quartic

namespace Quartic

open Finset Filter Topology
open OMA.S_mo_435145_c2
theorem powers {T : ℝ} (ht : 1 ≤ T) (δ : ℝ) (hd : 0 < δ) :
    T ^ 2 * T ^ (-(1:ℝ)/2 + δ) = T ^ ((3:ℝ)/2+δ) ∧
    (T^2) ^ ((3:ℝ)/4+δ/2) = T ^ ((3:ℝ)/2+δ) ∧
    T ≤ T ^ ((3:ℝ)/2+δ) ∧
    Real.rpow (T^4) (3/4) = T^3 ∧
    Real.rpow (T^4) (3/8+δ/4) = T ^ ((3:ℝ)/2+δ) := by
  have ht' : 0 < T := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_add ht']
    congr 1
    push_cast
    ring
  · rw [← Real.rpow_natCast_mul ht'.le]
    congr 1
    push_cast
    ring
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht
      (by linarith : (1:ℝ) ≤ 3/2+δ)
  · change (T^4)^((3:ℝ)/4) = T^3
    rw [← Real.rpow_natCast_mul ht'.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  · change (T^4)^((3:ℝ)/8+δ/4) = _
    rw [← Real.rpow_natCast_mul ht'.le]
    congr 1
    push_cast
    ring

theorem fourth_root {U x : ℝ} (hu : 1 ≤ U) (hx : U^4 ≤ x) :
    ∃ T : ℝ, U ≤ T ∧ x = T^4 := by
  have hp : 0 ≤ x := (by positivity : 0 ≤ U^4).trans hx
  let T := Real.sqrt (Real.sqrt x)
  have ht : T^4 = x := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    unfold T
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt hp]
  refine ⟨T,?_,ht.symm⟩
  rw [← ht] at hx
  exact (pow_le_pow_iff_left₀ (by linarith) (by unfold T; positivity)
    (by decide : 4 ≠ 0)).mp hx

end Quartic

namespace Quartic

open Finset Filter Topology
open OMA.S_mo_435145_c2
theorem decompose (P W T : ℝ) :
    (4 * P + 2 * Chebyshev.psi (T^2) + 2 * Chebyshev.psi T) -
      16 * kappa / Real.pi * T^3 =
      4 * (P-T^2*W) + 4 * (T^2 * (W - (4 / Real.pi * kappa * T - 1/2))) +
        2 * (Chebyshev.psi (T^2)-T^2) + 2 * Chebyshev.psi T := by ring

theorem clean_bound {T δ B D W : ℝ}
    (ht : 1 ≤ T) (hd : 0 < δ)
    (hb : |W - (4 / Real.pi * kappa * T - 1/2)| ≤ B * T ^ (-(1:ℝ)/2 + δ))
    (hd' : |Chebyshev.psi (T^2)-T^2| ≤ D * (T^2) ^ ((3:ℝ)/4+δ/2)) :
    |4 * (T^2 * (W - (4 / Real.pi * kappa * T - 1/2))) +
        2 * (Chebyshev.psi (T^2)-T^2) + 2 * Chebyshev.psi T| ≤
      (4 * B + 2 * D + 2 * (Real.log 4+4)) * T ^ ((3:ℝ)/2+δ) := by
  obtain ⟨h1,h2,h3,_⟩ := powers ht δ hd
  have h4 := mul_le_mul_of_nonneg_left hb (sq_nonneg T)
  rw [show T^2*(B*T^(-(1:ℝ)/2+δ)) = B*(T^2*T^(-(1:ℝ)/2+δ)) by ring,h1] at h4
  rw [h2] at hd'
  have h5 := (Chebyshev.psi_le_const_mul_self (by linarith : 0 ≤ T)).trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [← abs_of_nonneg (sq_nonneg T), ← abs_mul] at h4
  rw [abs_le] at h4 hd' ⊢
  have h6 := Chebyshev.psi_nonneg T
  constructor <;> linarith

theorem combined_error {T δ B D P W : ℝ}
    (ht : 1 ≤ T) (hd : 0 < δ)
    (hb : |W - (4 / Real.pi * kappa * T - 1/2)| ≤ B * T ^ (-(1:ℝ)/2 + δ))
    (hd' : |Chebyshev.psi (T^2)-T^2| ≤ D * (T^2) ^ ((3:ℝ)/4+δ/2)) :
    |((4 * P + 2 * Chebyshev.psi (T^2) + 2 * Chebyshev.psi T) -
      16 * kappa / Real.pi * T^3) - 4 * (P-T^2*W)| ≤
      (4 * B + 2 * D + 2 * (Real.log 4+4)) * T ^ ((3:ℝ)/2+δ) := by
  rw [decompose P W T]
  convert clean_bound ht hd hb hd' using 3
  ring

end Quartic

namespace Quartic

open Finset Filter Topology
open intervalIntegral OMA.S_mo_435145_c2

theorem shape {T : ℝ} (ht : 0 < T) :
    let g := fun x : ℝ => Real.sqrt (1 - (x/T)^4)
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧ g 0 = 1 ∧ g T = 0 ∧
    AntitoneOn g (Set.Icc 0 T) ∧ ConcaveOn ℝ (Set.Icc 0 T) g ∧
    ConcaveOn ℝ (Set.Icc 0 T) (fun x => g x ^ 2) ∧
    (∫ x in (0:ℝ)..T, g x) = kappa*T := by
  intro g
  have h0 {x : ℝ} (hx : x ∈ Set.Icc 0 T) : 0 ≤ x/T := div_nonneg hx.1 ht.le
  have h {x : ℝ} (hx : x ∈ Set.Icc 0 T) : 0 ≤ 1-(x/T)^4 :=
    sub_nonneg.mpr (pow_le_one₀ (h0 hx) ((div_le_one ht).mpr hx.2))
  have conc : ConcaveOn ℝ (Set.Icc 0 T) (fun x => 1 - (x/T)^4) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hi := (convexOn_pow (𝕜 := ℝ) 4).2 (Set.mem_Ici.mpr (h0 hx))
      (Set.mem_Ici.mpr (h0 hy)) ha hb hab
    simp only [smul_eq_mul] at hi ⊢
    rw [show (a*x+b*y)/T = a*(x/T)+b*(y/T) by ring]
    linarith
  refine ⟨by unfold g; fun_prop,fun _ => Real.sqrt_nonneg _,by simp [g],
    by simp [g,ht.ne'],?_,?_,?_,?_⟩
  · intro x hx y _ hxy
    exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (h0 hx)
      (div_le_div_of_nonneg_right hxy ht.le) 4) 1)
  · refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    exact (Real.strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.mpr (h hx))
      (Set.mem_Ici.mpr (h hy)) ha hb hab).trans
      (Real.sqrt_le_sqrt (conc.2 hx hy ha hb hab))
  · refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hz := (convex_Icc (𝕜 := ℝ) 0 T) hx hy ha hb hab
    simp only [g,Real.sq_sqrt (h hx),Real.sq_sqrt (h hy),Real.sq_sqrt (h hz)]
    exact conc.2 hx hy ha hb hab
  · unfold g
    rw [integral_comp_div (fun x : ℝ => Real.sqrt (1-x^4)) ht.ne',
      zero_div, div_self ht.ne', smul_eq_mul, mul_comm]
    rfl

theorem mid_bound {T a b : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc 0 T) g)
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    g a + g b ≤ 2 * g ((a+b)/2) := by
  have h := hg.2 ha hb (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (a+b)/2 = 1/2*a+1/2*b by ring]
  linarith

end Quartic

namespace Quartic

open Finset Filter Topology
open intervalIntegral

theorem hermite {T a b : ℝ} {g : ℝ → ℝ}
    (hc : Continuous g) (hg : ConcaveOn ℝ (Set.Icc 0 T) g)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (b-a) * (g a+g b) / 2 ≤ (∫ t in a..b, g t) ∧
    (∫ t in a..b, g t) ≤ (b-a) * g ((a+b)/2) := by
  rcases hab.eq_or_lt with he|hl
  · subst b; simp
  have hm {x : ℝ} (hx : x ∈ Set.Ioo a b) :
      (b-x) * g a + (x-a) * g b ≤ (b-a) * g x := by
    have h := hg.slope_anti_adjacent (x := a) (z := b) ⟨ha,by linarith⟩
      ⟨by linarith,hb⟩ hx.1 hx.2
    have he := (div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)).mp h
    linarith
  let G := fun x => g x + g (a+b-x)
  have hgo : Continuous (fun x => g (a+b-x)) := by fun_prop
  have hgi : IntervalIntegrable G MeasureTheory.volume a b := (hc.add hgo).intervalIntegrable _ _
  have hi : (∫ x in a..b, G x) = 2 * (∫ x in a..b, g x) := by
    unfold G
    rw [integral_add (hc.intervalIntegrable _ _) (hgo.intervalIntegrable _ _),
      integral_comp_sub_left g (a+b), add_sub_cancel_right, add_sub_cancel_left, two_mul]
  constructor
  · have lo : (∫ _x in a..b, g a + g b) ≤ (∫ x in a..b, G x) := by
      apply integral_mono_on_of_le_Ioo hab intervalIntegrable_const hgi
      intro x hx
      have hy : a+b-x ∈ Set.Ioo a b := by
        rw [Set.mem_Ioo] at hx ⊢
        constructor <;> linarith
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
      unfold G
      linarith [hm hx,hm hy]
    rw [hi, integral_const, smul_eq_mul] at lo
    linarith
  · have up : (∫ x in a..b, G x) ≤ (∫ _x in a..b, 2*g ((a+b)/2)) := by
      apply integral_mono_on hab hgi intervalIntegrable_const
      intro x hx
      rw [Set.mem_Icc] at hx
      have h := mid_bound (a := x) (b := a+b-x) hg ⟨by linarith,by linarith⟩
        ⟨by linarith,by linarith⟩
      rwa [show x+(a+b-x) = a+b by ring] at h
    rw [hi, integral_const, smul_eq_mul] at up
    linarith

end Quartic

namespace Quartic

open Finset Filter Topology
open intervalIntegral

theorem trapezoids {T : ℝ} {g : ℝ → ℝ}
    (hc : Continuous g) (hg : ConcaveOn ℝ (Set.Icc 0 T) g)
    {N : ℕ} (hn : (N:ℝ) ≤ T) :
    g 0/2 + (∑ i ∈ Ioc 0 N, g i) - g N/2 ≤ ∫ t in (0:ℝ)..N, g t := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have h := (hermite (a := (n:ℝ)) hc hg (by positivity) (by linarith) hn).1
    rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n), sum_insert (by simp),
      Nat.cast_add, Nat.cast_one, ← integral_add_adjacent_intervals
        (hc.intervalIntegrable _ n) (hc.intervalIntegrable _ _)]
    linarith [ih (by linarith)]

theorem centered_cells {T : ℝ} {g : ℝ → ℝ}
    (hc : Continuous g) (hg : ConcaveOn ℝ (Set.Icc 0 T) g)
    (ha : AntitoneOn g (Set.Icc 0 T))
    {N : ℕ} (hn : (N:ℝ)+1/2 ≤ T) :
    (∫ t in (0:ℝ)..(N:ℝ)+1/2, g t) ≤ g 0/2 + ∑ i ∈ Ioc 0 N, g i := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Ioc_self, sum_empty, add_zero]
    have h := (hermite (a := 0) (b := 1/2) hc hg le_rfl (by norm_num) (by simpa using hn)).2
    have h' := ha (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,by push_cast at hn; linarith⟩)
      (show ((0+1/2)/2:ℝ) ∈ Set.Icc 0 T from ⟨by norm_num,by push_cast at hn; linarith⟩)
      (by norm_num)
    linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have h := (hermite (a := (n:ℝ)+1/2) hc hg (by positivity) (by linarith) hn).2
    rw [show (((n:ℝ)+1/2)+(n+1+1/2))/2 = n+1 by ring] at h
    rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n), sum_insert (by simp),
      Nat.cast_add, Nat.cast_one, ← integral_add_adjacent_intervals
        (hc.intervalIntegrable _ ((n:ℝ)+1/2)) (hc.intervalIntegrable _ _)]
    linarith [ih (by linarith)]

theorem final_cell {N : ℕ} {g : ℝ → ℝ}
    (hc : Continuous g) (hg : ConcaveOn ℝ (Set.Icc 0 ((N:ℝ)+1)) g)
    (hg2 : ConcaveOn ℝ (Set.Icc 0 ((N:ℝ)+1)) (fun t => g t ^ 2))
    (hp : ∀ x : ℝ, 0 ≤ g x) (he : g (N+1) = 0) :
    g 0/2 + (∑ i ∈ Ioc 0 (N+1), g i) + g N/12 ≤
      ∫ t in (0:ℝ)..(N:ℝ)+1, g t := by
  have h := trapezoids hc hg (N := N) (by linarith)
  have h1 := (hermite (a := (N:ℝ)) (b := N+1/2) hc hg
    (by positivity) (by linarith) (by linarith)).1
  have h2 := (hermite (a := (N:ℝ)+1/2) (b := N+1) hc hg
    (by positivity) (by linarith) le_rfl).1
  have hm := mid_bound (a := N) (b := N+1) hg2 ⟨by positivity,by linarith⟩
    ⟨by positivity,le_rfl⟩
  rw [show ((N:ℝ)+(N+1))/2 = N+1/2 by ring,he] at hm
  have hs : 2*g N ≤ 3*g ((N:ℝ)+1/2) := by
    apply (pow_le_pow_iff_left₀ (by have := hp N; positivity)
      (by have := hp ((N:ℝ)+1/2); positivity) (by decide : 2 ≠ 0)).mp
    nlinarith
  rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le N), sum_insert (by simp),
    Nat.cast_add, Nat.cast_one, he, ← integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (N:ℝ)) (hc.intervalIntegrable _ _),
    ← integral_add_adjacent_intervals
      (hc.intervalIntegrable (N:ℝ) ((N:ℝ)+1/2)) (hc.intervalIntegrable _ _)]
  rw [he] at h2
  linarith

end Quartic

namespace Quartic

open Finset Filter Topology
open intervalIntegral OMA.S_mo_435145_c2

theorem endpoint {T x : ℝ} (ht : 0 < T) (hx : 0 ≤ x) (h : T-2 ≤ x) :
    Real.sqrt (1-(x/T)^4) ≤ 3 / Real.sqrt T := by
  let u := x/T
  have hu : 0 ≤ u := div_nonneg hx ht.le
  have hq : 1-u^4 ≤ 4*(1-u) := by
    have : 0 ≤ (1-u)^2 * (u^2+2*u+3) := by positivity
    linarith
  have h1 : 1-u ≤ 2 / T := by unfold u; field_simp; linarith
  have h2 : 1-u^4 ≤ (3/Real.sqrt T)^2 := by
    rw [div_pow 3 (Real.sqrt T),Real.sq_sqrt ht.le]
    exact hq.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by field_simp; norm_num))
  exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))

theorem endpoint_lower {T : ℝ} (ht : 1 ≤ T) :
    1 / Real.sqrt T ≤ Real.sqrt (1-((T-1)/T)^4) := by
  have hp : 0 < T := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,Real.sq_sqrt hp.le,one_pow]
  have h0 : 0 ≤ (T-1)/T := div_nonneg (by linarith) hp.le
  have h1 : (T-1)/T ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he := pow_le_of_le_one h0 h1 (by decide : 4 ≠ 0)
  have hi : 1 / T + (T-1)/T = 1 := by field_simp; ring
  linarith

theorem quadrature_integer {N : ℕ} (hn : 1 ≤ N) :
    (∑ i ∈ Ioc 0 N, Real.sqrt (1-((i:ℝ)/N)^4)) - kappa * N + 1/2 ≤
      -(1 / Real.sqrt N) / 12 := by
  let T := (N:ℝ)
  have ht : 1 ≤ T := by unfold T; exact_mod_cast hn
  let g := fun x : ℝ => Real.sqrt (1 - (x/T)^4)
  obtain ⟨hc,hp,h0,he,_,hg,hg2,hi⟩ := shape (by linarith : 0 < T)
  change (∑ i ∈ Ioc 0 N, g i) - kappa * T + 1/2 ≤ -(1/Real.sqrt T)/12
  have hs : ((N-1:ℕ):ℝ)+1 = T := by rw [Nat.cast_sub hn]; push_cast; unfold T; ring
  have hw : (N-1:ℕ)+1 = N := by omega
  have hg' : ConcaveOn ℝ (Set.Icc 0 (((N-1:ℕ):ℝ)+1)) g := by rw [hs]; exact hg
  have lo := final_cell hc hg' (by rw [hs]; exact hg2) hp (by rw [hs]; exact he)
  change g 0 = 1 at h0
  rw [hs,hw,hi] at lo
  change g 0/2 + (∑ i ∈ Ioc 0 N, g i) + g (N-1:ℕ)/12 ≤ kappa*T at lo
  have he' : 1 / Real.sqrt T ≤ g (N-1:ℕ) := by
    rw [show ((N-1:ℕ):ℝ) = T-1 by linarith]
    exact endpoint_lower ht
  linarith

end Quartic

namespace Quartic

open Finset Filter Topology
open intervalIntegral OMA.S_mo_435145_c2

theorem quadrature {T : ℝ} (ht : 1 ≤ T) :
    |(∑ i ∈ Ioc 0 ⌊T⌋₊, Real.sqrt (1-((i:ℝ)/T)^4)) - kappa*T + 1/2| ≤
      5 / Real.sqrt T := by
  let g := fun x : ℝ => Real.sqrt (1 - (x/T)^4)
  have ht' : 0 < T := by linarith
  obtain ⟨hc,hp,h0,_,ha,hg,_,hi⟩ := shape ht'
  change g 0 = 1 at h0
  change Continuous g at hc
  change AntitoneOn g (Set.Icc 0 T) at ha
  change ConcaveOn ℝ (Set.Icc 0 T) g at hg
  change ∀ x, 0 ≤ g x at hp
  change (∫ x in (0:ℝ)..T, g x) = kappa*T at hi
  let n := ⌊T⌋₊ - 1
  have en : ⌊T⌋₊ = n+1 := by have := Nat.floor_pos.mpr ht; unfold n; omega
  have hT := Nat.floor_le ht'.le
  have hT' := Nat.lt_floor_add_one T
  rw [en,Nat.cast_add,Nat.cast_one] at hT hT'
  change |(∑ i ∈ Ioc 0 ⌊T⌋₊, g i) - kappa*T + 1/2| ≤ 5/Real.sqrt T
  rw [en,abs_le]
  have hrt : (3/2)*(3/Real.sqrt T) ≤ 5 / Real.sqrt T := by field_simp; norm_num
  have hrt' : (3/Real.sqrt T)/2 ≤ 5 / Real.sqrt T := by field_simp; norm_num
  constructor
  · have cent := centered_cells hc hg ha (N := n) (by linarith)
    let a := (n:ℝ)+1/2
    have ha0 : 0 ≤ a := by unfold a; positivity
    have hat : a ≤ T := by unfold a; linarith
    have hu : (∫ x in a..T, g x) ≤ (∫ _x in a..T, 3/Real.sqrt T) := by
      refine integral_mono_on hat (hc.intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_
      exact endpoint ht' (ha0.trans hx.1) (le_trans (by unfold a; linarith : T-2 ≤ a) hx.1)
    rw [integral_const, smul_eq_mul] at hu
    have hj := integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a T)
    rw [hi] at hj
    rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n),sum_insert (by simp)]
    have he : (T-a)*(3/Real.sqrt T) ≤ (3/2)*(3/Real.sqrt T) :=
      mul_le_mul_of_nonneg_right (by unfold a; linarith) (by positivity)
    unfold a at *
    linarith [hp (n+1:ℕ)]
  · have he := trapezoids hc hg (N := n+1) (by push_cast; exact hT)
    have hne : (↑(n+1:ℕ) : ℝ) ≤ T := by push_cast; exact hT
    have hj := integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 (n+1:ℕ))
        (hc.intervalIntegrable (n+1:ℕ) T)
    rw [hi] at hj
    have hn := integral_nonneg (μ := MeasureTheory.volume) (f := g) hne (fun x _ => hp x)
    have he' : g (n+1:ℕ) ≤ 3 / Real.sqrt T :=
      endpoint ht' (by positivity) (by push_cast; linarith)
    linarith

end Quartic

namespace Quartic

open Finset Filter Topology


theorem symmetric_sum (F : ℤ → ℝ) (hF : ∀ z : ℤ, F (-z) = F z) (n : ℕ) :
    (∑ i ∈ Icc (-(n:ℤ)) n, F i) = F 0 + 2 * ∑ i ∈ Ioc 0 n, F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Icc (-((n+1:ℕ) : ℤ)) (n+1:ℕ) =
        insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Icc (-(n:ℤ)) n)) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp only [mem_insert,mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega),hF,ih,
      ← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n),sum_insert (by simp)]
    ring

theorem in_integer_interval {u : ℝ} (hu : 0 ≤ u) (b : ℤ) :
    b ∈ Icc (-(⌊u⌋₊:ℤ)) ⌊u⌋₊ ↔ |(b:ℝ)| ≤ u := by
  have h : |(b:ℝ)| = (b.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [h,← Nat.le_floor_iff hu, mem_Icc]
  omega

theorem lattice_test {T : ℝ} (ht : 0 < T) (a b : ℤ) :
    (a:ℝ)^2+(b:ℝ)^4 ≤ T^4 ↔
      |(b:ℝ)| ≤ T ∧ |(a:ℝ)| ≤ T^2 * Real.sqrt (1 - ((b:ℝ)/T)^4) := by
  have h4 : |(b:ℝ)| ^ 4 = (b:ℝ)^4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  have hl : |(b:ℝ)| ≤ T ↔ (b:ℝ)^4 ≤ T^4 := by
    rw [← pow_le_pow_iff_left₀ (abs_nonneg _) ht.le (by decide : 4 ≠ 0),h4]
  rw [hl]
  by_cases hb : (b:ℝ)^4 ≤ T^4
  · have hz : 0 ≤ 1-((b:ℝ)/T)^4 := by
      rw [div_pow]
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hb)
    rw [and_iff_right hb, ← pow_le_pow_iff_left₀ (abs_nonneg _)
      (by positivity : 0 ≤ T^2 * Real.sqrt (1 - ((b:ℝ)/T)^4)) (by decide : 2 ≠ 0),
      sq_abs, mul_pow, Real.sq_sqrt hz, div_pow]
    have he : (T^2)^2 * (1 - (b:ℝ)^4/T^4) = T^4 - (b:ℝ)^4 := by field_simp
    rw [he]
    exact le_sub_iff_add_le.symm
  · exact iff_of_false (by linarith [sq_nonneg (a:ℝ)]) (fun h => hb h.1)

theorem lattice_rows {T : ℝ} (ht : 0 < T) :
    ({z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^4 ≤ T^4}.ncard : ℝ) =
      (2*(⌊T^2⌋₊:ℝ)+1) + 2 * ∑ i ∈ Ioc 0 ⌊T⌋₊,
        (2*(⌊T^2 * Real.sqrt (1 - ((i:ℝ)/T)^4)⌋₊:ℝ) + 1) := by
  let R := fun b : ℤ => ⌊T^2 * Real.sqrt (1 - ((b:ℝ)/T)^4)⌋₊
  let f := fun b : ℤ => Icc (-(R b:ℤ)) (R b:ℤ)
  let s := Icc (-(⌊T⌋₊:ℤ)) (⌊T⌋₊:ℤ)
  let t : Finset (Σ _ : ℤ, ℤ) := s.sigma f
  have hmem (a b : ℤ) : (a:ℝ)^2+(b:ℝ)^4 ≤ T^4 ↔ (⟨b,a⟩ : Σ _ : ℤ, ℤ) ∈ t := by
    rw [lattice_test ht]
    unfold t f R s
    rw [mem_sigma, in_integer_interval ht.le, in_integer_interval (by positivity)]
  have hc : {z : ℤ × ℤ | (z.1:ℝ)^2+(z.2:ℝ)^4 ≤ T^4}.ncard =
      (↑t : Set (Σ _ : ℤ, ℤ)).ncard := by
    refine Set.ncard_congr (fun z _ => ⟨z.2,z.1⟩) (fun z h => (hmem _ _).mp h) ?_ ?_
    · rintro ⟨a,b⟩ ⟨u,v⟩ _ _ h
      have h1 := congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h
      have h2 := congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h
      exact Prod.ext h2 h1
    · rintro ⟨b,a⟩ h
      exact ⟨(a,b),(hmem a b).mpr h,rfl⟩
  rw [hc, Set.ncard_coe_finset]
  unfold t s
  rw [card_sigma, Nat.cast_sum]
  have val (b : ℤ) : ((f b).card:ℝ) = 2*(R b:ℝ)+1 := by
    unfold f
    rw [Int.card_Icc, show ((R b:ℤ)+1- -(R b:ℤ)).toNat = 2*R b+1 by omega]
    push_cast
    rfl
  simp only [val]
  have hf (b : ℤ) : (2:ℝ)*(R (-b):ℝ)+1 = 2*(R b:ℝ)+1 := by
    simp [R,neg_div,show (-(↑b/T))^4 = (↑b/T)^4 by ring]
  rw [symmetric_sum _ hf]
  simp [R]

end Quartic

namespace Quartic

open Finset Filter Topology
open OMA.S_mo_435145_c2

theorem round_sum {N : ℕ} {u : ℝ} {F : ℕ → ℝ}
    (hu : 0 ≤ u) (hF : ∀ i, 0 ≤ F i) :
    |(2*(⌊u⌋₊:ℝ)+1) + 2 * (∑ i ∈ Ioc 0 N, (2*(⌊F i⌋₊:ℝ) + 1)) -
      (2*u + 4*∑ i ∈ Ioc 0 N, F i)| ≤ 2*(N:ℝ)+1 := by
  have hi : |(2*(⌊u⌋₊:ℝ)+1) - 2*u| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [Nat.floor_le hu,Nat.lt_floor_add_one u])
  have h : |∑ i ∈ Ioc 0 N, ((2*(⌊F i⌋₊:ℝ) + 1) - 2 * F i)| ≤ (N:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hcard : (∑ _i ∈ Ioc 0 N, (1:ℝ)) = N := by simp
    refine le_trans ?_ hcard.le
    exact sum_le_sum fun i _ => abs_le.mpr (by
      constructor <;> linarith [Nat.floor_le (hF i),Nat.lt_floor_add_one (F i)])
  rw [sum_sub_distrib,← mul_sum] at h
  rw [abs_le] at h hi ⊢
  constructor <;> linarith

theorem lattice_approximation {T : ℝ} (ht : 1 ≤ T) :
    |(({z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^4 ≤ T^4}.ncard : ℝ) - 4*kappa*T^3) -
      4*T^2*((∑ i ∈ Ioc 0 ⌊T⌋₊, Real.sqrt (1-((i:ℝ)/T)^4)) - kappa*T + 1/2)| ≤ 3*T := by
  let g (i : ℕ) := Real.sqrt (1-((i:ℝ)/T)^4)
  rw [lattice_rows (by linarith : 0 < T)]
  have h := round_sum (N := ⌊T⌋₊) (F := fun i => T^2*g i) (sq_nonneg T)
    (fun i => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  rw [← mul_sum] at h
  unfold g at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [Nat.floor_le (by linarith : 0 ≤ T)]

theorem lattice_upper {T : ℝ} (ht : 1 ≤ T) :
    |({z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^4 ≤ T^4}.ncard : ℝ) - 4*kappa*T^3| ≤ 23*T*Real.sqrt T := by
  have ht' : 0 < T := by linarith
  have h := lattice_approximation ht
  have hq := mul_le_mul_of_nonneg_left (quadrature ht) (by positivity : 0 ≤ 4*T^2)
  have he : 4*T^2*(5/Real.sqrt T) = 20*T*Real.sqrt T := by
    field_simp
    rw [Real.sq_sqrt ht'.le]
    ring
  rw [he,← abs_of_nonneg (by positivity : 0 ≤ 4*T^2),← abs_mul] at hq
  have h1 : 1 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by simpa using ht)
  rw [abs_le] at h hq ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1 ht'.le]

theorem lattice_lower {N : ℕ} (hn : 324 ≤ N) :
    let T := (N:ℝ)
    ({z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^4 ≤ T^4}.ncard : ℝ) - 4*kappa*T^3 ≤ -(T*Real.sqrt T)/6 := by
  intro T
  have he : 324 ≤ T := by unfold T; exact_mod_cast hn
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hs : 18 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hu : ⌊T⌋₊ = N := Nat.floor_natCast _
  have h := (abs_le.mp (lattice_approximation ht)).2
  rw [hu] at h
  have hq := mul_le_mul_of_nonneg_left (quadrature_integer (show 1 ≤ N by omega))
    (by positivity : 0 ≤ 4*T^2)
  have hh : 4*T^2*(-(1/Real.sqrt T)/12) = -(T*Real.sqrt T)/3 := by
    field_simp
    rw [Real.sq_sqrt ht'.le]
    ring
  rw [hh] at hq
  unfold T at *
  linarith [mul_le_mul_of_nonneg_left hs ht'.le]

end Quartic

open Finset Filter Topology
open OMA.S_mo_435145_c2

/-- Net prime error after subtracting the predicted row densities, for positive pairs. -/
def H1 : Prop :=
    let χ := fun n : ℕ => if n % 4 = 1 then (1:ℝ) else if n % 4 = 3 then -1 else 0
    let w := fun d : ℕ => if Squarefree d then
      ∏ p ∈ d.primeFactors, χ p / ((p:ℝ) - 1 - χ p) else 0
    let Z := ∑' d : ℕ, w d / (d:ℝ)
    ∀ δ : ℝ, 0 < δ → ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧ ∀ T : ℝ, X ≤ T →
      let F := fun b : ℕ => Real.sqrt (1 - ((b:ℝ) / T)^4)
      |(∑ a ∈ Ioc 0 ⌊T^4⌋₊, ∑ b ∈ Ioc 0 ⌊T^4⌋₊,
        if ((a^2 + b^4 : ℕ) : ℝ) ≤ T^4 then mangoldt (a^2+b^4) else 0) -
        T^2 * (4 / (Real.pi * Z) * ∑ b ∈ Ioc 0 ⌊T⌋₊, F b * ∑ d ∈ b.divisors, w d)| ≤
          C * T ^ ((3:ℝ)/2 + δ)

/-- An arithmetic quadrature bound. No prime-value samples of the polynomial occur. -/
def H2 : Prop :=
    let χ := fun n : ℕ => if n % 4 = 1 then (1:ℝ) else if n % 4 = 3 then -1 else 0
    let w := fun d : ℕ => if Squarefree d then
      ∏ p ∈ d.primeFactors, χ p / ((p:ℝ) - 1 - χ p) else 0
    let Z := ∑' d : ℕ, w d / (d:ℝ)
    ∀ δ : ℝ, 0 < δ → ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧ ∀ T : ℝ, X ≤ T →
      let F := fun b : ℕ => Real.sqrt (1 - ((b:ℝ) / T)^4)
      ∀ᶠ M : ℕ in atTop,
        |4 / (Real.pi * Z) * ∑ d ∈ Ioc 0 M, w d *
          ((∑ m ∈ Ioc 0 (⌊T⌋₊ / d), F (d*m)) - kappa * T / (d:ℝ) + 1/2)| ≤ C * T ^ (-(1:ℝ)/2 + δ)

/-- An ordinary prime number theorem error at exponent three quarters. -/
def H3 : Prop :=
    ∀ δ : ℝ, 0 < δ → ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧ ∀ y : ℝ, X ≤ y →
      |Chebyshev.psi y - y| ≤ C * y ^ ((3:ℝ)/4 + δ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_435145_c2.main := by
  intro h1 h2 h3 ε hε
  obtain ⟨A,X,ha,hx,hA⟩ := h1 (4*ε) (by positivity)
  obtain ⟨B,Y,hb,hy,hB⟩ := h2 (4*ε) (by positivity)
  obtain ⟨D,U,hd,hu,hD⟩ := h3 (4*ε/2) (by positivity)
  let V := max X (max Y U)
  have hv : 1 ≤ V := hx.trans (le_max_left _ _)
  have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨4*A+(4*B+2*D+2*(Real.log 4+4)),V^4,by positivity,
    one_le_pow₀ hv,?_⟩
  intro x h
  obtain ⟨T,htv,rfl⟩ := Quartic.fourth_root hv h
  have hy' : Y ≤ T := (le_max_left Y U).trans ((le_max_right X _).trans htv)
  have hu' : U ≤ T := (le_max_right Y U).trans ((le_max_right X _).trans htv)
  have ht := hv.trans htv
  have hδ : 0 < 4*ε := by positivity
  have hD' := hD (T^2) (hu'.trans (le_self_pow₀ ht (by decide)))
  have hB' := le_of_tendsto (Quartic.row_limit T).abs (hB T hy')
  obtain ⟨_,_,_,hpow,hpow'⟩ := Quartic.powers ht (4*ε) hδ
  rw [show 4*ε/4 = ε by ring] at hpow'
  let P := ∑ a ∈ Ioc 0 ⌊T^4⌋₊, ∑ b ∈ Ioc 0 ⌊T^4⌋₊,
        if ((a^2 + b^4 : ℕ) : ℝ) ≤ T^4 then mangoldt (a^2+b^4) else 0
  have res := Quartic.combined_error (P := P) ht hδ hB' hD'
  have hA' := hA T ((le_max_left X _).trans htv)
  rw [Quartic.axes ht,hpow,hpow']
  rw [abs_le] at res hA' ⊢
  unfold P at res
  constructor <;> linarith

theorem reverse_transfer : H2 → H3 → (type_of% @OMA.S_mo_435145_c2.main) → H1 := by
  intro h2 h3 hmain
  unfold H1
  intro χ w Z δ hδ'
  let ε := δ/4
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨A,X,ha,hx,hA⟩ := hmain ε hε
  obtain ⟨B,Y,hb,hy,hB⟩ := h2 (4*ε) (by positivity)
  obtain ⟨D,U,hd,hu,hD⟩ := h3 (4*ε/2) (by positivity)
  let V := max X (max Y U)
  have hv : 1 ≤ V := hx.trans (le_max_left _ _)
  have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(A+(4*B+2*D+2*(Real.log 4+4)))/4,V,by positivity,hv,?_⟩
  intro T htv F
  have hy' : Y ≤ T := (le_max_left Y U).trans ((le_max_right X _).trans htv)
  have hu' : U ≤ T := (le_max_right Y U).trans ((le_max_right X _).trans htv)
  have ht := hv.trans htv
  have hδ : 0 < 4*ε := by positivity
  have hD' := hD (T^2) (hu'.trans (le_self_pow₀ ht (by decide)))
  have hB' := le_of_tendsto (Quartic.row_limit T).abs (hB T hy')
  obtain ⟨_,_,_,hpow,hpow'⟩ := Quartic.powers ht (4*ε) hδ
  rw [show 4*ε/4 = ε by ring] at hpow'
  let P := ∑ a ∈ Ioc 0 ⌊T^4⌋₊, ∑ b ∈ Ioc 0 ⌊T^4⌋₊,
        if ((a^2 + b^4 : ℕ) : ℝ) ≤ T^4 then mangoldt (a^2+b^4) else 0
  have res := Quartic.combined_error (P := P) ht hδ hB' hD'
  have hA' := hA (T^4) (((le_max_left X _).trans htv).trans (le_self_pow₀ ht (by decide)))
  rw [Quartic.axes ht,hpow,hpow'] at hA'
  rw [abs_le] at res hA' ⊢
  rw [show 4*ε = δ by unfold ε; ring] at res hA'
  unfold P at res
  unfold F Z w χ
  constructor <;> linarith

end OMA.R_mo_435145_c2_R1
