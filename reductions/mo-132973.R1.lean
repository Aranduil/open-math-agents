import OMAStatements.S_mo_132973

/-!
Short Goldbach radii and the distribution of prime midpoints
=============================================================

MathOverflow 132973 by Sylvain Julien. Mathematics and Lean by Astra
(OpenAI Codex), computing resources from @JohnnyHBomb. The conditional
gap bound is open here. This file corrects the proposed counting argument
and reduces the actual bound to a lower moment and an upper sieve.

Formal results
--------------

* Centres.radius_shift answers the first intermediate question. The
  square-root bound on the maximum radius already suffices.
* Centres.alpha_fails refutes the proposed uniform bounded error on
  the Goldbach assumption. For any A, arbitrarily large x have an order
  k with more than pi(x)/k + A centres. Even choosing arbitrary Goldbach
  representations cannot restore that bound (unbounded_overcount).
  This proof needs no prime number theorem. A bounded error would force
  x <= pi(x) log pi(2x) + O(pi(2x)). Chebyshev estimates would then give
  psi(y) >= y + B y/log y eventually for EVERY B, contradicting the exact
  transform sum over d <= n of psi(n/d) = log(n!).
* H1 counts quadruples of primes with the same pair sum. H2 bounds
  sextuples. Write M for the number of primes in a window of width H,
  E and F for those two counts. Cauchy gives E squared <= M squared F.
  The two tests force M >> H/log k on some arbitrarily far windows with
  H >= k cubed. Sliding along the list of primes, the sum of the M-k
  k-step spans is at most kH. This lets the input width vary without
  any upper bound. Conversely the exact target forces H1, by looking
  for k cubed consecutive steps and using M to the fourth <= 3HE.
  Thus H1 is necessary. See converse and main.

How to close H2
---------------

We have also checked this upper bound separately in Lean. The following
argument records the details for a step solver. The constant
480^6 * 62 * exp(42) * 3^4 works from H = 2^240 onwards.

Choose y = 2^floor(log_2(H)/240), Z = y^24, N = 2H+1. A sextuple is
encoded injectively by four offsets (z,a,b,c) in the side-N cube. The
six forms are X+u and X+z-u, for u = a,b,c. For a prime p <= y let
v_p = 6/p minus the number of forms divisible by p. All six forms are
pairwise independent over the residue field, meaning each pair is
uniform on the square. The mean of v_p is zero, its second moment at
most 6/p and its absolute value at most 6. On a sextuple it equals 6/p.

For squarefree d <= Z supported on these primes sum the products v_d
and write G for the sum of the corresponding g_d = product of 6/p.
By CRT, the mean of v_d v_e over a complete cube mod lcm(d,e) vanishes
off the diagonal and is at most g_d on it. Put q = lcm(d,e). Extend
the box to the next multiple of q after adding Z^6 to each product for
positivity. The excess volume is at most 15qN^3, so each sum has upper
error at most 30 Z^8 N^3. Summing gives F G^2 <= N^4 G + 30 Z^10 N^3
<= 31 N^4 G. The factor at 1 is included.

Before imposing d <= Z the mass is P = product of (1+6/p). Its weighted
mean of log d is at most sum 6 log p/p <= 12 log y by log(y!) and
floor(y/p) >= y/(2p). Hence G >= P/2. The finite geometric prime product
dominates the harmonic sum, and 6 log((1-1/p)^(-1)) <= log(1+6/p) +
42/(p(p-1)). Thus log(y)^6 <= exp(42) P. Use log H <= 480 log y.

What the corrected midpoint count is (additional mathematical argument)
------------------------------------------------------------------------

Count only represented centres, so this part is unconditional. Write
C_k(x) for order exactly k, with order defined by the closest pair.
For each fixed k >= 1 one actually has C_k(x) asymptotic to pi(x).
This holds uniformly up to K = o(sqrt(log x)). Moreover sum_{k=1}^K C_k(x)
is asymptotic to K pi(x) throughout K = o(log x). In particular a
comparison with pi(x)/k cannot have absolute constants uniform in k.
For fixed k the comparison still holds with constants depending on k.

Here is a proof. Put L = log x. Start with odd prime pairs p_i,p_{i+k}
up to x. For all k <= K discard starting indices whose K-span leaves
the range or exceeds T. These cost at most K + Kx/T indices, by the same
sliding inequality. A midpoint loses its order only if another pair
lies strictly inside with the same midpoint, including a repeated
middle prime. Thus the offending endpoints, over ALL orders together,
are bounded by triples p,p+a,p+2a and quadruples p,p+a,p+b,p+a+b,
0 < a < b, with offsets at most T. Discard starts p <= x^(1/8) as well.

The total of these pattern counts is
  O(x T/L^3 + x T^2/L^4).
Indeed for r = 3 or 4 distinct translates in one variable use the
preceding product-of-scores argument with the primes dividing a shift
difference omitted. Take y a small fixed power of x, Z = y^24,
Z^10 <= x, and v_p = r/p minus the number of divisible translates.
The residue events are disjoint, hence the same variance estimate.
The one-dimensional boundary error is no larger after normalization.
Missing primes cost a product of (1+4/p) over the prime divisors of
a b (a+b) (b-a), or of 2a in the triple case. For w(n) the product of
(1+4/p) on n, sum_{n<=2T} w(n)^4 is O(T) by expanding over squarefree
divisors, since the resulting mean is bounded by a convergent product
of factors 1+O(1/p^2). Apply the arithmetic-geometric mean inequality
to the four factors. Each value taken by a, b, a+b or b-a occurs O(T) times.

There is at most one midpoint per start per order. Take T of size
K^(1/3) L^(4/3) for the uniform statement, and K^(2/3) L^(4/3) for
the sum, charging discarded starts K times in the latter. Chebyshev
bounds suffice. In the increments between p_j and p_{j+K}, the sum of
the counts of orders 0 through K has average asymptotic to K(K+1)
over complete windows up to x, for K=o(L). Each centre away from the
ends appears in K windows, with O(K^3) total boundary loss. Already
the internal pairs give at least (1-o(1))(K+1)(K+2)/2 distinct
midpoints on almost all windows, up to deleting the left endpoint.
Indeed each failed pair affects at most K+1 windows. This explains
why differencing the proposed estimates cannot yield the gap bound.

A consequence answers Wojowu's asymptotic question in a comment on
MathOverflow 255222. Weighting each centre by its logarithm gives
theta_k(x) asymptotic to x for every fixed order, uniformly for
k=o(sqrt(log x)). Indeed the upper bound is log x times C_k(x).
For a matching lower bound discard centres below x/(log x)^2 and
use the prime number theorem. This does not give a formula via zeros.

As a finite check, at x = 10^9 there are 49,519,132 order-two centres
and 43,579,514 order-four centres for 50,847,534 primes. Count outer
odd prime pairs by index difference and midpoint, retaining a pair
exactly when there is no closer pair, repeated centre included. Direct
search by radius through x = 10^6 gave the same counts there.

A limitation of arguments from density and radii alone
------------------------------------------------------

There are increasing sequences with the prime number theorem in each
fixed reduced residue class, every even gap recurring, all the radii
O(log^2 n log log n), and finite k-step limit inferiors growing
arbitrarily fast from k=2. This tests the role of the assumptions on
other sets of integers. The implication about primes remains open.

Here are construction details. Partition a tail into blocks indexed
by i with lengths ceil(1000 log^2 i log log i). Put W_i equal to the
largest factorial <= log log i. Choose a prime step s_i asymptotic to
log i times phi(W_i)/W_i, different from both previous steps. This is
possible by the prime number theorem. In block i take multiples of s_i
coprime to W_i. This gives the required densities by CRT, with error
O(W_i) per block. Block positions have logarithm asymptotic to log i.

For a centre in a block of length B and fractional position t, choose
radii in [.30B,.40B] if t <= 1/4 or t >= 3/4, and [.80B,.90B]
otherwise. The endpoints then lie in two distinct blocks at index
distance at most two, since neighbouring lengths have ratio tending
to one. Prescribe divisibility by the two steps. Modulo the larger
factorial avoid the two forbidden residues for each prime (just one
for 2). CRT works since the steps are distinct and larger than that
factorial. The period is less than .1B eventually. Add a finite initial
segment starting at 2 to settle the other centres.

To prescribe gaps choose offsets q_0=0, q_j positive multiples of
(j+1)! with strictly increasing successive differences and any desired
growth lower bounds. The infinite pattern is admissible since modulo
p all terms from p-1 on vanish, as does q_0. In each large block
insert one translate of a slowly growing initial segment or a pair
of any prescribed even distance, scheduling each pair infinitely often.
Use only patterns of span at most s_i/8. Place them in the middle of
a full gap between multiples of s_i inside the block, far from its ends,
avoiding nonunits modulo W_i by CRT. There is room since W_i=o(s_i).
Each insertion costs O(s_i)=o(B/log i) points and stays increasingly
far from all other points. To separate base points across boundaries,
omit base points within sqrt(log i) of every block boundary from the
outset. This affects none of the
radius windows above. Bounded spans of at least three points must then
lie within one inserted pattern eventually. Thus the k-step limit
inferior equals q_k for k>=2.
-/

namespace OMA.R_mo_132973_R1

open Finset Filter Asymptotics
open scoped ENNReal

namespace Centres

theorem total {H : ℕ} {A : Finset ℕ} (h : A ⊆ range (H+1)) :
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    ∑ z ∈ range (2*H+1), r z = (A.card : ℝ)^2 := by
  have he := sum_card_fiberwise_eq_card_filter (A ×ˢ A) (range (2*H+1))
    (fun t => t.1 + t.2)
  rw [filter_true_of_mem] at he
  · rw [card_product, ← sq] at he
    dsimp only
    exact_mod_cast he
  · intro ⟨a,b⟩ hah
    obtain ⟨ha,hb⟩ := mem_product.mp hah
    have := mem_range.mp (h ha)
    have := mem_range.mp (h hb)
    simp only [mem_range]
    omega

theorem interpolate {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∑ i ∈ s, r i ^ 2) ^ 2 ≤ (∑ i ∈ s, r i) * ∑ i ∈ s, r i ^ 3 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (r i))
    (fun i => Real.sqrt (r i) * r i)
  have hh (i) : Real.sqrt (r i) * (Real.sqrt (r i) * r i) = r i ^ 2 := by
    rw [← mul_assoc, Real.mul_self_sqrt (hr i), sq]
  have hg (i) : (Real.sqrt (r i) * r i)^2 = r i ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (hr i)]; ring
  simpa only [hh,hg,Real.sq_sqrt (hr _)] using h

theorem squeeze {H : ℕ} (hH : 0 < H) {A : Finset ℕ} (ha : A ⊆ range (H+1)) :
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    (A.card : ℝ)^4 ≤ 3 * H * ∑ z ∈ range (2*H+1), r z ^ 2 := by
  let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
  change _ ≤ _ * ∑ z ∈ range (2*H+1), r z ^ 2
  have h := sum_mul_sq_le_sq_mul_sq (range (2*H+1)) (fun _ => (1:ℝ)) r
  have he : ∑ z ∈ range (2*H+1), r z = (A.card:ℝ)^2 := total ha
  simp only [one_mul,one_pow,he,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← pow_mul,show 2*2=4 by rfl] at h
  have hnn : 0 ≤ ∑ z ∈ range (2*H+1), r z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hnn)
  push_cast
  have : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  linarith

theorem density {B C L W M E F : ℝ} (hb : 0 < B) (hc : 0 < C) (hl : 0 < L)
    (hw : 0 < W) (hm : 0 ≤ M)
    (low : W^3 ≤ B * L^4 * E) (high : L^6 * F ≤ C * W^4)
    (hcs : E^2 ≤ M^2 * F) :
    W ≤ B * (C+1) * L * M := by
  have h : W^2 ≤ B^2*C*L^2*M^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < W^4 by positivity)
    calc
      W^2*W^4 = (W^3)^2 := by ring
      _ ≤ (B*L^4*E)^2 := pow_le_pow_left₀ (by positivity) low 2
      _ = (B^2*L^8)*E^2 := by ring
      _ ≤ (B^2*L^8)*(M^2*F) := by gcongr
      _ = (B^2*L^2*M^2)*(L^6*F) := by ring
      _ ≤ (B^2*L^2*M^2)*(C*W^4) := by gcongr
      _ = _ := by ring
  have h' : W^2 ≤ (B*(C+1)*L*M)^2 := by
    rw [mul_pow, mul_pow, mul_pow]
    exact h.trans (by gcongr; nlinarith)
  exact le_of_sq_le_sq h' (by positivity)

theorem dense_windows {k X H : ℕ} {B C : ℝ} (hb : 0 < B) (hc : 0 < C)
    (hk : 1 < k) (hH : k ≤ H) :
    let A := (range (H+1)).filter fun i => (X+i).Prime
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    (H:ℝ)^3 ≤ B * (Real.log k)^4 * (∑ z ∈ range (2*H+1), r z ^ 2) →
    (Real.log H)^6 * (∑ z ∈ range (2*H+1), r z ^ 3) ≤ C * (H:ℝ)^4 →
    (H:ℝ) ≤ B * (C+1) * Real.log k * A.card := by
  intro A r h1 h2
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  have hl := Real.log_pos hk'
  have hw : 0 < (H:ℝ) := by exact_mod_cast show 0 < H by omega
  have he : ∑ z ∈ range (2*H+1), r z = (A.card:ℝ)^2 := total (filter_subset _ _)
  have hcs := interpolate (range (2*H+1)) r (fun _ => Nat.cast_nonneg _)
  rw [he] at hcs
  refine density hb hc hl hw (Nat.cast_nonneg _) h1 (le_trans ?_ h2) hcs
  have hnl : Real.log (k:ℝ) ≤ Real.log (H:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hH)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hnl 6)
    (sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)

end Centres

namespace Centres

theorem slide {M k H X : ℕ} {f : ℕ → ℕ} (hm : k < M)
    (h : ∀ i < M, X ≤ f i ∧ f i ≤ X+H) (hf : Monotone f) :
    ∃ j < M-k, (M-k)*(f (j+k)-f j) ≤ k*H := by
  let l := M-k
  have e : (∑ i ∈ range l, f i) + (∑ i ∈ range k, f (l+i)) =
      (∑ i ∈ range k, f i) + ∑ i ∈ range l, f (i+k) := by
    rw [← sum_range_add, Nat.add_comm l k, sum_range_add]
    simp [Nat.add_comm k]
  have h1 : ∑ i ∈ range k, f (l+i) ≤ k*(X+H) := by
    simpa using sum_le_sum (s := range k) (f := fun i => f (l+i))
      (g := fun _ => X+H) (fun i hi => (h _ (by have := mem_range.mp hi; unfold l; omega)).2)
  have h2 : k*X ≤ ∑ i ∈ range k, f i := by
    simpa using sum_le_sum (s := range k) (f := fun _ => X) (g := f)
      (fun i hi => (h _ ((mem_range.mp hi).trans hm)).1)
  have he : (∑ i ∈ range l, (f (i+k)-f i)) + (∑ i ∈ range l, f i) =
      ∑ i ∈ range l, f (i+k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hf (by omega))
  have hu : ∑ i ∈ range l, (f (i+k)-f i) ≤ k*H := by
    rw [mul_add] at h1
    omega
  by_contra! hno
  have bad : ∑ _i ∈ range l, k*H < ∑ i ∈ range l, l*(f (i+k)-f i) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by unfold l; omega))
      fun i hi => hno i (mem_range.mp hi)
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at bad
  exact bad.not_ge (Nat.mul_le_mul_left _ hu)

theorem window_bounds {M H X : ℕ}
    (he : M = ((range (H+1)).filter fun i => (X+i).Prime).card) :
    ∀ i < M, X ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime X+i) ∧
      Nat.nth Nat.Prime (Nat.count Nat.Prime X+i) ≤ X+H := by
  intro i hi
  have h := Nat.count_add Nat.Prime X (H+1)
  rw [Nat.count_eq_card_filter_range (fun n => Nat.Prime (X+n)), ← he] at h
  constructor
  · rw [← Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime]; omega
  · by_contra! h'
    have := (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr
      (show X+(H+1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime X+i) by omega)
    omega

theorem concentrate {M k H X N : ℕ} {D : ℝ} (hk : 1 < k) (hd : 0 < D)
    (hkd : 2 * D < k) (hH : k^3 ≤ H) (hX : Nat.nth Nat.Prime N ≤ X)
    (he : M = ((range (H+1)).filter fun i => (X+i).Prime).card)
    (hu : (H:ℝ) ≤ D * Real.log k * M) :
    ∃ n ≥ N, (fun n : ℕ => ((Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n : ℕ) : ℝ≥0∞)) n ≤
      ENNReal.ofReal (2 * D * k * Real.log k) := by
  have hkp : 1 < (k:ℝ) := by exact_mod_cast hk
  have hl := Real.log_pos hkp
  have hsize : 2 * k < M := by
    by_contra! h
    have h' : (M:ℝ) ≤ 2*k := by exact_mod_cast h
    have hw : (k:ℝ)^3 ≤ H := by exact_mod_cast hH
    refine (hw.trans hu).not_gt ?_
    calc
      D * Real.log k * M ≤ D * k * (2 * (k:ℝ)) := by gcongr; exact Real.log_le_self (by positivity)
      _ = 2*D * (k:ℝ)^2 := by ring
      _ < (k:ℝ) * k^2 := by gcongr
      _ = _ := by ring
  let t := Nat.count Nat.Prime X
  let p := Nat.nth Nat.Prime
  obtain ⟨i,_,hi⟩ := slide (k := k) (by omega : k < M) (window_bounds he)
    (fun _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.add_le_add_left h _))
  have ht : N ≤ t := by
    have h := Nat.count_monotone Nat.Prime hX
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h
    exact h
  refine ⟨t+i, by omega, ?_⟩
  dsimp only
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  let w := p (t+i+k) - p (t+i)
  have hh : (M-k)*w ≤ k*H := by simpa only [w,p,t,add_assoc] using hi
  have hw : (M:ℝ)*w ≤ 2*k*(H:ℝ) := by
    have hw' : M*w ≤ 2*k*H := calc
      M*w ≤ (2*(M-k))*w := Nat.mul_le_mul_right _ (by omega)
      _ = 2*((M-k)*w) := by ring
      _ ≤ 2*(k*H) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
    exact_mod_cast hw'
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by exact_mod_cast show 0 < M by omega)
  calc
    (M:ℝ)*w ≤ 2*k*(H:ℝ) := hw
    _ ≤ 2*k*(D * Real.log k * M) := by gcongr
    _ = _ := by ring

end Centres

namespace Centres

theorem has_radius {n : ℕ} (gold : ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) (hn : 2 ≤ n) :
    {t : ℕ | t ≤ n-2 ∧ (n-t).Prime ∧ (n+t).Prime}.Nonempty := by
  obtain ⟨p,q,hp,hq,e⟩ := gold n hn
  have := hp.two_le
  have := hq.two_le
  rcases le_total p n with h | h
  · exact ⟨n-p, by omega, by rwa [show n-(n-p)=p by omega], by rwa [show n+(n-p)=q by omega]⟩
  · exact ⟨p-n, by omega, by rwa [show n-(p-n)=q by omega], by rwa [show n+(p-n)=p by omega]⟩

theorem cover_iff : (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
      ∀ n ∈ Icc 2 ⌊x⌋₊, ∃ r : ℕ, r ≤ n-2 ∧ (n-r).Prime ∧ (n+r).Prime ∧ (r:ℝ) ≤ D*x^ε) ↔
    (∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) ∧
    (let r := fun n : ℕ => sInf {t : ℕ | t ≤ n-2 ∧ (n-t).Prime ∧ (n+t).Prime}
    let f := fun x : ℝ => (((Icc 2 ⌊x⌋₊).sup r : ℕ) : ℝ)
    ∀ ε : ℝ, 0 < ε → f =O[atTop] (fun x : ℝ => x ^ ε)) := by
  let r := fun n : ℕ => sInf {t : ℕ | t ≤ n-2 ∧ (n-t).Prime ∧ (n+t).Prime}
  constructor
  · intro h
    constructor
    · intro n hn
      obtain ⟨D,_,hd⟩ := h 1 one_pos
      obtain ⟨x,hx,h'⟩ := (hd.and (eventually_ge_atTop (n:ℝ))).exists
      obtain ⟨t,ht,hp,hq,_⟩ := hx n (mem_Icc.mpr ⟨hn,Nat.le_floor h'⟩)
      exact ⟨n-t,n+t,hp,hq,by omega⟩
    · intro _ _ ε hε
      obtain ⟨D,hD,hd⟩ := h ε hε
      apply IsBigO.of_bound D
      filter_upwards [hd,eventually_ge_atTop (0:ℝ)] with x hx hx0
      change ‖(((Icc 2 ⌊x⌋₊).sup r : ℕ) : ℝ)‖ ≤ D * ‖x ^ ε‖
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
      have hle : (Icc 2 ⌊x⌋₊).sup r ≤ ⌊D*x^ε⌋₊ := by
        apply Finset.sup_le
        intro n hn
        obtain ⟨t,ht,hp,hq,hv⟩ := hx n hn
        exact (Nat.sInf_le (s := {u : ℕ | u ≤ n-2 ∧ (n-u).Prime ∧ (n+u).Prime})
          (show t ∈ _ from ⟨ht,hp,hq⟩)).trans (Nat.le_floor hv)
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  · rintro ⟨h,hf⟩ ε hε
    obtain ⟨D,hD,hf⟩ := (hf ε hε).exists_pos
    refine ⟨D,hD,?_⟩
    filter_upwards [hf.bound,eventually_ge_atTop (0:ℝ)] with x hx hx0
    intro n hn
    have hne : r n ≤ n-2 ∧ (n-r n).Prime ∧ (n+r n).Prime :=
      Nat.sInf_mem (has_radius h (mem_Icc.mp hn).1)
    refine ⟨r n,hne.1,hne.2.1,hne.2.2,?_⟩
    change ‖(((Icc 2 ⌊x⌋₊).sup r : ℕ) : ℝ)‖ ≤ D * ‖x ^ ε‖ at hx
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    exact (Nat.cast_le.mpr (le_sup hn)).trans hx

end Centres

namespace Centres

theorem energy_lower {X H k : ℕ} {D : ℝ} (hd : 0 < D) (hk : 1 < k)
    (hw : k^3 ≤ H) (hH : (H:ℝ) ≤ D * (k:ℝ)^3 * Real.log k)
    (hs : k^3 ≤ ((range (H+1)).filter fun i => (X+i).Prime).card) :
    let A := (range (H+1)).filter fun i => (X+i).Prime
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    (H:ℝ)^3 ≤ 3*D^4 * (Real.log k)^4 * (∑ z ∈ range (2*H+1), r z ^ 2) := by
  intro A r
  have hx : 0 < H := lt_of_lt_of_le (by positivity) hw
  have he : (A.card : ℝ)^4 ≤ 3 * H * ∑ z ∈ range (2*H+1), r z ^ 2 :=
    squeeze hx (filter_subset _ _)
  have hA : (k:ℝ)^3 ≤ A.card := by exact_mod_cast hs
  have hl : 0 < Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast hk)
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by exact_mod_cast hx)
  calc
    (H:ℝ)*H^3 = (H:ℝ)^4 := by ring
    _ ≤ (D*(k:ℝ)^3*Real.log k)^4 := pow_le_pow_left₀ (by positivity) hH _
    _ = D^4 * (Real.log k)^4 * ((k:ℝ)^3)^4 := by ring
    _ ≤ D^4 * (Real.log k)^4 * (A.card:ℝ)^4 := by gcongr
    _ ≤ D^4 * (Real.log k)^4 * (3 * H * ∑ z ∈ range (2*H+1), r z ^ 2) := by gcongr
    _ = _ := by ring

theorem range_count {n X H j : ℕ} (hx : X = Nat.nth Nat.Prime n)
    (he : Nat.nth Nat.Prime (n+j) ≤ X+H) :
    j ≤ ((range (H+1)).filter fun i => (X+i).Prime).card := by
  have h := Nat.count_add Nat.Prime X (H+1)
  rw [Nat.count_eq_card_filter_range (fun k => Nat.Prime (X+k))] at h
  have hu := Nat.count_monotone Nat.Prime (he.trans (show X+H ≤ X+(H+1) by omega))
  have heq : Nat.count Nat.Prime X = n := by
    rw [hx, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hu
  omega

theorem necessary (h : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      liminf (fun n : ℕ => ((Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n : ℕ) : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (C * (k : ℝ) * Real.log k)) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N : ℕ,
      ∃ H X : ℕ, k^3 ≤ H ∧ H ≤ X ∧ N ≤ X ∧
        let A := (range (H+1)).filter fun i => (X+i).Prime
        let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
        (H:ℝ)^3 ≤ B * (Real.log k)^4 * (∑ z ∈ range (2*H+1), r z ^ 2) := by
  obtain ⟨C,hc,K,hg⟩ := h
  let D := (3*C+1)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨3*D^4, by positivity, max K 3, ?_⟩
  intro k hk N
  have hk3 : 3 ≤ k := by omega
  have hj : K ≤ k^3 := by
    have hk' : k ≤ k^3 := Nat.le_self_pow (by decide) _
    omega
  have hl : 1 ≤ Real.log (k:ℝ) :=
    le_trans (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (x := 3) (by norm_num)
      (by exact_mod_cast hk3))
  let H := ⌊D * (k:ℝ)^3 * Real.log k⌋₊
  have hd' : 1 ≤ D := by unfold D; linarith
  have hH : k^3 ≤ H := by
    apply Nat.le_floor
    push_cast
    calc
      (k:ℝ)^3 = 1*(k:ℝ)^3*1 := by ring
      _ ≤ _ := by gcongr
  have hg' : liminf (fun n : ℕ => ((Nat.nth Nat.Prime (n + k^3) - Nat.nth Nat.Prime n : ℕ) : ℝ≥0∞)) atTop <
      ENNReal.ofReal (D * (k:ℝ)^3 * Real.log k) := by
    refine (hg _ hj).trans_lt ?_
    rw [Nat.cast_pow, Real.log_pow, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    unfold D
    push_cast
    nlinarith [show 0 < (k:ℝ)^3 * Real.log k by positivity]
  have hfre := frequently_lt_of_liminf_lt (h := hg')
  obtain ⟨n,hn,hg''⟩ := frequently_atTop.mp hfre (max H N)
  let X := Nat.nth Nat.Prime n
  have hn' : n ≤ X := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  have hh : Nat.nth Nat.Prime (n+k^3) - X ≤ H := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hg''
    exact Nat.le_floor hg''.le
  refine ⟨H,X,hH,by omega,by omega,?_⟩
  exact energy_lower hd (by omega) hH (Nat.floor_le (by positivity))
    (range_count (n := n) rfl (by omega))

end Centres

namespace Centres

theorem peak_to_gaps
    (h1 : ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N : ℕ,
      ∃ H X : ℕ, k^3 ≤ H ∧ H ≤ X ∧ N ≤ X ∧
        let A := (range (H+1)).filter fun i => (X+i).Prime
        let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
        (H:ℝ)^3 ≤ B * (Real.log k)^4 * (∑ z ∈ range (2*H+1), r z ^ 2))
    (h2 : ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, ∀ H X : ℕ, H₀ ≤ H → H ≤ X →
    let A := (range (H+1)).filter fun i => (X+i).Prime
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    (Real.log H)^6 * (∑ z ∈ range (2*H+1), r z ^ 3) ≤ C * (H:ℝ)^4) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      liminf (fun n : ℕ => ((Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n : ℕ) : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (C * (k : ℝ) * Real.log k) := by
  obtain ⟨B,hb,L,hb'⟩ := h1
  obtain ⟨C,hc,R,hc'⟩ := h2
  let D := B * (C+1)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2*D,by positivity, max (max L R) (⌊2*D⌋₊+2),?_⟩
  intro k hk
  have hd' : 2*D < (k:ℝ) := calc
    _ < (⌊2*D⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
    _ ≤ _ := by exact_mod_cast show ⌊2*D⌋₊+1 ≤ k by omega
  refine liminf_le_of_frequently_le ?_
  rw [frequently_atTop]
  intro N
  obtain ⟨H,X,hw,hx,hn,hlow⟩ := hb' k (by omega) (Nat.nth Nat.Prime N)
  have hk3 : k ≤ k^3 := Nat.le_self_pow (by decide) _
  have hu := dense_windows (k := k) (H := H) (X := X) hb hc (by omega)
    (by omega) hlow (hc' H X (by omega) hx)
  exact concentrate (by omega) hd hd' hw hn rfl hu

end Centres

namespace Centres

open Chebyshev Real
open ArithmeticFunction hiding log

theorem psi_layer (n d : ℕ) :
    psi ((n:ℝ)/d) = ∑ i ∈ Icc 1 (n/d), vonMangoldt i := by
  rw [psi_eq_sum_Icc, Nat.floor_div_natCast, Nat.floor_natCast,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  have e : Ioc 0 (n/d) = Icc 1 (n/d) := by ext; simp; omega
  simp [e]

/-- The hyperbola sum is log of the factorial. -/
theorem factorial_transform (n : ℕ) :
    ∑ d ∈ Icc 1 n, psi ((n:ℝ)/d) = ∑ m ∈ Icc 1 n, log m := by
  simp_rw [psi_layer, ← vonMangoldt_sum,
    ← Nat.sum_divisorsAntidiagonal (fun i _ => vonMangoldt i)]
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun u _ => ⟨u.2*u.1,(u.2,u.1)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d,i⟩ hu
    simp only [mem_sigma, mem_Icc] at hu
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
    have hd : 0 < d := hu.1.1
    have hi : 0 < i := hu.2.1
    exact ⟨⟨Nat.mul_pos hi hd, (Nat.le_div_iff_mul_le hd).mp hu.2.2⟩,trivial,by positivity⟩
  · rintro ⟨d,i⟩ _ ⟨e,j⟩ _ he
    have he' := congrArg (fun u : (Σ _m : ℕ, ℕ × ℕ) => u.2) he
    have h1 : d = e := congrArg Prod.snd he'
    have h2 : i = j := congrArg Prod.fst he'
    rw [h1,h2]
  · rintro ⟨m,i,d⟩ hm
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hm
    obtain ⟨⟨_,hle⟩,he,hne⟩ := hm
    subst m
    have hi : 0 < i := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    have hd : 0 < d := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    refine ⟨⟨d,i⟩,?_,rfl⟩
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_left d hi).trans hle⟩,
      mem_Icc.mpr ⟨hi,(Nat.le_div_iff_mul_le hd).mpr hle⟩⟩
  · intros; rfl

theorem factorial_upper (n : ℕ) : ∑ d ∈ Icc 1 n, psi ((n:ℝ)/d) ≤ n * log (n:ℝ) := by
  rw [factorial_transform]
  calc
    _ ≤ ∑ _m ∈ Icc 1 n, log (n:ℝ) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      exact log_le_log (by positivity) (by exact_mod_cast h2)
    _ = _ := by simp

theorem harmonic_lower {n : ℕ} (hn : 0 < n) :
    log (n:ℝ) ≤ ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ := by
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  exact (log_le_log (by positivity) (show (n:ℝ) ≤ ((n+1:ℕ):ℝ) by push_cast; linarith)).trans
    (by simpa only [Rat.cast_inv,Rat.cast_natCast] using h)

end Centres

namespace Centres

open Chebyshev Real
open ArithmeticFunction hiding log

/-- The weighted excess at the first t divisors cannot exceed the
global deficit allowance. -/
theorem excess {Y : ℝ} (h : ∀ y : ℝ, y ≤ psi y + Y) {t n : ℕ}
    (ht : t ≤ n) (hn : 0 < n) :
    ∑ d ∈ Icc 1 t, (psi ((n:ℝ)/d) + Y - n/(d:ℝ)) ≤ n * Y := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (t := Icc 1 n)
    (Icc_subset_Icc_right ht) (fun d _ _ => sub_nonneg.mpr (h ((n:ℝ)/d))))
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,div_eq_mul_inv,← mul_sum]
  have h1 := factorial_upper n
  simp only [div_eq_mul_inv] at h1
  linarith [mul_le_mul_of_nonneg_left (harmonic_lower hn) (Nat.cast_nonneg (α := ℝ) n)]

theorem finite_obstruction {Y : ℝ} (hy : 0 < Y) (h : ∀ y : ℝ, y ≤ psi y + Y)
    (t : ℕ) (ht : 1 < t)
    (h' : ∀ y : ℝ, (t:ℝ) ≤ y → y + 4*Y*y/log y ≤ psi y) : False := by
  let n := t^2
  have htn : t ≤ n := Nat.le_self_pow (by decide) _
  have hn : 0 < n := by unfold n; positivity
  have ht' : 1 < (t:ℝ) := by exact_mod_cast ht
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (ht.trans_le htn)
  have hl := log_pos hn'
  have hl' := log_pos ht'
  have hh (d : ℕ) (hd : d ∈ Icc 1 t) :
      4*Y*n/log n * (d:ℝ)⁻¹ ≤ psi ((n:ℝ)/d) + Y - n/(d:ℝ) := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hd
    have hd0 : 0 < (d:ℝ) := by positivity
    have hy' : (t:ℝ) ≤ n/(d:ℝ) := by
      apply (le_div_iff₀ hd0).mpr
      unfold n
      rw [Nat.cast_pow,sq]
      gcongr
    have hz : (n:ℝ)/d ≤ n := div_le_self (by positivity) (by exact_mod_cast ha)
    have hlog := Real.log_pos (ht'.trans_le hy')
    have hx := Real.log_le_log (zero_lt_one.trans (ht'.trans_le hy')) hz
    have hi : 4*Y*((n:ℝ)/d)/log n ≤ 4*Y*((n:ℝ)/d)/log ((n:ℝ)/d) := by gcongr
    rw [show 4*Y*n/log n * (d:ℝ)⁻¹ = 4*Y*((n:ℝ)/d)/log n by ring]
    linarith only [hi, h' ((n:ℝ)/d) hy',hy]
  have bound : (4*Y*n/log n) * log t ≤ n*Y := calc
    _ ≤ 4*Y*n/log n * ∑ d ∈ Icc 1 t, (d:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (harmonic_lower (by omega)) (by positivity)
    _ = _ := mul_sum _ _ _
    _ ≤ _ := sum_le_sum hh
    _ ≤ _ := excess h htn hn
  rw [show log (n:ℝ) = 2*log (t:ℝ) by unfold n; rw [Nat.cast_pow,log_pow]; norm_num] at bound
  rw [show 4*Y*n/(2*log (t:ℝ))*log (t:ℝ) = 2*n*Y by field_simp; ring] at bound
  nlinarith [mul_pos (show 0 < (n:ℝ) by positivity) hy]

theorem no_large_excess :
    ¬ ∀ B : ℝ, 0 < B → ∀ᶠ y : ℝ in atTop, y + B*y/log y ≤ psi y := by
  intro h
  obtain ⟨Y,hY⟩ := (eventually_atTop.1 ((h 1 one_pos).and (eventually_ge_atTop 2)))
  have hy : 0 < Y := by linarith [(hY Y le_rfl).2]
  have h0 (y : ℝ) : y ≤ psi y + Y := by
    rcases le_total y Y with hle|hle
    · linarith [psi_nonneg y]
    have hx : 1 < y := by linarith [(hY y hle).2]
    have hlog := log_pos hx
    have : 0 ≤ 1*y/log y := by positivity
    linarith [(hY y hle).1]
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h (4*Y) (by positivity))
  obtain ⟨t,ht⟩ := exists_nat_gt (max R 2)
  obtain ⟨hr,ht⟩ := max_lt_iff.mp ht
  have ht' : 2 < t := by exact_mod_cast ht
  exact finite_obstruction hy h0 t (by omega) fun y hle => hR y (hr.le.trans hle)

end Centres

namespace Centres

open Chebyshev Real
open ArithmeticFunction hiding log

theorem algebraic_excess {y P M D A B K U : ℝ} (hy : 1 < y) (hp : 0 ≤ P)
    (hm : 0 < M) (ha : 0 < A) (hu : 0 < U)
    (hu' : U = 2*(A*D+B+K)) (hl : 2*(A*D) ≤ log y)
    (hl' : D*exp U ≤ log y) (hm' : M ≤ D*y/log y)
    (h : y ≤ P*log M + A*M) (hθ : P - theta y/log y ≤ K*(y/(log y)^2)) :
    y + B*y/log y ≤ psi y := by
  have hlog := log_pos hy
  have hy' := zero_lt_one.trans hy
  have hmu : log M ≤ log y - U := by
    rw [log_le_iff_le_exp hm,exp_sub,exp_log hy']
    refine hm'.trans ?_
    rw [div_le_div_iff₀ hlog (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left hl' hy'.le]
  have hm'' := (le_div_iff₀ hlog).mp hm'
  have he : y*log y ≤ P*(log y)^2 - U*(P*log y) + A*D*y := by
    have h0 := h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hmu hp) _)
    linarith only [mul_le_mul_of_nonneg_right h0 hlog.le,
      mul_le_mul_of_nonneg_left hm'' ha.le]
  have hp' : y ≤ 2 * (P*log y) := by
    apply le_of_mul_le_mul_right _ hlog
    linarith only [he, mul_le_mul_of_nonneg_right hl hy'.le,show 0 ≤ U*(P*log y) by positivity]
  have hi : y*log y + (B+K)*y ≤ P*(log y)^2 := by
    linarith only [he, mul_le_mul_of_nonneg_left hp' hu.le, congrArg (fun t => t * y) hu']
  have hc := hθ
  field_simp at hc
  have ht := mul_le_mul_of_nonneg_right (theta_le_psi y) hlog.le
  rw [← mul_one (psi y)]
  field_simp
  linarith only [ht,hc,hi]

theorem pi_double_upper :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ y : ℝ in atTop,
      (Nat.primeCounting (2*⌊y⌋₊) : ℝ) ≤ D*y/log y := by
  refine ⟨2*(log 4+1), by have := log_pos (show (1:ℝ)<4 by norm_num); positivity, ?_⟩
  have ht : Tendsto (fun y : ℝ => 2*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_primeCounting_le one_pos),
    eventually_gt_atTop (1:ℝ)] with y h hy
  have hx : 0 < y := by linarith
  have hm : 2*⌊y⌋₊ ≤ ⌊2*y⌋₊ := by
    apply Nat.le_floor
    push_cast
    gcongr
    exact Nat.floor_le hx.le
  apply le_trans (Nat.cast_le.mpr (Nat.monotone_primeCounting hm))
  refine h.trans ?_
  have : 0 < log (4:ℝ) := log_pos (by norm_num)
  rw [show 2*(log 4+1)*y = (log 4+1)*(2*y) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (log_pos hy)
    (log_le_log hx (by linarith))

theorem pi_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.primeCounting n :=
  (show 1 ≤ Nat.primeCounting 2 by decide).trans (Nat.monotone_primeCounting hn)

/-- An elementary substitute for the second term of the prime number
theorem. No asymptotic expansion for the prime counting function is used. -/
theorem counting_obstruction (C : ℝ) (hc : 0 ≤ C) :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) * log (Nat.primeCounting (2*n)) +
      C * Nat.primeCounting (2*n) < n := by
  by_contra h
  have h' : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ (Nat.primeCounting n : ℝ) *
      log (Nat.primeCounting (2*n)) + C * Nat.primeCounting (2*n) := by
    simpa only [not_frequently,not_lt] using h
  obtain ⟨D,hd,hd'⟩ := pi_double_upper
  obtain ⟨K,hk,hk'⟩ := primeCounting_sub_theta_div_log_isBigO.exists_pos
  apply no_large_excess
  intro B hb
  let A := C+1
  let U := 2*(A*D+B+K)
  have ha : 0 < A := by unfold A; positivity
  have hu : 0 < U := by unfold U; positivity
  filter_upwards [tendsto_nat_floor_atTop.eventually h',hd',hk'.bound,
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop (2*(A*D))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (D*exp U))] with y h0 h1 h2 hy h3 h4
  have hyp := zero_lt_one.trans hy
  have hlog := log_pos hy
  have hm : (1:ℝ) ≤ Nat.primeCounting (2*⌊y⌋₊) := by
    have hn : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy.le)
    exact_mod_cast pi_two (show 2 ≤ 2*⌊y⌋₊ by omega)
  apply algebraic_excess (P := (Nat.primeCounting ⌊y⌋₊:ℝ)) hy (Nat.cast_nonneg _)
    (zero_lt_one.trans_le hm) ha hu rfl h3 h4 h1
  · unfold A
    linarith only [h0,hm,Nat.lt_floor_add_one y]
  · refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ y / log y ^ 2 by positivity)] using h2

end Centres

namespace Centres

open Chebyshev Real
open ArithmeticFunction hiding log

open scoped Topology

theorem log_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop, log x ≤ δ*x := by
  filter_upwards [isLittleO_log_id_atTop.bound hδ,eventually_ge_atTop (0:ℝ)] with y h hy
  rw [id_eq,Real.norm_of_nonneg hy,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem pi_lower : ∀ᶠ x : ℝ in atTop,
    x/4 ≤ Nat.primeCounting ⌊x⌋₊ * log x := by
  have ht : Tendsto (fun x : ℝ => x+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually (log_small (by norm_num : (0:ℝ)<1/8)),
    eventually_ge_atTop (10:ℝ)] with x h hx
  have hx' : 1 < x := by linarith
  have hp := (div_le_iff₀ (log_pos hx')).mp (pi_ge' hx')
  nlinarith [log_two_gt_d9]

theorem count_upper_shift (n d : ℕ) :
    Nat.primeCounting (n+d) ≤ Nat.primeCounting n+d := by
  change Nat.count Nat.Prime (n+d+1) ≤ Nat.count Nat.Prime (n+1)+d
  rw [show n+d+1=n+1+d by omega,Nat.count_add]
  exact Nat.add_le_add_left (Nat.count_le _) _

theorem small_shift {R : ℝ → ℕ}
    (h : (fun x : ℝ => (R x:ℝ)) =O[atTop] (fun x : ℝ => x ^ (1/2:ℝ))) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x+R x⌋₊ : ℝ) /
      Nat.primeCounting ⌊x⌋₊) atTop (𝓝 1) := by
  obtain ⟨D,hd,hd'⟩ := h.exists_pos
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro u hu
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have hp : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      exact_mod_cast (show 0 < Nat.primeCounting ⌊x⌋₊ from pi_two hn)
    exact hu.trans_le ((one_le_div hp).mpr
      (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono (by simp)))))
  · intro u hu
    let δ := (u-1)/(16*D)
    have hδ : 0 < δ := by unfold δ; exact div_pos (by linarith) (by positivity)
    filter_upwards [eventually_ge_atTop (2:ℝ),pi_lower,hd'.bound,
      tendsto_sqrt_atTop.eventually (log_small hδ)] with x hx hl hr hlog
    have hx' : 1 < x := by linarith
    have hx0 := zero_lt_one.trans hx'
    have hpos := log_pos hx'
    have hh : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := pos_of_mul_pos_left
      ((by positivity : 0 < x/4).trans_le hl) hpos.le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),← sqrt_eq_rpow,
      Real.norm_of_nonneg (sqrt_nonneg _)] at hr
    rw [Real.log_sqrt hx0.le] at hlog
    have hh' : (R x:ℝ) * log x < (u-1) * (Nat.primeCounting ⌊x⌋₊ * log x) := calc
      _ ≤ D*√x * (2*(δ*√x)) := mul_le_mul hr (by linarith) hpos.le (by positivity)
      _ = (u-1)*(x/8) := by
        unfold δ
        field_simp
        nlinarith [Real.sq_sqrt hx0.le]
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    rw [Nat.floor_add_natCast hx0.le,div_lt_iff₀ hh]
    have he : (R x:ℝ) < (u-1) * Nat.primeCounting ⌊x⌋₊ :=
      lt_of_mul_lt_mul_right (by rwa [mul_assoc]) hpos.le
    have hu' : (Nat.primeCounting (⌊x⌋₊ + R x) : ℝ) ≤ Nat.primeCounting ⌊x⌋₊+(R x:ℝ) :=
      by exact_mod_cast count_upper_shift ⌊x⌋₊ (R x)
    linarith

/-- The first intermediate question has an affirmative answer already
from the bound with exponent one half. -/
theorem radius_shift (h : let r := fun n : ℕ => sInf {t : ℕ | t ≤ n-2 ∧ (n-t).Prime ∧ (n+t).Prime}
    let f := fun x : ℝ => (((Icc 2 ⌊x⌋₊).sup r : ℕ) : ℝ)
    ∀ ε : ℝ, 0 < ε → f =O[atTop] (fun x : ℝ => x ^ ε)) :
    let r := fun n : ℕ => sInf {t : ℕ | t ≤ n-2 ∧ (n-t).Prime ∧ (n+t).Prime}
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x+((Icc 2 ⌊x⌋₊).sup r : ℕ)⌋₊ : ℝ) /
      Nat.primeCounting ⌊x⌋₊) atTop (𝓝 1) :=
  small_shift (h _ (by norm_num))

end Centres

namespace Centres

open Chebyshev Real
open ArithmeticFunction hiding log

theorem order_zero {n t : ℕ} (hp : (n-t).Prime)
    (hq : (n+t).Prime) (h : Nat.primeCounting (n+t) - Nat.primeCounting (n-t) = 0) :
    n.Prime := by
  by_cases hh : t = 0
  · simpa [hh] using hp
  have hl := Nat.count_monotone Nat.Prime (show n-t+1 ≤ n+t by omega)
  change Nat.count Nat.Prime (n+t+1)-Nat.count Nat.Prime (n-t+1)=0 at h
  rw [Nat.count_succ,if_pos hq] at h
  omega

theorem bucket_total {x M P : ℕ} (hm : 1 ≤ M) (hp : P ≤ M) {c : ℕ → ℕ}
    (hs : ∀ n ∈ Icc 2 x, c n ≤ M) (hz : ((Icc 2 x).filter fun n => c n = 0).card ≤ P)
    (A : ℝ) (hu : ∀ k ∈ Icc 1 M,
      (((Icc 2 x).filter fun n => c n = k).card:ℝ) ≤ (P:ℝ)/k+A) :
    (x:ℝ) ≤ P * log (M:ℝ) + (A+3) * M := by
  let b (k : ℕ) : ℝ := ((Icc 2 x).filter fun n => c n = k).card
  have he : ∑ k ∈ Icc 0 M, b k = ((Icc 2 x).card:ℝ) := by
    have he := sum_card_fiberwise_eq_card_filter (Icc 2 x) (Icc 0 M) c
    rw [filter_true_of_mem (by intro n hn; exact mem_Icc.mpr ⟨Nat.zero_le _,hs n hn⟩)] at he
    unfold b
    exact_mod_cast he
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le M),
    show Ioc 0 M = Icc 1 M by ext; simp; omega] at he
  have hu' : ∑ k ∈ Icc 1 M, b k ≤ (P:ℝ) * (1+log (M:ℝ)) + M*A := calc
    _ ≤ ∑ k ∈ Icc 1 M, ((P:ℝ)/k+A) := sum_le_sum hu
    _ = (P:ℝ) * (harmonic M:ℝ) + M*A := by
      simp only [sum_add_distrib,div_eq_mul_inv,← mul_sum,sum_const,nsmul_eq_mul,
        harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.card_Icc,
        Nat.add_sub_cancel]
    _ ≤ _ := by gcongr; exact harmonic_le_one_add_log M
  have hz' : b 0 ≤ (P:ℝ) := Nat.cast_le.mpr hz
  have hp' : (P:ℝ) ≤ M := by exact_mod_cast hp
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hx : (x:ℝ) ≤ ((Icc 2 x).card:ℝ)+1 := by
    exact_mod_cast (show x ≤ (Icc 2 x).card+1 by rw [Nat.card_Icc]; omega)
  linarith

/-- The proposed bounded error is impossible. Even a one-sided upper
bound fails arbitrarily far out. Any choice of representations works. -/
theorem unbounded_overcount {r : ℕ → ℕ} (hr : ∀ n, 2 ≤ n →
    r n ≤ n-2 ∧ (n-r n).Prime ∧ (n+r n).Prime) {A : ℝ} (ha : 0 ≤ A) :
    let c := fun n => Nat.primeCounting (n+r n) - Nat.primeCounting (n-r n)
    ∃ᶠ x : ℕ in atTop, ∃ k ∈ Icc 1 (Nat.primeCounting (2*x)),
      (Nat.primeCounting x:ℝ)/k + A < ((Icc 2 x).filter fun n => c n = k).card := by
  intro c
  refine ((counting_obstruction (A+3) (by positivity)).and_eventually
    (eventually_ge_atTop 2)).mono ?_
  rintro x ⟨hx,h2⟩
  by_contra! h
  have hp := Nat.monotone_primeCounting (show x ≤ 2*x by omega)
  refine hx.not_ge (bucket_total ((pi_two h2).trans hp) hp ?_ ?_ A h)
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact (Nat.sub_le _ _).trans
      (Nat.monotone_primeCounting (by have := (hr n h1).1; omega))
  · rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨hn,hx⟩ := mem_Icc.mp hn
    obtain ⟨ht,hl,hu⟩ := hr n hn
    exact Nat.mem_primesLE.mpr ⟨hx,order_zero hl hu he⟩

theorem alpha_fails (gold : ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) {A : ℝ} (ha : 0 ≤ A) :
    let r := fun n : ℕ => sInf {t : ℕ | t ≤ n-2 ∧ (n-t).Prime ∧ (n+t).Prime}
    let c := fun n => Nat.primeCounting (n+r n) - Nat.primeCounting (n-r n)
    ∃ᶠ x : ℕ in atTop, ∃ k ∈ Icc 1 (Nat.primeCounting (2*x)),
      (Nat.primeCounting x:ℝ)/k + A < ((Icc 2 x).filter fun n => c n = k).card := by
  intro r
  exact unbounded_overcount (r := r) (fun _ hn => Nat.sInf_mem (has_radius gold hn)) ha

end Centres

open Centres

/-- A lower bound for the number of equal sums of primes on some intervals.
The centre of each pair has two ordered roles for distinct summands. The
common factor of two in the sums is irrelevant. No upper bound is placed
on the length H, which may vary with N. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
      ∀ n ∈ Icc 2 ⌊x⌋₊, ∃ r : ℕ, r ≤ n-2 ∧ (n-r).Prime ∧ (n+r).Prime ∧ (r:ℝ) ≤ D*x^ε) →
  ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N : ℕ,
      ∃ H X : ℕ, k^3 ≤ H ∧ H ≤ X ∧ N ≤ X ∧
        let A := (range (H+1)).filter fun i => (X+i).Prime
        let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
        (H:ℝ)^3 ≤ B * (Real.log k)^4 * (∑ z ∈ range (2*H+1), r z ^ 2)

/-- A uniform sieve upper bound for three pairs with the same sum.
Only the diameter enters the logarithm. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, ∀ H X : ℕ, H₀ ≤ H → H ≤ X →
    let A := (range (H+1)).filter fun i => (X+i).Prime
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    (Real.log H)^6 * (∑ z ∈ range (2*H+1), r z ^ 3) ≤ C * (H:ℝ)^4

theorem converse (h : (∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) →
    (let r := fun n : ℕ => sInf {t : ℕ | t ≤ n-2 ∧ (n-t).Prime ∧ (n+t).Prime}
    let f := fun x : ℝ => (((Icc 2 ⌊x⌋₊).sup r : ℕ) : ℝ)
    ∀ ε : ℝ, 0 < ε → f =O[atTop] (fun x : ℝ => x ^ ε)) →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      liminf (fun n : ℕ => ((Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n : ℕ) : ℝ≥0∞)) atTop ≤ ENNReal.ofReal (C * (k : ℝ) * Real.log k)) : H1 := by
  intro hcover
  obtain ⟨hg,hr⟩ := cover_iff.mp hcover
  exact necessary (h hg hr)

theorem main : H1 → H2 → type_of% @OMA.S_mo_132973.main := by
  intro h1 h2 hg hr
  exact peak_to_gaps (h1 (cover_iff.mpr ⟨hg,hr⟩)) h2

end OMA.R_mo_132973_R1
