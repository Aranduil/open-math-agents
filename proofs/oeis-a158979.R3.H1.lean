import OMAReductions.R_oeis_a158979_R3

/-!
# A158979, proof of the short mean via Euler products and a positive Dirichlet inverse

Credit: @0thomas

For each prime p congruent to 1 modulo 8 that does not divide a, let r = 1/(p-1).
Use zero otherwise. The signed sublist model b has generating series
(1-3rX)/(1+rX). Its Dirichlet inverse g is nonnegative and dominates |b|.
For A(t) the sum of b(d) times the positive part of t-log d, we have
sum g(d) A(t-log d) = t for all nonnegative t.

We prove the necessary bound on g without assuming a prime number theorem.
The zeta function and the three nonprincipal real characters modulo 8
cancel the linear terms in the Euler factors. Exact rational bounds through
512 and a telescoping bound beyond give an upper bound of 3/16 on
(s-1) times each partial sum of g(d) d^(1-s) for s close enough to 1 from
above. If A were eventually bounded by 5.32, its convolution identity would
force the cumulative mass of g through exp(t) to be at least t/5.32 - O(1).
Summing on a geometric grid gives a contradiction since 5.32 * 3/16 < 1.
Contraction and rounding now give arbitrarily late blocks on the model side.

For a selected product d, write d*j for the product of prime powers up
through the final chosen copy of each prime. If p has exponent k in d
and exponent h in j then there are binom(h+k-1,k-1) possibilities.
The resulting multiplicative weight v_d(j) has an explicit Euler product.
Restrict to j ≤ N^(1/20). Each root-count error is bounded by the local
density times d*j ≤ N^(19/20). To bound the model tail, compare the
sums of v_d(j)/j and v_d(j)/sqrt(j). The increase is absorbed by the
positive inverse and a factor O(d^(1/100)).

A discarded sublist forces a square divisor r² with N^(1/40) < r ≤ N^(37/40).
For these indices the large primes contribute little to the number of sublists.
For the small primes use 2^200 ≤ 17^49 and bound large smooth parts separately
by summing over the smooth numbers with a small negative exponent.

The last part proves the two finite inputs independently. The enumeration
uses Pascal's identity and a divisor sum of the binomial weights. The local
root count uses the elements of order eight in the unit group at an odd
prime power and then the Chinese remainder theorem. The two remaining
estimates in R3, beyond the short mean, are separate problems.
-/

namespace OMA.A158979Short

open Finset Real Filter Topology
open ArithmeticFunction (IsMultiplicative isMultiplicative_one)

/-! The inverse of the expected signed sublist counts is pointwise nonnegative.
At a prime with four roots let r = 1/(p-1), and take r = 0 otherwise.
The local power series are (1-3rX)/(1+rX) and its reciprocal. -/

lemma assemble (w : ℕ → ℕ → ℝ) :
    ∃ a : ArithmeticFunction ℝ, a.IsMultiplicative ∧
      (∀ n : ℕ, n ≠ 0 → a n = n.factorization.prod w) ∧
      ∀ p k : ℕ, p.Prime → a (p^(k+1)) = w p (k+1) := by
  let a : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else n.factorization.prod w, by simp⟩
  have ha (n : ℕ) (hn : n ≠ 0) : a n = n.factorization.prod w := if_neg hn
  refine ⟨a, IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩, ha, ?_⟩
  · rw [ha 1 (by decide)]
    simp
  · intro m n hm hn hco
    rw [ha _ (mul_ne_zero hm hn), ha _ hm, ha _ hn, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index_of_disjoint
      (by simpa only [Nat.support_factorization] using hco.disjoint_primeFactors) w
  · intro p k hp
    rw [ha _ (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
    simp only [Finsupp.prod, Finsupp.support_single p (Nat.succ_ne_zero k), prod_singleton, Finsupp.single_eq_same]

lemma local_inverse (b g : ℕ → ℝ) (r : ℝ)
    (b0 : b 0 = 1) (g0 : g 0 = 1)
    (hb : ∀ i, b (i+1) = -4 * r * (-r)^i)
    (hg : ∀ i, g (i+1) = 4 * r * (3*r)^i) (k : ℕ) :
    (∑ i ∈ range (k+1), b i * g (k-i)) = if k = 0 then 1 else 0 := by
  induction k with
  | zero => simp [b0, g0]
  | succ k ih =>
    rw [sum_range_succ', sum_range_succ']
    rw [sum_range_succ'] at ih
    simp only [Nat.add_sub_add_right, Nat.sub_zero, b0, one_mul, Nat.succ_ne_zero, if_false] at *
    have h : (∑ i ∈ range k, b (i+1+1) * g (k-(i+1))) =
        -r * ∑ i ∈ range k, b (i+1) * g (k-(i+1)) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by rw [hb, hb, pow_succ]; ring
    rw [h, hb 0, hg k]
    cases k with
    | zero => simp [g0]
    | succ k =>
      rw [hg k] at ih ⊢
      rw [if_neg (Nat.succ_ne_zero _)] at ih
      rw [pow_succ]
      linear_combination -r * ih

lemma inverse_at_powers (b g : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative) (hg : g.IsMultiplicative)
    (r : ℕ → ℝ)
    (hbp : ∀ p k : ℕ, p.Prime → b (p^(k+1)) = -4 * r p * (-r p)^k)
    (hgp : ∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4 * r p * (3*r p)^k) :
    b * g = 1 := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hb.mul hg) _ isMultiplicative_one).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => b d * g e),
    Nat.sum_divisors_prime_pow hp, ArithmeticFunction.one_apply]
  have hid : p ^ k = 1 ↔ k = 0 := by
    conv => lhs; rhs; rw [← pow_zero p]
    exact Nat.pow_right_inj hp.one_lt
  simp only [hid]
  refine Eq.trans ?_ (local_inverse (fun i => b (p^i)) (fun i => g (p^i)) (r p)
    (by simpa using hb.1) (by simpa using hg.1) (fun i => hbp p i hp)
    (fun i => hgp p i hp) k)
  apply sum_congr rfl
  intro i hi
  have hki : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : p ^ k / p ^ i = p ^ (k-i) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
    rw [← pow_add, Nat.sub_add_cancel hki]
  rw [he]

lemma majorant (b g : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative) (hg : g.IsMultiplicative)
    (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p)
    (hbp : ∀ p k : ℕ, p.Prime → b (p^(k+1)) = -4 * r p * (-r p)^k)
    (hgp : ∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4 * r p * (3*r p)^k) :
    ∀ n : ℕ, |b n| ≤ g n := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [hb.multiplicative_factorization b hn, hg.multiplicative_factorization g hn,
    Finsupp.prod, Finsupp.prod, Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors (n := n) hp
  have hk := Finsupp.mem_support_iff.mp hp
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [hk', hbp p k hp', hgp p k hp', abs_mul, abs_pow, abs_neg, abs_of_nonneg (hr p),
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (hr p)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr p) (by linarith [hr p]) _)
    (mul_nonneg (by norm_num) (hr p))

/-! ## Finite inversion of the logarithmic kernel -/

lemma in_block {d : ℕ} {t : ℝ} :
    d ∈ Icc 1 ⌊exp t⌋₊ ↔ 0 < d ∧ log d ≤ t := by
  rw [mem_Icc, Nat.le_floor_iff (exp_pos _).le]
  refine and_congr_right fun hd => ?_
  exact (log_le_iff_le_exp (x := (d : ℝ)) (by exact_mod_cast (show 0 < d from hd))).symm

lemma pair_range {d e : ℕ} {t : ℝ} :
    d * e ∈ Icc 1 ⌊exp t⌋₊ ↔ d ∈ Icc 1 ⌊exp t⌋₊ ∧ e ∈ Icc 1 ⌊exp (t-log d)⌋₊ := by
  simp only [in_block]
  by_cases hd : d = 0
  · simp [hd]
  by_cases he : e = 0
  · simp [he]
  have h1 := Nat.pos_of_ne_zero hd
  have h2 := Nat.pos_of_ne_zero he
  rw [Nat.cast_mul, log_mul (by exact_mod_cast hd) (by exact_mod_cast he)]
  simp only [mul_pos h1 h2, h1, h2, true_and]
  constructor
  · intro h
    exact ⟨by linarith [log_natCast_nonneg e], by linarith⟩
  · rintro ⟨_, h⟩
    linarith

lemma undo_convolution (b g : ArithmeticFunction ℝ) (hi : b * g = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d *
      ∑ e ∈ Icc 1 ⌊exp (t - log d)⌋₊, b e * (t - log d - log e)) = t := by
  have h1 : 1 ∈ Icc 1 ⌊exp t⌋₊ := in_block.mpr ⟨by decide, by simpa using ht⟩
  calc
    _ = ∑ n ∈ Icc 1 ⌊exp t⌋₊, (g * b) n * (t - log n) := by
      simp only [ArithmeticFunction.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.1 * x.2, (x.1, x.2)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨d,e⟩ h
        have hde := pair_range.mpr (mem_sigma.mp h)
        exact mem_sigma.mpr ⟨hde, Nat.mem_divisorsAntidiagonal.mpr
          ⟨rfl, (in_block.mp hde).1.ne'⟩⟩
      · rintro ⟨d,e⟩ _ ⟨d',e'⟩ _ h
        simp at h; simp [h.2.1, h.2.2]
      · rintro ⟨n,d,e⟩ h
        obtain ⟨hn, he⟩ := mem_sigma.mp h
        have heq : d * e = n := (Nat.mem_divisorsAntidiagonal.mp he).1
        subst n
        exact ⟨⟨d,e⟩, mem_sigma.mpr (pair_range.mp hn), rfl⟩
      · rintro ⟨d,e⟩ h
        obtain ⟨hd,he⟩ := mem_sigma.mp h
        have hd' := (in_block.mp hd).1.ne'
        have he' := (in_block.mp he).1.ne'
        dsimp only
        rw [Nat.cast_mul, log_mul (by exact_mod_cast hd') (by exact_mod_cast he')]
        ring
    _ = t := by
      rw [mul_comm g, hi]
      simp only [ArithmeticFunction.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', if_pos h1, Nat.cast_one, log_one, sub_zero]

/-- If the short linear combination were eventually small, the contraction
obtained by solving for the longer cutoff would bound the model itself. -/
lemma large_combination (A : ℝ → ℝ)
    (hlocal : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x → x ≤ T → A x ≤ M)
    (hbig : ∀ B : ℝ, ∃ t, B ≤ t ∧ 133/25 < A t) (B : ℝ) :
    ∃ t, B ≤ t ∧ 531/100 < 12*A t - 11*A (8*t/9) := by
  by_contra! h
  let T := max B 1
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT : B ≤ T := le_max_left _ _
  obtain ⟨M, hm, hM⟩ := hlocal T ht.le
  let K := M + 6
  have hk : 0 < K := by dsimp [K]; linarith
  have bound (n : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ (9/8)^n*T → A x ≤ K := by
    induction n with
    | zero =>
      intro x hx hx'
      simp only [pow_zero, one_mul] at hx'
      dsimp [K]
      linarith [hM x hx hx']
    | succ n ih =>
      intro x hx hx'
      rcases le_total x T with hs | hs
      · dsimp [K]
        linarith [hM x hx hs]
      rw [pow_succ] at hx'
      have hi := ih (8*x/9) (by positivity) (by linarith)
      have hk' : 6 ≤ K := by dsimp [K]; linarith
      linarith [h x (hT.trans hs)]
  have uniform (x : ℝ) (hx : 0 ≤ x) : A x ≤ K := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x/T) (by norm_num : (1:ℝ) < 9/8)
    exact bound n x hx ((div_lt_iff₀ ht).mp hn).le
  have better (n : ℕ) : ∃ U : ℝ, 0 ≤ U ∧ ∀ x : ℝ, U ≤ x →
      A x ≤ 531/100 + (11/12)^n*K := by
    induction n with
    | zero =>
      exact ⟨0, le_rfl, fun x hx => by rw [pow_zero]; linarith [uniform x hx]⟩
    | succ n ih =>
      obtain ⟨U, hu, hi⟩ := ih
      refine ⟨max T (9*U/8), le_max_of_le_left ht.le, ?_⟩
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
      have hh := hi (8*x/9) (by linarith)
      rw [pow_succ]
      linarith [h x (hT.trans hx₁)]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (1/100 : ℝ)/K)
    (by norm_num : (11/12 : ℝ) < 1)
  obtain ⟨U, _, hu⟩ := better n
  obtain ⟨t, hlt, hgt⟩ := hbig U
  linarith [hu t hlt, (lt_div_iff₀ hk).mp hn]

lemma extend_kernel (b : ℕ → ℝ) (x y : ℝ) (hxy : x ≤ y) :
    (∑ e ∈ Icc 1 ⌊exp x⌋₊, b e * (x - log e)) =
      ∑ e ∈ Icc 1 ⌊exp y⌋₊, b e * max (x - log e) 0 := by
  calc
    _ = ∑ e ∈ Icc 1 ⌊exp x⌋₊, b e * max (x - log e) 0 := by
      exact sum_congr rfl fun e he => by rw [max_eq_left (sub_nonneg.mpr (in_block.mp he).2)]
    _ = _ := by
      apply Finset.sum_subset (Icc_subset_Icc_right (Nat.floor_mono (exp_le_exp.mpr hxy)))
      intro e he hx
      have h : x ≤ log e := by
        by_contra! h
        exact hx (in_block.mpr ⟨(in_block.mp he).1,h.le⟩)
      rw [max_eq_right (sub_nonpos.mpr h), mul_zero]

lemma model_lipschitz (A : ℝ → ℝ) (b g : ℕ → ℝ)
    (ha : ∀ t, A t = ∑ e ∈ Icc 1 ⌊exp t⌋₊, b e * (t - log e))
    (hbg : ∀ n, |b n| ≤ g n)
    (x y T : ℝ) (hx : x ≤ T) (hy : y ≤ T) :
    |A x - A y| ≤ |x-y| * ∑ d ∈ Icc 1 ⌊exp T⌋₊, g d := by
  rw [ha x, ha y, extend_kernel b x T hx, extend_kernel b y T hy,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm |x-y|]
  have h := abs_max_sub_max_le_abs (x - log d) (y - log d) 0
  rw [sub_sub_sub_cancel_right] at h
  exact mul_le_mul (hbg d) h (abs_nonneg _) ((abs_nonneg _).trans (hbg d))

lemma model_local (A : ℝ → ℝ) (b g : ℕ → ℝ)
    (ha : ∀ t, A t = ∑ e ∈ Icc 1 ⌊exp t⌋₊, b e * (t - log e))
    (hbg : ∀ n, |b n| ≤ g n) (T : ℝ) (ht : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x → x ≤ T → A x ≤ M := by
  let s := ∑ d ∈ Icc 1 ⌊exp T⌋₊, g d
  have hs : 0 ≤ s := Finset.sum_nonneg fun d _ => (abs_nonneg _).trans (hbg d)
  refine ⟨|A 0| + T*s, by positivity, ?_⟩
  intro x hx hxt
  have h := model_lipschitz A b g ha hbg x 0 T hxt ht
  rw [sub_zero, abs_of_nonneg hx] at h
  have he : A x - A 0 ≤ T*s := (le_abs_self _).trans
    (h.trans (mul_le_mul_of_nonneg_right hxt hs))
  linarith [le_abs_self (A 0)]

/-! ## Forcing large model values by a bound near the pole -/

/-- An eventual upper bound on the model forces a pointwise lower bound for
the cumulative inverse mass. The constant absorbs the initial segment. -/
lemma lower_mass (A S : ℝ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ d, 0 ≤ g d)
    (hS : ∀ t, S t = ∑ d ∈ Icc 1 ⌊exp t⌋₊, g d)
    (hA : ∀ t, 0 ≤ t → (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d * A (t-log d)) = t)
    (hlocal : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x → x ≤ T → A x ≤ M)
    (B : ℝ) (small : ∀ t, B ≤ t → A t ≤ 133/25) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t, 0 ≤ t → t ≤ 133/25*S t + L := by
  let T := max B 1
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M, hm, hM⟩ := hlocal T ht.le
  have step (t : ℝ) (ht' : 0 ≤ t) : t ≤ 133/25*S t + M*(S t - S (t-T)) := by
    let I := Icc 1 ⌊exp t⌋₊
    let J := Icc 1 ⌊exp (t-T)⌋₊
    have hsub : J ⊆ I := Icc_subset_Icc_right (Nat.floor_mono (exp_le_exp.mpr (by linarith)))
    conv_lhs => rw [← hA t ht']
    rw [hS t, hS (t-T), ← Finset.sum_sdiff_eq_sub (f := g) hsub]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d hd
    have hu := (in_block.mp hd).2
    by_cases hj : d ∈ J
    · rw [if_neg (not_not.mpr hj), add_zero, mul_comm (133/25 : ℝ)]
      have hv := (in_block.mp hj).2
      exact mul_le_mul_of_nonneg_left (small _ (by linarith [show B ≤ T from le_max_left _ _])) (hg d)
    · rw [if_pos hj]
      have hv : t - log d ≤ T := by
        by_contra! hx
        exact hj (in_block.mpr ⟨(in_block.mp hd).1, by linarith⟩)
      have hd' := mul_le_mul_of_nonneg_left (hM _ (by linarith) hv) (hg d)
      linarith [hg d]
  let L := (M+1)*T
  have hL : T ≤ L := by unfold L; nlinarith
  have base (x : ℝ) (hx : x ≤ T) : x ≤ 133/25*S x + L := by
    have hs : 0 ≤ S x := hS x ▸ sum_nonneg (fun d _ => hg d)
    linarith
  have recur (n : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ n*T → x ≤ 133/25*S x + L := by
    induction n with
    | zero =>
      intro x _ hx
      simp only [Nat.cast_zero,zero_mul] at hx
      exact base x (hx.trans ht.le)
    | succ n ih =>
      intro x hx hx'
      rcases le_total x T with hs | hs
      · exact base x hs
      push_cast at hx'
      have hi := ih (x-T) (by linarith) (by linarith)
      have hmt : M*T ≤ (133/25)*L := by unfold L; nlinarith
      have hh := mul_le_mul_of_nonneg_left hi hm
      by_contra! hn
      have hg' := mul_le_mul_of_nonneg_left hn.le hm
      linarith only [step x hx, hh, hg', hn, hmt]
  refine ⟨L, ht.le.trans hL, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (x/T)
  exact recur n x hx ((div_lt_iff₀ ht).mp hn).le

lemma abel_forcing (S : ℝ → ℝ) (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (hS : ∀ t, S t = ∑ d ∈ Icc 1 ⌊exp t⌋₊, g d)
    (L : ℝ) (low : ∀ t, 0 ≤ t → t ≤ 133/25*S t + L)
    (s : ℝ) (hs : 1 < s)
    (bound : ∀ X : ℕ, (s-1) * (∑ d ∈ Icc 1 X, g d * (d:ℝ)^(1-s)) ≤ 3/16) :
    1 ≤ (133/25)*(3/16) + (L+1)*(s-1) := by
  let z := exp (1-s)
  have hz : 0 < z := exp_pos _
  have hz' : z < 1 := exp_lt_one_iff.mpr (by linarith)
  let F := fun n : ℕ => ∑ d ∈ Icc 1 ⌊exp (n:ℝ)⌋₊, g d * (d:ℝ)^(1-s)
  have diff (n : ℕ) :
      z^(n+1)*(S (↑(n+1 : ℕ)) - S n) ≤ F (n+1) - F n := by
    have sub : Icc 1 ⌊exp (n:ℝ)⌋₊ ⊆ Icc 1 ⌊exp (↑(n+1 : ℕ))⌋₊ :=
      Icc_subset_Icc_right (Nat.floor_mono (exp_le_exp.mpr (by push_cast; linarith)))
    unfold F
    rw [hS, hS, ← sum_sdiff_eq_sub sub, ← sum_sdiff_eq_sub sub, Finset.mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd0, hlog⟩ := in_block.mp (mem_sdiff.mp hd).1
    rw [mul_comm _ (g d)]
    apply mul_le_mul_of_nonneg_left _ (hg d)
    unfold z
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by exact_mod_cast hd0), exp_le_exp]
    exact mul_le_mul_of_nonpos_right hlog (by linarith)
  have aux (n : ℕ) : (∑ i ∈ range n, z^i) + z^n * (133/25*S n + L - n + 1) ≤
      133/25*F n + L + 1 := by
    induction n with
    | zero =>
      have he : F 0 = S 0 := by norm_num [F, hS]
      rw [he]; norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hpos := mul_nonneg (show 0 ≤ z^n - z^(n+1) by
        rw [pow_succ]; nlinarith [show 0 ≤ z^n by positivity])
        (sub_nonneg.mpr (low n (Nat.cast_nonneg _)))
      have dd := diff n
      push_cast at dd ⊢
      linarith only [ih,hpos,dd]
  have upper (n : ℕ) : (s-1) * (∑ i ∈ range n, z^i) ≤
      (133/25)*(3/16) + (L+1)*(s-1) := by
    have haux := aux n
    have h1 := mul_nonneg (show 0 ≤ z^n by positivity)
      (sub_nonneg.mpr (low n (Nat.cast_nonneg _)))
    have hn : 0 ≤ z^n := by positivity
    have h2 : (∑ i ∈ range n, z^i) ≤ 133/25*F n + L + 1 := by linarith
    have h3 : (s-1)*F n ≤ 3/16 := bound _
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs.le), h3]
  have hlim := (hasSum_geometric_of_lt_one hz.le hz').tendsto_sum_nat.mul_const (s-1)
  have hfin := le_of_tendsto hlim (Eventually.of_forall (fun n => by
    rw [mul_comm]; exact upper n))
  have hz0 : 1-z ≤ s-1 := by unfold z; linarith [add_one_le_exp (1-s)]
  apply le_trans _ hfin
  rw [← div_eq_inv_mul]
  exact (one_le_div (by linarith : 0 < 1-z)).mpr hz0

lemma abel_large_model (A : ℝ → ℝ) (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (hA : ∀ t, 0 ≤ t → (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d * A (t-log d)) = t)
    (hlocal : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x → x ≤ T → A x ≤ M)
    (hu : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ X : ℕ, (s-1) *
        (∑ d ∈ Icc 1 X, g d * (d:ℝ)^(1-s)) ≤ 3/16)
    (B : ℝ) : ∃ t, B ≤ t ∧ 133/25 < A t := by
  by_contra! h
  let S := fun t : ℝ => ∑ d ∈ Icc 1 ⌊exp t⌋₊, g d
  obtain ⟨L, _, hl⟩ := lower_mass A S g hg (fun _ => rfl) hA hlocal B h
  have hh : ∀ᶠ s in 𝓝[>] (1:ℝ), 1 ≤ (133/25)*(3/16) + (L+1)*(s-1) := by
    filter_upwards [hu, self_mem_nhdsWithin] with s h' hs
    exact abel_forcing S g hg (fun _ => rfl) L hl s hs h'
  have hc : Continuous (fun s : ℝ => (133/25)*(3/16) + (L+1)*(s-1)) := by fun_prop
  have h0 := ge_of_tendsto (hc.continuousWithinAt (x := 1) (s := Set.Ioi 1)) hh
  norm_num at h0

lemma linear_mass (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (hu : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ X : ℕ, (s-1) *
        (∑ d ∈ Icc 1 X, g d * (d:ℝ)^(1-s)) ≤ 3/16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d) ≤ t + C := by
  obtain ⟨u,hu1, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  change 1 < u at hu1
  let T := 2/(u-1)
  have ht : 0 < T := by unfold T; exact div_pos (by norm_num) (by linarith)
  refine ⟨∑ d ∈ Icc 1 ⌊exp T⌋₊, g d, sum_nonneg fun d _ => hg d, ?_⟩
  intro t ht0
  rcases le_total t T with he | he
  · exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right
      (Nat.floor_mono (exp_le_exp.mpr he))) (fun d _ _ => hg d)).trans (le_add_of_nonneg_left ht0)
  have ht' := ht.trans_le he
  have he' : 2 ≤ t * (u-1) := (div_le_iff₀ (by linarith : 0 < u-1)).mp he
  let s := 1 + 1/t
  have hsi : s ∈ Set.Ioo 1 u := by
    constructor
    · unfold s; linarith [one_div_pos.mpr ht']
    · unfold s
      have hh : 1/t < u-1 := (div_lt_iff₀ ht').mpr (by linarith)
      linarith
  have hb := h hsi ⌊exp t⌋₊
  rw [show s-1 = 1/t by unfold s; ring, one_div, inv_mul_le_iff₀ ht'] at hb
  have hl : (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d) ≤
      3 * ∑ d ∈ Icc 1 ⌊exp t⌋₊, g d * (d:ℝ)^(1-s) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨h0,hd'⟩ := in_block.mp hd
    have hu' : exp (-1) ≤ (d:ℝ)^(1-s) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast h0), exp_le_exp]
      have hst : t*(1-s) = -1 := by unfold s; field_simp; ring
      rw [← hst]
      exact mul_le_mul_of_nonpos_right hd' (by linarith [hsi.1])
    rw [exp_neg] at hu'
    have h3 : 1/3 ≤ (d:ℝ)^(1-s) := by
      rw [one_div]; exact ((inv_le_inv₀ (by norm_num) (exp_pos _)).mpr exp_one_lt_three.le).trans hu'
    linarith [mul_le_mul_of_nonneg_left h3 (hg d)]
  exact (show (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d) ≤ t by linarith).trans
    (le_add_of_nonneg_right (sum_nonneg fun d _ => hg d))

/-! ## Euler products for the majorant and the characters -/

lemma local_series (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → 0 ≤ r p ∧ 3 * r p < 1)
    (hv : ∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4 * r p * (3*r p)^k)
    (s : ℝ) (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => g (p^k) * ((↑(p^k : ℕ)):ℝ)^(1-s))
      ((1 + r p * (p:ℝ)^(1-s)) / (1 - 3*r p * (p:ℝ)^(1-s))) := by
  let z := (p:ℝ)^(1-s)
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hp.one_lt.le) (by linarith)
  obtain ⟨hr0,hr1⟩ := hr p hp
  have hlt : 3*r p*z < 1 := by nlinarith
  have hpos : 0 ≤ 3*r p*z := by positivity
  have h := (hasSum_geometric_of_lt_one hpos hlt).mul_left (4*r p*z)
  rw [← hasSum_nat_add_iff' 1]
  rw [sum_range_one, pow_zero, hg.1, Nat.cast_one, Real.one_rpow, one_mul]
  change HasSum _ ((1+r p*z)/(1-3*r p*z) - 1)
  rw [show (1+r p*z)/(1-3*r p*z) - 1 = 4*r p*z * (1-3*r p*z)⁻¹ by
    have hn : 1-3*r p*z ≠ 0 := by linarith
    rw [← div_eq_mul_inv, sub_eq_iff_eq_add, div_eq_iff hn, add_mul, div_mul_cancel₀ _ hn]
    ring]
  refine h.congr_fun (fun n => ?_)
  rw [hv p n hp, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm
    (↑(n+1 : ℕ) : ℝ) (1-s), Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  symm
  change 4*r p*z*(3*r p*z)^n = 4*r p*(3*r p)^n * z^(n+1)
  rw [mul_pow (3*r p),pow_succ]; ring

lemma finite_euler_bound (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hg0 : ∀ n : ℕ, 0 ≤ g n)
    (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → 0 ≤ r p ∧ 3 * r p < 1)
    (hv : ∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4 * r p * (3*r p)^k)
    (s : ℝ) (hs : 1 < s) (X Y : ℕ) (hxy : X < Y) :
    (∑ d ∈ Icc 1 X, g d * (d:ℝ)^(1-s)) ≤
      ∏ p ∈ Y.primesBelow, (1 + r p * (p:ℝ)^(1-s)) / (1 - 3*r p * (p:ℝ)^(1-s)) := by
  let w := fun n : ℕ => g n * (n:ℝ)^(1-s)
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (hg0 n) (rpow_nonneg (Nat.cast_nonneg _) _)
  have hw1 : w 1 = 1 := by simp [w,hg.1]
  have hw2 {m n : ℕ} (h : Nat.Coprime m n) : w (m*n) = w m * w n := by
    unfold w
    rw [hg.map_mul_of_coprime h, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hsum {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖w (p^k)‖) :=
    (local_series g hg r hr hv s hs hp).summable.norm
  have hsm := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hw1 hw2 hsum Y).2
  let S := Icc 1 X
  have hm (n : ℕ) (h : n ∈ S) : n ∈ Y.smoothNumbers := by
    obtain ⟨hn,hX⟩ := mem_Icc.mp h
    exact Nat.mem_smoothNumbers.mpr ⟨by omega, fun _ hp =>
      (Nat.le_of_mem_primeFactorsList hp).trans_lt (hX.trans_lt hxy)⟩
  let e : ↥S ↪ Y.smoothNumbers := ⟨fun n => ⟨n.1,hm n.1 n.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : Y.smoothNumbers => z.val) h)⟩
  have hu := hsm.summable.sum_le_tsum (S.attach.map e) (fun n _ => hw n)
  rw [hsm.tsum_eq, Finset.sum_map] at hu
  have hprod : (∏ p ∈ Y.primesBelow, ∑' k : ℕ, w (p^k)) =
      ∏ p ∈ Y.primesBelow, (1 + r p * (p:ℝ)^(1-s)) / (1 - 3*r p * (p:ℝ)^(1-s)) :=
    prod_congr rfl fun p hp => (local_series g hg r hr hv s hs (Nat.mem_primesBelow.mp hp).2).tsum_eq
  rw [← hprod]
  exact (Finset.sum_attach S w).symm.le.trans hu

/-! ## Exact rational certificates for the finite products and sums -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma finite_5 : (∑ n ∈ range 2050,
    ((if n%8 = 1 ∨ n%8 = 5 then 1 else if n%8 %2 = 0 then 0 else -1 : ℤ) : ℚ) / n) <
    (78565/100000:ℚ) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma finite_7 : (∑ n ∈ range 2050,
    ((if n%8 = 1 ∨ n%8 = 7 then 1 else if n%8 %2 = 0 then 0 else -1 : ℤ) : ℚ) / n) <
    (62372/100000:ℚ) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma finite_3 : (∑ n ∈ range 2052,
    ((if n%8 = 1 ∨ n%8 = 3 then 1 else if n%8 %2 = 0 then 0 else -1 : ℤ) : ℚ) / n) <
    (111122/100000:ℚ) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma finite_primes_cert : (∏ p ∈ Nat.primesBelow 512,
    if p = 2 then (1/2:ℚ) else if p % 8 = 1 then
      (1-1/(p:ℚ))^4/(1-4/(p:ℚ)) else (1-1/(p:ℚ)^2)^2) < 34332/100000 := by
  decide +kernel

lemma character_laws (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7)
    (c : ℕ → ℤ) (hc : ∀ n, c n = if n%8 = 1 ∨ n%8 = r then 1 else if n%8 %2 = 0 then 0 else -1) :
    c 1 = 1 ∧ (∀ x y, c (x*y) = c x * c y) ∧ (∀ x, |(c x : ℝ)| ≤ 1) := by
  let v : ℕ → ℤ := fun i => if i = 1 ∨ i = r then 1 else if i%2 = 0 then 0 else -1
  have ht : ∀ a b : Fin 8, v ((a.val*b.val)%8) = v a.val * v b.val := by
    unfold v
    rcases hr with rfl | rfl | rfl <;> decide +kernel
  refine ⟨by simp [hc], ?_, ?_⟩
  · intro x y
    rw [hc, hc, hc, Nat.mul_mod]
    exact ht ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩
  · intro x
    rw [hc]
    split_ifs <;> norm_num

lemma summable_signed (c : ℕ → ℤ) (hc : ∀ n, |(c n:ℝ)| ≤ 1) (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (c n:ℝ) / (n:ℝ)^s) := by
  apply Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr hs)
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  exact div_le_div_of_nonneg_right (hc n) (by positivity)

lemma factor_pos (v : ℝ) (hv : |v| ≤ 1) {p : ℕ} (hp : p.Prime)
    {s : ℝ} (hs : 0 < s) : 0 < 1-v/(p:ℝ)^s := by
  have h : 1 < (p:ℝ)^s := Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs
  rw [sub_pos, div_lt_iff₀ (by linarith), one_mul]
  exact ((le_abs_self _).trans hv).trans_lt h

lemma signed_euler (c : ℕ → ℤ) (hc : c 1 = 1 ∧ (∀ x y, c (x*y) = c x * c y) ∧
    (∀ x, |(c x:ℝ)| ≤ 1)) (s : ℝ) (hs : 1 < s) :
    Tendsto (fun Y : ℕ => ∏ p ∈ Y.primesBelow, (1-(c p:ℝ)/(p:ℝ)^s)⁻¹) atTop
      (𝓝 (∑' n : ℕ, (c n:ℝ)/(n:ℝ)^s)) ∧ 0 ≤ ∑' n : ℕ, (c n:ℝ)/(n:ℝ)^s := by
  let f : ℕ →*₀ ℝ := {
    toFun := fun n => (c n:ℝ)/(n:ℝ)^s
    map_zero' := by simp [Real.zero_rpow (show s ≠ 0 by linarith)]
    map_one' := by simp [hc.1]
    map_mul' := by
      intro x y
      rw [hc.2.1, Int.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
        div_mul_div_comm] }
  have h := EulerProduct.eulerProduct_completely_multiplicative (f := f)
    (summable_signed c hc.2.2 s hs).norm
  refine ⟨h, ge_of_tendsto h (Eventually.of_forall fun Y => prod_nonneg fun p hp => ?_)⟩
  exact (inv_pos.mpr (factor_pos _ (hc.2.2 p) (Nat.mem_primesBelow.mp hp).2 (by linarith : 0 < s))).le

set_option maxHeartbeats 800000 in
lemma signed_cut (r K : ℕ)
    (hk : r = 3 ∧ K%8 = 4 ∨ r = 5 ∧ K%8 = 2 ∨ r = 7 ∧ K%8 = 2)
    (c : ℕ → ℤ) (hc : ∀ n, c n = if n%8 = 1 ∨ n%8 = r then 1 else if n%8 %2 = 0 then 0 else -1)
    (s : ℝ) (hs : 1 < s) :
    (∑' n : ℕ, (c n:ℝ)/(n:ℝ)^s) ≤ ∑ n ∈ range K, (c n:ℝ)/(n:ℝ)^s := by
  let f := fun n : ℕ => (c n:ℝ)/(n:ℝ)^s
  have law := character_laws r (by omega) c hc
  have h := (summable_signed c law.2.2 s hs).hasSum.tendsto_sum_nat
  have ht : Tendsto (fun m : ℕ => K+8*m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by unfold id; omega) tendsto_id
  apply le_of_tendsto (h.comp ht)
  apply Eventually.of_forall
  intro m
  change (∑ n ∈ range (K+8*m), f n) ≤ ∑ n ∈ range K, f n
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← add_assoc, Finset.sum_range_add]
    refine (add_le_of_nonpos_right ?_).trans ih
    let a := K+8*m
    change (∑ j ∈ range 8, f (a+j)) ≤ 0
    have anti (i j : ℕ) (hip : 0 < i) (hij : i ≤ j) :
        1/((↑(a+j:ℕ)):ℝ)^s ≤ 1/((↑(a+i:ℕ)):ℝ)^s :=
      one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left hij a)
          (by linarith))
    have h13 := anti 1 3 (by decide) (by decide)
    have h57 := anti 5 7 (by decide) (by decide)
    have h15 := anti 1 5 (by decide) (by decide)
    have h37 := anti 3 7 (by decide) (by decide)
    have eq (j : ℕ) : (a+j)%8 = (K%8 + j)%8 := by unfold a; omega
    rcases hk with ⟨rfl,hk⟩ | ⟨rfl,hk⟩ | ⟨rfl,hk⟩ <;>
      simp only [Finset.sum_range_succ, f, hc, eq, hk] <;>
      norm_num [neg_div] at h13 h57 h15 h37 ⊢ <;>
      linarith

lemma finite_to_series (r K : ℕ)
    (hk : r = 3 ∧ K%8 = 4 ∨ r = 5 ∧ K%8 = 2 ∨ r = 7 ∧ K%8 = 2)
    (c : ℕ → ℤ) (hc : ∀ n, c n = if n%8 = 1 ∨ n%8 = r then 1 else if n%8 %2 = 0 then 0 else -1)
    (B : ℚ) (hB : (∑ n ∈ range K, (c n:ℚ) / n) < B) :
    ∀ᶠ s in 𝓝[>] (1:ℝ), (∑' n : ℕ, (c n:ℝ)/(n:ℝ)^s) ≤ (B:ℝ) := by
  have h0 : c 0 = 0 := by rw [hc]; norm_num [show r ≠ 0 by omega, show 0 ≠ r by omega]
  have hcont : ContinuousAt (fun s : ℝ => ∑ n ∈ range K, (c n:ℝ)/(n:ℝ)^s) 1 := by
    refine tendsto_finsetSum _ fun n _ => ?_
    change ContinuousAt (fun s : ℝ => (c n:ℝ)/(n:ℝ)^s) 1
    by_cases hn : n = 0
    · simp [hn,h0,continuousAt_const]
    apply ContinuousAt.div continuousAt_const (Real.continuousAt_const_rpow (by positivity))
    positivity
  have h : (∑ n ∈ range K, (c n:ℝ)/(n:ℝ)^(1:ℝ)) < (B:ℝ) := by
    simp only [Real.rpow_one]
    exact_mod_cast hB
  have h' : ∀ᶠ s in 𝓝[>] (1:ℝ), (∑ n ∈ range K, (c n:ℝ)/(n:ℝ)^s) < B :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  filter_upwards [h',self_mem_nhdsWithin] with s h1 hs
  exact (signed_cut r K hk c hc s hs).trans (le_of_lt h1)

/-! ## The correction to the four degree-one factors -/

lemma split_correction (x z : ℝ) (hx : 17 ≤ x) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1+1/(x-1)*z)/(1-3*(1/(x-1))*z)*(1-z/x)^4 ≤ 1+8/x^2 := by
  have hp : 0 < x-1 := by linarith
  have hp' : 0 < x := by linarith
  have hd : 0 < x-1-3*z := by linarith
  rw [show (1+1/(x-1)*z)/(1-3*(1/(x-1))*z) = (x-1+z)/(x-1-3*z) by
    rw [show 1+1/(x-1)*z = (x-1+z)/(x-1) by field_simp,
      show 1-3*(1/(x-1))*z = (x-1-3*z)/(x-1) by field_simp,
      div_div_div_cancel_right₀ hp.ne']]
  have hm : 0 ≤ (x-1+z)/(x-1-3*z) := div_nonneg (by linarith) hd.le
  have ht : (1-z/x)^4 ≤ 1-4*(z/x)+6*(z/x)^2 := by
    have hu : z/x ≤ 1 := (div_le_iff₀ hp').mpr (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ (z/x)^3 by positivity) (show 0 ≤ 4-z/x by linarith)]
  refine (mul_le_mul_of_nonneg_left ht hm).trans ?_
  have h : 0 ≤ x*(6-4*z-2*z^2) := mul_nonneg hp'.le (by nlinarith)
  have h' : 0 ≤ 6*z^2*(1-z) := mul_nonneg (by positivity) (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  field_simp
  nlinarith only [h, h', hx, hz']

lemma spaced_product (S : Finset ℕ) (f : ℕ → ℝ)
    (M : ℕ) (hm : 9 < M) (hS : ∀ p ∈ S, M ≤ p ∧ p%8 = 1)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1+8/(p:ℝ)^2) :
    (∏ p ∈ S, f p) ≤ 1+1/((M:ℝ)-9) := by
  have hm' : 9 < (M:ℝ) := by exact_mod_cast hm
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, prod_empty]
      exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
    let p := S.min' h
    have hp : p ∈ S := S.min'_mem h
    obtain ⟨hl,hr⟩ := hS p hp
    have hnext (q : ℕ) (hq : q ∈ S.erase p) : p+8 ≤ q ∧ q%8 = 1 := by
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      have hq' := (hS q hq).2
      have hl' : p ≤ q := S.min'_le q hq
      omega
    have hit := ih (S.erase p) (erase_ssubset hp) (p+8) (by omega) hnext
      (fun q hq => hf q (mem_erase.mp hq).2) (by exact_mod_cast (show 9 < p+8 by omega))
    rw [← Finset.mul_prod_erase _ _ hp]
    have hpm : (M:ℝ) ≤ p := by exact_mod_cast hl
    have hpp : 9 < (p:ℝ) := by linarith
    refine (mul_le_mul (hf p hp).2 hit
      (prod_nonneg fun q hq => (hf q (mem_erase.mp hq).2).1) (by positivity)).trans ?_
    apply le_trans _ (add_le_add_right (one_div_le_one_div_of_le
      (by linarith : 0 < (M:ℝ)-9) (by linarith : (M:ℝ)-9 ≤ (p:ℝ)-9)) 1)
    push_cast
    rw [show (p:ℝ)+8-9 = p-1 by ring]
    have ha : 0 < (p:ℝ)-1 := by linarith
    have hb : 0 < (p:ℝ)-9 := by linarith
    have hc : 0 < (p:ℝ) := by linarith
    field_simp
    nlinarith

lemma good_lower {p : ℕ} (hp : p.Prime) (h : p%8 = 1) : 17 ≤ p := by
  have ha := hp.two_le
  have hb : p ≠ 9 := by rintro rfl; norm_num at hp
  omega

lemma weight_range (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (p : ℕ) (hp : p.Prime) : 0 ≤ r p ∧ 3*r p < 1 := by
  rw [hr]
  split
  next h =>
    have hlo := good_lower hp h
    have hu : 16 ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast (show 16 ≤ p-1 by omega)
    constructor
    · positivity
    · rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      linarith
  · norm_num

lemma weight_den (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    0 < 1-3*r p*(p:ℝ)^(1-s) := by
  have hz : (p:ℝ)^(1-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hp.one_lt.le) (by linarith)
  obtain ⟨hl,hu⟩ := weight_range r hr p hp
  nlinarith

lemma ratio_cases (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    (p : ℕ) (hp : p.Prime) (s : ℝ) :
    C p s = if p = 2 then 1-1/(p:ℝ)^s else if p % 8 = 1 then
      (1+1/((p:ℝ)-1)*(p:ℝ)^(1-s))/(1-3*(1/((p:ℝ)-1))*(p:ℝ)^(1-s)) *
        (1-1/(p:ℝ)^s)^4 else (1-(1/(p:ℝ)^s)^2)^2 := by
  rw [hC,hr,hc,hc,hc]
  rcases hp.eq_two_or_odd with h|h
  · subst p; norm_num
  have h2 : p ≠ 2 := by omega
  rw [if_neg h2]
  have ha : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
  rw [Nat.cast_sub hp.one_lt.le]
  rcases ha with ha|ha|ha|ha <;> rw [ha] <;> norm_num <;> ring

lemma ratio_positive (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 1 < s) : 0 ≤ C p s := by
  rw [hC]
  have hl := (weight_range r hr p hp).1
  have hh := weight_den r hr hp hs.le
  have hs0 : 0 < s := by linarith
  have h1 := factor_pos 1 (by norm_num) hp hs0
  have h3 := factor_pos _ ((character_laws 3 (by decide) _ (hc 3)).2.2 p) hp hs0
  have h5 := factor_pos _ ((character_laws 5 (by decide) _ (hc 5)).2.2 p) hp hs0
  have h7 := factor_pos _ ((character_laws 7 (by decide) _ (hc 7)).2.2 p) hp hs0
  positivity

lemma ratio_at_one (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    (p : ℕ) (hp : p.Prime) :
    C p 1 = if p = 2 then (1/2:ℝ) else if p % 8 = 1 then
      (1-1/(p:ℝ))^4/(1-4/(p:ℝ)) else (1-1/(p:ℝ)^2)^2 := by
  rw [ratio_cases r hr c hc C hC p hp]
  by_cases h : p = 2
  · subst p; norm_num
  rw [if_neg h, if_neg h, Real.rpow_one, sub_self, Real.rpow_zero]
  split
  next h' =>
    have h17 : 17 ≤ (p:ℝ) := by exact_mod_cast good_lower hp h'
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have h2 : 0 < (p:ℝ)-4 := by linarith
    have h3 : 0 < (p:ℝ) := by linarith
    have he : 1-3*(1/((p:ℝ)-1))*1 = (p-4)/((p:ℝ)-1) := by field_simp; ring
    have hf : 1-4/(p:ℝ) = ((p:ℝ)-4)/p := by field_simp
    rw [he, hf]
    field_simp
    ring
  · rw [div_pow,one_pow]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
lemma small_ratio (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    : ∀ᶠ s in 𝓝[>] (1:ℝ), (∏ p ∈ Nat.primesBelow 512, C p s) ≤ 34332/100000 := by
  have hc' (p : ℕ) (hp : p.Prime) : ContinuousAt (C p) 1 := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hz : ContinuousAt (fun s : ℝ => (p:ℝ)^(1-s)) 1 :=
      (Real.continuousAt_const_rpow hp0.ne').comp (continuousAt_const.sub continuousAt_id)
    have hq : ContinuousAt (fun s : ℝ => (p:ℝ)^s) 1 := Real.continuousAt_const_rpow hp0.ne'
    have hq0 : (p:ℝ)^(1:ℝ) ≠ 0 := by positivity
    have hd := (weight_den r hr hp (le_refl 1)).ne'
    rw [show C p = _ from funext (hC p)]
    exact (((((continuousAt_const.add (continuousAt_const.mul hz)).div
      (continuousAt_const.sub (continuousAt_const.mul hz)) hd).mul
      (continuousAt_const.sub (continuousAt_const.div hq hq0))).mul
      (continuousAt_const.sub (continuousAt_const.div hq hq0))).mul
      (continuousAt_const.sub (continuousAt_const.div hq hq0))).mul
      (continuousAt_const.sub (continuousAt_const.div hq hq0))
  have hlim : ContinuousAt (fun s => ∏ p ∈ Nat.primesBelow 512, C p s) 1 :=
    tendsto_finsetProd _ fun p hp => hc' p (Nat.mem_primesBelow.mp hp).2
  have h : (∏ p ∈ Nat.primesBelow 512, C p 1) < 34332/100000 := by
    refine lt_of_eq_of_lt (Finset.prod_congr rfl fun p hp =>
      ratio_at_one r hr c hc C hC p (Nat.mem_primesBelow.mp hp).2) ?_
    have ht := Rat.cast_lt (K := ℝ) |>.mpr finite_primes_cert
    push_cast at ht
    refine lt_of_eq_of_lt ?_ ht
    refine Finset.prod_congr rfl (fun p _ => ?_)
    split_ifs <;> push_cast <;> rfl
  have he : ∀ᶠ s in 𝓝[>] (1:ℝ), (∏ p ∈ Nat.primesBelow 512, C p s) < 34332/100000 :=
    (hlim.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  exact he.mono (fun _ hs => hs.le)

lemma tail_ratio (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    (s : ℝ) (hs : 1 < s) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 512 ≤ p) :
    (∏ p ∈ S, C p s) ≤ 1 + 1/503 := by
  let T := S.filter fun p => p%8 = 1
  have hle : (∏ p ∈ S, C p s) ≤ ∏ p ∈ T, C p s := by
    apply prod_le_prod_of_subset_of_le_one (filter_subset _ _)
      (fun p hp => ratio_positive r hr c hc C hC p (hS p hp).1 s hs)
    intro p hp hx
    obtain ⟨hp',hl⟩ := hS p hp
    have hh : p%8 ≠ 1 := fun h => hx (mem_filter.mpr ⟨hp,h⟩)
    rw [ratio_cases r hr c hc C hC p hp' s, if_neg (by omega : p ≠ 2), if_neg hh]
    have h1 := factor_pos 1 (by norm_num) hp' (show 0 < s by linarith)
    have h2 : 0 ≤ 1/(p:ℝ)^s := by positivity
    have hu : (1/(p:ℝ)^s)^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1/(p:ℝ)^s)]
  refine hle.trans ?_
  have hT (p : ℕ) (hp : p ∈ T) : 512 ≤ p ∧ p%8 = 1 :=
    ⟨(hS p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have hub (p : ℕ) (hp : p ∈ T) : 0 ≤ C p s ∧ C p s ≤ 1+8/(p:ℝ)^2 := by
    obtain ⟨hp',hl⟩ := hS p (mem_filter.mp hp).1
    refine ⟨ratio_positive r hr c hc C hC p hp' s hs, ?_⟩
    rw [ratio_cases r hr c hc C hC p hp' s, if_neg (by omega : p ≠ 2), if_pos (hT p hp).2]
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp'.pos
    have eq : 1/(p:ℝ)^s = (p:ℝ)^(1-s)/p := by
      rw [Real.rpow_sub hp0, Real.rpow_one]; field_simp
    rw [eq]
    exact split_correction _ _ (by exact_mod_cast (show 17 ≤ p by omega)) (by positivity)
      (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp'.one_lt.le) (by linarith))
  simpa only [Nat.cast_ofNat, show (512:ℝ)-9 = 503 by norm_num] using
    spaced_product T (fun p => C p s) 512 (by decide) hT hub

lemma ratio_identity (r : ℕ → ℝ)
    (_hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 1 < s) :
    (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) =
      (1-1/(p:ℝ)^s)⁻¹ * (1-(c 3 p:ℝ)/(p:ℝ)^s)⁻¹ * (1-(c 5 p:ℝ)/(p:ℝ)^s)⁻¹ *
        (1-(c 7 p:ℝ)/(p:ℝ)^s)⁻¹ * C p s := by
  have hs0 : 0 < s := by linarith
  have h1 := (factor_pos 1 (by norm_num) hp hs0).ne'
  have h3 := (factor_pos _ ((character_laws 3 (by decide) _ (hc 3)).2.2 p) hp hs0).ne'
  have h5 := (factor_pos _ ((character_laws 5 (by decide) _ (hc 5)).2.2 p) hp hs0).ne'
  have h7 := (factor_pos _ ((character_laws 7 (by decide) _ (hc 7)).2.2 p) hp hs0).ne'
  rw [hC]
  generalize (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) = a
  generalize 1-1/(p:ℝ)^s = b at *
  generalize 1-(c 3 p:ℝ)/(p:ℝ)^s = d at *
  generalize 1-(c 5 p:ℝ)/(p:ℝ)^s = e at *
  generalize 1-(c 7 p:ℝ)/(p:ℝ)^s = f at *
  field_simp

lemma ratio_product (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    (s : ℝ) (hs : 1 < s) (hsmall : (∏ p ∈ Nat.primesBelow 512, C p s) ≤ 34332/100000)
    (Y : ℕ) (hy : 512 ≤ Y) :
    (∏ p ∈ Y.primesBelow, C p s) ≤ (34332/100000)*(1 + 1/503) := by
  let S := Y.primesBelow \ Nat.primesBelow 512
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 512 ≤ p := by
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hp
    have hh := (Nat.mem_primesBelow.mp hl).2
    exact ⟨hh, le_of_not_gt fun h => hu (Nat.mem_primesBelow.mpr ⟨h,hh⟩)⟩
  have htail := tail_ratio r hr c hc C hC s hs S hS
  rw [← Finset.prod_sdiff (Nat.primesBelow_mono hy), mul_comm]
  exact mul_le_mul hsmall htail
    (prod_nonneg fun p hp => ratio_positive r hr c hc C hC p (hS p hp).1 s hs) (by norm_num)

/-! ## Bounding the positive series by the four Dirichlet series -/

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma abel_upper (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p%8=1 then 1/((p-1:ℕ):ℝ) else 0)
    (c : ℕ → ℕ → ℤ)
    (hc : ∀ j n, c j n = if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1)
    (C : ℕ → ℝ → ℝ) (hC : ∀ p s, C p s =
      (1+r p*(p:ℝ)^(1-s))/(1-3*r p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s))
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hg0 : ∀ n : ℕ, 0 ≤ g n)
    (hv : ∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4 * r p * (3*r p)^k) :
    ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ X : ℕ, (s-1) *
        (∑ d ∈ Icc 1 X, g d * (d:ℝ)^(1-s)) ≤ 3/16 := by
  have h3 := finite_to_series 3 2052 (by decide) (c 3) (hc 3) (111122/100000) (by
    simp_rw [hc]; exact finite_3)
  have h5 := finite_to_series 5 2050 (by decide) (c 5) (hc 5) (78565/100000) (by
    simp_rw [hc]; exact finite_5)
  have h7 := finite_to_series 7 2050 (by decide) (c 7) (hc 7) (62372/100000) (by
    simp_rw [hc]; exact finite_7)
  have hz : ∀ᶠ s in 𝓝[>] (1:ℝ), (s-1) * (∑' n : ℕ, 1/(n:ℝ)^s) < 10001/10000 :=
    tendsto_sub_mul_tsum_nat_rpow.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h3,h5,h7,hz,small_ratio r hr c hc C hC,self_mem_nhdsWithin]
    with s h3' h5' h7' hz' hsmall hs
  change 1 < s at hs
  push_cast at h3' h5' h7'
  have ht0 := signed_euler (fun _ => 1) (by simp) s hs
  simp only [Int.cast_one] at ht0
  have ht3 := signed_euler (c 3) (character_laws 3 (by decide) _ (hc 3)) s hs
  have ht5 := signed_euler (c 5) (character_laws 5 (by decide) _ (hc 5)) s hs
  have ht7 := signed_euler (c 7) (character_laws 7 (by decide) _ (hc 7)) s hs
  let k : ℝ := (34332/100000)*(1 + 1/503)
  have hlim := ((((ht0.1.const_mul (s-1)).mul ht3.1).mul ht5.1).mul ht7.1).mul_const k
  intro X
  have hpos : 0 ≤ s-1 := by linarith
  refine le_trans (ge_of_tendsto hlim ?_) ?_
  · filter_upwards [eventually_gt_atTop X,eventually_ge_atTop 512] with Y hy hy'
    have hb := finite_euler_bound g hg hg0 r (weight_range r hr) hv s hs X Y hy
    refine (mul_le_mul_of_nonneg_left hb hpos).trans ?_
    have he := Finset.prod_congr (s₁ := Y.primesBelow) rfl fun p hp =>
      ratio_identity r hr c hc C hC p (Nat.mem_primesBelow.mp hp).2 s hs
    rw [he, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    have hn (a : ℕ → ℤ) (ha : ∀ n, |(a n:ℝ)| ≤ 1) :
        0 ≤ ∏ p ∈ Y.primesBelow, (1-(a p:ℝ)/(p:ℝ)^s)⁻¹ := by
      exact prod_nonneg fun p hp => (inv_pos.mpr (factor_pos _ (ha p)
        (Nat.mem_primesBelow.mp hp).2 (by linarith : 0 < s))).le
    have hn0 := hn (fun _ => 1) (by simp)
    simp only [Int.cast_one] at hn0
    exact mul_le_mul_of_nonneg_left (ratio_product r hr c hc C hC s hs hsmall Y hy')
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpos hn0)
        (hn _ (character_laws 3 (by decide) _ (hc 3)).2.2))
        (hn _ (character_laws 5 (by decide) _ (hc 5)).2.2))
        (hn _ (character_laws 7 (by decide) _ (hc 7)).2.2))
  · have hh := mul_le_mul hz'.le h3' ht3.2 (by norm_num)
    have hh' := mul_le_mul hh h5' ht5.2 (by norm_num)
    have hh'' := mul_le_mul hh' h7' ht7.2 (by norm_num)
    exact (mul_le_mul_of_nonneg_right hh'' (show 0 ≤ k by unfold k; norm_num)).trans
      (by unfold k; norm_num)

/-! ## From a real cutoff to an integer block -/

lemma round_abel (C t : ℝ) (hc : 0 ≤ C) (ht : 100000 * (C + 2) ≤ t) :
    ∃ N : ℕ, t < N ∧ t ≤ log N ∧ (log N - t) * (log N + C) ≤ 1/10000 := by
  let N := ⌈exp t⌉₊
  have h1 : exp t ≤ N := Nat.le_ceil _
  have h2 : (N : ℝ) < exp t + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have h0 : 0 ≤ t := by linarith
  have htN : t < N := by linarith [add_one_le_exp t]
  have hN := h0.trans_lt htN
  have hlo : t ≤ log N := by simpa using log_le_log (exp_pos t) h1
  refine ⟨N, htN, hlo, ?_⟩
  have hd : log N - t ≤ 1 / exp t := by
    have h := log_le_sub_one_of_pos (div_pos hN (exp_pos t))
    rw [log_div hN.ne' (exp_pos t).ne', log_exp] at h
    refine h.trans ?_
    have h' : (N : ℝ)/exp t ≤ (exp t + 1)/exp t :=
      div_le_div_of_nonneg_right h2.le (exp_pos _).le
    rw [add_div, div_self (exp_pos _).ne'] at h'
    linarith
  have hδ : log N - t ≤ 1 := hd.trans ((div_le_iff₀ (exp_pos t)).mpr (by
    rw [one_mul]; exact one_le_exp h0))
  have hs : 0 ≤ log N + C := by linarith
  refine (mul_le_mul_of_nonneg_right hd hs).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (exp_pos _)]
  have he := quadratic_le_exp_of_nonneg h0
  have hsq := mul_le_mul_of_nonneg_right ht h0
  nlinarith [mul_nonneg hc h0]

lemma choose_abel (A : ℝ → ℝ) (b g : ArithmeticFunction ℝ)
    (ha : ∀ t, A t = ∑ e ∈ Icc 1 ⌊exp t⌋₊, b e * (t - log e))
    (hbg : ∀ n, |b n| ≤ g n) (hi : b * g = 1)
    (hub : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ X : ℕ, (s-1) *
        (∑ d ∈ Icc 1 X, g d * (d:ℝ)^(1-s)) ≤ 3/16)
    (B : ℕ) :
    ∃ N : ℕ, B < N ∧ 5307/1000 < 12*A (9*(log N/10)) - 11*A (8*(log N/10)) := by
  have hl := model_local A b g ha hbg
  have hu : ∀ t, 0 ≤ t → (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d * A (t-log d)) = t := by
    intro t ht
    simp_rw [ha]
    exact undo_convolution b g hi t ht
  have hg (d : ℕ) := (abs_nonneg _).trans (hbg d)
  have hlarge := abel_large_model A g hg hu hl hub
  obtain ⟨C,hc,hs⟩ := linear_mass g hg hub
  obtain ⟨x, hx, hA⟩ := large_combination A hl hlarge (max (B:ℝ) (100000*(C+2)))
  obtain ⟨hxB, hxC⟩ := max_le_iff.mp hx
  obtain ⟨N, hxN, hN, hr⟩ := round_abel C (10*x/9) hc (by linarith)
  have hBN : (B : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  refine ⟨N, by exact_mod_cast hBN, ?_⟩
  have near (u v : ℝ) (hu' : u ≤ v) (hv : v ≤ log N)
      (hd : v - u ≤ log N - 10*x/9) : |A v - A u| ≤ 1/10000 := by
    have h := model_lipschitz A b g ha hbg v u (log N) hv (hu'.trans hv)
    rw [abs_of_nonneg (sub_nonneg.mpr hu')] at h
    exact h.trans ((mul_le_mul hd (hs _ (log_natCast_nonneg N))
      (sum_nonneg fun d _ => hg d) (by linarith)).trans hr)
  have h9 := near x (9*(log N/10)) (by linarith) (by linarith [log_natCast_nonneg N])
    (by linarith)
  have h8 := near (8*x/9) (8*(log N/10)) (by linarith) (by linarith [log_natCast_nonneg N])
    (by linarith)
  linarith [(abs_le.mp h9).1, (abs_le.mp h8).2]

lemma restricted_mass (g G : ArithmeticFunction ℝ)
    (hg : g.IsMultiplicative) (hG : G.IsMultiplicative)
    (r R : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p) (hle : ∀ p, r p ≤ R p)
    (hgp : ∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4 * r p * (3*r p)^k)
    (hGp : ∀ p k : ℕ, p.Prime → G (p^(k+1)) = 4 * R p * (3*R p)^k)
    (n : ℕ) : g n ≤ G n := by
  by_cases hn : n = 0
  · simp [hn]
  have hpp (p i : ℕ) (hp : p.Prime) : 0 ≤ g (p^i) ∧ g (p^i) ≤ G (p^i) := by
    cases i with
    | zero => simp [hg.1, hG.1]
    | succ k =>
      rw [hgp _ _ hp, hGp _ _ hp]
      have hp0 := hr p
      have hp1 := hle p
      constructor
      · positivity
      · gcongr
        linarith
  rw [hg.multiplicative_factorization g hn, hG.multiplicative_factorization G hn,
    Finsupp.prod, Finsupp.prod]
  exact prod_le_prod
    (fun p hp => (hpp p _ (Nat.prime_of_mem_primeFactors (n := n) hp)).1)
    (fun p hp => (hpp p _ (Nat.prime_of_mem_primeFactors (n := n) hp)).2)

/-! ## From coefficients to the two short kernels -/

/-- Count sublists with their signs, retaining all occurrences of repeated factors. -/
lemma group_sublists (L : List (List ℕ)) (hL : ∀ S ∈ L, 0 < S.prod)
    (x T : ℝ) (hx : x ≤ T) :
    (L.map (fun S => (-1:ℝ)^S.length * max (x - log S.prod) 0)).sum =
    ∑ d ∈ Icc 1 ⌊exp T⌋₊,
      (L.map (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum * max (x - log d) 0 := by
  induction L with
  | nil => simp
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib,
      ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))]
    congr 1
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have hlt : T < log S.prod := by
        by_contra! hle
        exact h (in_block.mpr ⟨hL S (by simp), hle⟩)
      rw [max_eq_right (by linarith : x - log S.prod ≤ 0), mul_zero]

lemma sublist_kernel (m : ℕ) (x T : ℝ) (hx : x ≤ T) :
    let L := m.primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))
    (L.sublists'.map fun S => (-1 : ℝ) ^ S.length * max (x - S.sum) 0).sum =
    ∑ d ∈ Icc 1 ⌊exp T⌋₊,
      (m.primeFactorsList.sublists'.map (fun S =>
        if S.prod = d then (-1:ℝ)^S.length else 0)).sum * max (x - log d) 0 := by
  have hp : ∀ S ∈ m.primeFactorsList.sublists', ∀ p ∈ S, 0 < p :=
    fun _ h _ hp => Nat.pos_of_mem_primeFactorsList ((List.mem_sublists'.mp h).subset hp)
  dsimp only
  rw [← group_sublists _ (fun S hs => List.prod_pos (hp S hs)) x T hx,
    List.sublists'_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro S hs
  have hn : ∀ y ∈ S.map (fun p : ℕ => (p : ℝ)), y ≠ 0 := by
    intro y hy
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hy
    exact_mod_cast (hp S hs p hp').ne'
  simp only [Function.comp_apply, List.length_map, Nat.cast_list_prod,
    Real.log_list_prod hn, List.map_map, Function.comp_def]

lemma short_error (f : ℕ → ℕ) (b : ℕ → ℝ) (N : ℕ) (T x : ℝ)
    (hx : x ≤ T) (ht : T ≤ log N)
    (hc : (∑ d ∈ Icc 1 ⌊exp T⌋₊,
      |(∑ i ∈ range N, ((f (N+i)).primeFactorsList.sublists'.map
        (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum) - (N:ℝ) * b d|) *
        log N ≤ N/10000) :
    |(∑ i ∈ range N,
      let L := (f (N+i)).primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))
      (L.sublists'.map fun S => (-1:ℝ)^S.length * max (x - S.sum) 0).sum) -
      (N : ℝ) * (∑ d ∈ Icc 1 ⌊exp x⌋₊, b d * (x - log d))| ≤ N/10000 := by
  have h := fun m => sublist_kernel m x T hx
  dsimp only at h ⊢
  simp_rw [h]
  rw [Finset.sum_comm, extend_kernel b x T hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ hc
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro d hd
  rw [← Finset.sum_mul, ← mul_assoc, ← sub_mul, abs_mul,
    abs_of_nonneg (le_max_right _ (0:ℝ))]
  have he := log_natCast_nonneg d
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (log_natCast_nonneg N)) (abs_nonneg _)

lemma combine (f : ℕ → ℕ) (b : ℕ → ℝ) (N : ℕ) (hn : 0 < N)
    (hc : (∑ d ∈ Icc 1 ⌊exp (9*(log N/10))⌋₊,
      |(∑ i ∈ range N, ((f (N+i)).primeFactorsList.sublists'.map
        (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum) - (N:ℝ) * b d|) *
        log N ≤ N/10000)
    (hbig : let A := fun t : ℝ => ∑ e ∈ Icc 1 ⌊exp t⌋₊, b e * (t - log e)
            5307/1000 < 12*A (9*(log N/10)) - 11*A (8*(log N/10))) :
    (53 / 10 : ℝ) * N ≤ ∑ i ∈ range N,
      let L := (f (N+i)).primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))
      let W := fun t : ℝ =>
        (L.sublists'.map fun S => (-1 : ℝ) ^ S.length * max (t - S.sum) 0).sum
      let u := Real.log N / 10
      12 * W (9*u) - 11 * W (8*u) := by
  have hT := log_natCast_nonneg N
  have h9 := short_error f b N _ (9*(log N/10)) le_rfl (by linarith) hc
  have h8 := short_error f b N (9*(log N/10)) (8*(log N/10)) (by linarith) (by linarith) hc
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  dsimp only at hbig h9 h8 ⊢
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [hn', mul_lt_mul_of_pos_left hbig hn', (abs_le.mp h9).1, (abs_le.mp h8).2]

/-- The expected coefficients give a large model mean on arbitrarily late blocks. -/
lemma model_and_majorant (a : ℕ) :
    let r := fun p : ℕ => if p ∣ a then (0 : ℝ) else
      if p % 8 = 1 then 1 / ((p-1 : ℕ) : ℝ) else 0
    ∃ b : ArithmeticFunction ℝ, b.IsMultiplicative ∧
      (∀ p k : ℕ, p.Prime → b (p^(k+1)) = -4 * r p * (-r p)^k) ∧
      ∃ g : ArithmeticFunction ℝ, g.IsMultiplicative ∧
        (∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4*r p*(3*r p)^k) ∧
        (∀ d, |b d| ≤ g d) ∧
        (∃ L : ℝ, ∀ t : ℝ, 0 ≤ t → (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d) ≤ t + L) ∧
      ∀ B : ℕ, ∃ N : ℕ, B < N ∧
        let A := fun t : ℝ => ∑ e ∈ Icc 1 ⌊exp t⌋₊, b e * (t - log e)
        5307/1000 < 12*A (9*(log N/10)) - 11*A (8*(log N/10)) := by
  let R := fun p : ℕ => if p % 8 = 1 then 1 / ((p-1 : ℕ) : ℝ) else 0
  let r := fun p : ℕ => if p ∣ a then (0 : ℝ) else R p
  have hR (p : ℕ) : 0 ≤ R p := by unfold R; split <;> positivity
  have hr (p : ℕ) : 0 ≤ r p := by unfold r; split <;> simp [hR]
  have hle (p : ℕ) : r p ≤ R p := by unfold r; split <;> simp [hR]
  obtain ⟨b,hb,_,hbp⟩ := assemble (fun p k => -4 * r p * (-r p)^(k-1))
  obtain ⟨g,hg,_,hgp⟩ := assemble (fun p k => 4 * r p * (3*r p)^(k-1))
  obtain ⟨G,hG,_,hGp⟩ := assemble (fun p k => 4 * R p * (3*R p)^(k-1))
  simp only [Nat.add_sub_cancel] at hbp hgp hGp
  have hi := inverse_at_powers b g hb hg r hbp hgp
  have hbg := majorant b g hb hg r hr hbp hgp
  have hgG := restricted_mass g G hg hG r R hr hle hgp hGp
  let c : ℕ → ℕ → ℤ := fun j n =>
    if n%8 = 1 ∨ n%8 = j then 1 else if n%8 %2 = 0 then 0 else -1
  let C := fun (p : ℕ) (s : ℝ) =>
      (1+R p*(p:ℝ)^(1-s))/(1-3*R p*(p:ℝ)^(1-s)) *
      (1-1/(p:ℝ)^s)*(1-(c 3 p:ℝ)/(p:ℝ)^s)*(1-(c 5 p:ℝ)/(p:ℝ)^s)*(1-(c 7 p:ℝ)/(p:ℝ)^s)
  have hg0 (n : ℕ) := (abs_nonneg _).trans ((hbg n).trans (hgG n))
  have hGbound := abel_upper R (fun _ => rfl) c (fun _ _ => rfl) C (fun _ _ => rfl) G hG hg0 hGp
  let A := fun t : ℝ => ∑ e ∈ Icc 1 ⌊exp t⌋₊, b e * (t - log e)
  have hu : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ X : ℕ, (s-1) *
        (∑ d ∈ Icc 1 X, g d * (d:ℝ)^(1-s)) ≤ 3/16 := by
    filter_upwards [hGbound, self_mem_nhdsWithin] with s h hs
    intro X
    apply le_trans _ (h X)
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hgG d) (by positivity))
      (sub_nonneg.mpr (le_of_lt (show 1 < s from hs)))
  obtain ⟨L,_,hL⟩ := linear_mass g (fun d => (abs_nonneg _).trans (hbg d)) hu
  exact ⟨b,hb,hbp,g,hg,hgp,hbg,⟨L,hL⟩,choose_abel A b g (fun _ => rfl) hbg hi hu⟩

/-! ## The omitted prime copies and their generating series -/

lemma repeat_properties (d : ℕ) (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (j : ℕ) : 0 ≤ v j ∧ (v j ≠ 0 → j ≠ 0 ∧ j.primeFactors ⊆ d.primeFactors) := by
  by_cases hj : j = 0
  · simp [hj]
  rw [hv.multiplicative_factorization v hj,Finsupp.prod,Nat.support_factorization]
  have hpp (p : ℕ) (hp : p ∈ j.primeFactors) :
      0 ≤ v (p^j.factorization p) ∧ (v (p^j.factorization p) ≠ 0 → p ∈ d.primeFactors) := by
    have hh := Nat.prime_of_mem_primeFactors hp
    have hn : j.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hk,hpv _ _ hh]
    split
    next h => exact ⟨by positivity,fun _ => h⟩
    · simp
  refine ⟨prod_nonneg fun p hp => (hpp p hp).1,fun h => ⟨hj,fun p hp => ?_⟩⟩
  exact (hpp p hp).2 (fun he => h (Finset.prod_eq_zero hp he))

lemma repeat_series (d : ℕ) (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (q : ℕ → ℝ) (hq1 : q 1 = 1) (hq : ∀ m n, q (m*n) = q m*q n)
    (hqp : ∀ p : ℕ, p.Prime → ‖q p‖ < 1) :
    HasSum (fun j => v j * q j)
      (∏ p ∈ d.primeFactors, (1/(1-q p))^(d.factorization p)) := by
  let F := fun j => v j * q j
  have hpq (p n : ℕ) : q (p^n) = (q p)^n := by
    induction n with
    | zero => simp [hq1]
    | succ n ih => rw [pow_succ,hq,ih,pow_succ]
  have hloc (p : ℕ) (hp : p.Prime) :
      HasSum (fun n => F (p^n)) ((1/(1-q p))^(d.factorization p)) := by
    by_cases h : p ∈ d.primeFactors
    · have hpos : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
        (by rwa [Nat.support_factorization])
      have hh := hasSum_choose_mul_geometric_of_norm_lt_one (d.factorization p-1) (hqp p hp)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d.factorization p)] at hh
      rw [div_pow,one_pow]
      refine hh.congr_fun (fun n => ?_)
      unfold F
      rw [hpq]
      cases n with
      | zero => simp [hv.1]
      | succ k => rw [hpv _ _ hp, if_pos h]
    · have hn : d.factorization p = 0 := by
        by_contra ht
        exact h (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr ht)
      rw [hn,pow_zero]
      refine (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun (fun n => ?_)
      cases n with
      | zero => simp [F,hv.1,hq1]
      | succ k => simp [F,hpv p k hp,h]
  have h1 : F 1 = 1 := by simp [F,hv.1,hq1]
  have hmul {x y : ℕ} (h : x.Coprime y) : F (x*y) = F x * F y := by
    unfold F; rw [hv.map_mul_of_coprime h,hq]; ring
  have hsum {p : ℕ} (hp : p.Prime) : Summable (fun n => ‖F (p^n)‖) :=
    (hloc p hp).summable.norm
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    h1 hmul hsum d.primeFactors).2
  rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)] at h
  have supp : Function.support F ⊆ Nat.factoredNumbers d.primeFactors := by
    intro j hj
    exact Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
      ((repeat_properties d v hv hpv j).2 (left_ne_zero_of_mul (show v j*q j ≠ 0 from hj)))
  apply (hasSum_subtype_iff_of_support_subset supp).mp
  have he : (∏ p ∈ d.primeFactors, ∑' n : ℕ, F (p^n)) =
      ∏ p ∈ d.primeFactors, (1/(1-q p))^(d.factorization p) :=
    prod_congr rfl fun p hp => (hloc p (Nat.prime_of_mem_primeFactors hp)).tsum_eq
  rw [← he]
  exact h

lemma reciprocal_power (p : ℕ) (hp : p.Prime) (k : ℕ) :
    1/(p:ℝ)^(k+1) * (1/(1-1/(p:ℝ)))^(k+1) = (1/((p-1:ℕ):ℝ))^(k+1) := by
  have hh : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, ← one_div_pow, ← mul_pow]
  congr 1
  have hu : 0 < (p:ℝ)-1 := by linarith
  have hv : 0 < (p:ℝ) := by linarith
  rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp]
  field_simp

lemma root_ratio (p : ℕ) (_hp : p.Prime) :
    1/(1-1/√(p:ℝ)) = 1/(1-1/(p:ℝ)) * (1 + 1/√(p:ℝ)) := by
  have he : 1-1/(p:ℝ) = (1-1/√(p:ℝ))*(1+1/√(p:ℝ)) := by
    rw [mul_comm (1-1/√(p:ℝ)), ← sq_sub_sq, one_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have h2 : 0 < 1+1/√(p:ℝ) := by positivity
  rw [he, div_mul_eq_div_div, div_mul_cancel₀ _ h2.ne']

lemma extra_root (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (1+1/√(p:ℝ))^(k+1) ≤ (if p < 1024 then (3:ℝ) else 1) *
      ((p:ℝ)^(k+1))^(1/100:ℝ) * 3^k := by
  have hh : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hs : 1 < √(p:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ)]
  have h1 : 1+1/√(p:ℝ) ≤ 3 := by
    have hu : 1/√(p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  rw [pow_succ', mul_assoc]
  have h2 : 1 ≤ (p:ℝ)^k := one_le_pow₀ hh.le
  have h3 : (p:ℝ)^(1/100:ℝ) ≤ ((p:ℝ)^(k+1))^(1/100:ℝ) := by
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    rw [pow_succ]
    exact le_mul_of_one_le_left (by positivity) h2
  rw [← mul_assoc]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h1 k) (by positivity)
    (mul_nonneg (by split <;> norm_num) (by positivity))
  split
  · exact h1.trans (le_mul_of_one_le_right (by norm_num)
      ((Real.one_le_rpow hh.le (by norm_num)).trans h3))
  next h =>
    rw [one_mul]
    have h1024 : 1024 ≤ (p:ℝ) := by exact_mod_cast (show 1024 ≤ p by omega)
    have h32 : 32 ≤ √(p:ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ)]
    have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) h32
    refine (show 1+1/√(p:ℝ) ≤ 33/32 by linarith).trans (le_trans ?_ h3)
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0:ℝ)<100),
      ← Real.rpow_mul (by positivity)]
    norm_num
    linarith

lemma reverse_tail (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (h0 : v 0 = 0)
    (u w T : ℝ) (_ht : 0 ≤ T)
    (hu : HasSum (fun j => v j * (1/(j:ℝ))) u)
    (hw : HasSum (fun j => v j * (1/√(j:ℝ))) w) :
    let a := ∑ j ∈ Icc 1 ⌊exp T⌋₊, v j * (1/(j:ℝ))
    0 ≤ a ∧ a ≤ u ∧ u - a ≤ exp (-T/2)*w := by
  let S := Icc 1 ⌊exp T⌋₊
  let F := fun j => v j * (1/(j:ℝ))
  have hF (j : ℕ) : 0 ≤ F j := mul_nonneg (hv _) (by positivity)
  have he : ∑ j ∈ S, F j ≤ u := (hu.summable.sum_le_tsum S (fun j _ => hF j)).trans_eq hu.tsum_eq
  refine ⟨sum_nonneg (fun j _ => hF j), he, sub_le_iff_le_add.mpr ?_⟩
  apply le_of_tendsto hu.tendsto_sum_nat
  apply Eventually.of_forall
  intro n
  let G := fun j => exp (-T/2)*(v j*(1/√(j:ℝ)))
  have hG (j : ℕ) : 0 ≤ G j := mul_nonneg (exp_pos _).le (mul_nonneg (hv _) (by positivity))
  have hle (j : ℕ) : F j ≤ G j + (if j ∈ S then F j else 0) := by
    by_cases hj : j ∈ S
    · rw [if_pos hj]; exact le_add_of_nonneg_left (hG j)
    rw [if_neg hj,add_zero]
    by_cases hj0 : j = 0
    · simp [hj0,F,G,h0]
    have hjp : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
    have hu' : T ≤ log j := by
      by_contra! h
      exact hj (in_block.mpr ⟨Nat.pos_of_ne_zero hj0,h.le⟩)
    have hsq : 1/√(j:ℝ) ≤ exp (-T/2) := by
      rw [sqrt_eq_rpow, Real.rpow_def_of_pos hjp, one_div, ← exp_neg, exp_le_exp]
      linarith
    unfold F G
    rw [← mul_assoc, mul_comm _ (v j), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hv j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsq (by positivity))
    rw [div_mul_div_comm,Real.mul_self_sqrt hjp.le,one_mul]
  refine (sum_le_sum (s := range n) fun j _ => hle j).trans ?_
  rw [sum_add_distrib,← sum_filter]
  refine add_le_add ?_ ?_
  · have hs := hw.mul_left (exp (-T/2))
    exact (hs.summable.sum_le_tsum _ (fun j _ => hG j)).trans_eq hs.tsum_eq
  · exact sum_le_sum_of_subset_of_nonneg (fun _ hj => (mem_filter.mp hj).2)
      (fun j _ _ => hF j)

lemma repeat_sums (d : ℕ) (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (T : ℝ) (ht : 0 ≤ T) :
    let a := ∑ j ∈ Icc 1 ⌊exp T⌋₊, v j * (1/(j:ℝ))
    let u := ∏ p ∈ d.primeFactors, (1/(1-1/(p:ℝ)))^(d.factorization p)
    let w := ∏ p ∈ d.primeFactors, (1/(1-1/√(p:ℝ)))^(d.factorization p)
    0 ≤ a ∧ a ≤ u ∧ u - a ≤ exp (-T/2)*w := by
  apply reverse_tail v (fun j => (repeat_properties d v hv hpv j).1) v.map_zero _ _ T ht
  · apply repeat_series d v hv hpv (fun j => 1/(j:ℝ)) (by simp) (by intros; simp [mul_comm])
    intro p hp
    have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [div_lt_iff₀ (by linarith)]; linarith
  · apply repeat_series d v hv hpv (fun j => 1/√(j:ℝ)) (by simp)
      (by intros; simp [Real.sqrt_mul, mul_comm])
    intro p hp
    have h : 1 < √(p:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ),show 1 < (p:ℝ) by exact_mod_cast hp.one_lt]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [div_lt_iff₀ (by linarith)]; linarith

lemma local_prediction (p : ℕ) (hp : p.Prime) (k a : ℕ) (r : ℝ)
    (hr : r = if p ∣ a then (0 : ℝ) else if p%8 = 1 then 1/((p-1:ℕ):ℝ) else 0) :
    (-1:ℝ)^(k+1) * (if p%8 = 1 ∧ ¬ p ∣ a then 4 else 0) / p^(k+1) *
      (1/(1-1/(p:ℝ)))^(k+1) = -4*r*(-r)^k := by
  by_cases h : p ∣ a
  · simp [hr,h]
  by_cases h' : p%8 = 1
  · rw [if_pos ⟨h',h⟩,hr,if_neg h,if_pos h']
    rw [div_eq_mul_one_div, mul_assoc, reciprocal_power p hp k]
    rw [pow_succ,pow_succ,neg_pow]
    ring
  · simp [hr,h,h']

lemma predicted (a : ℕ) (r : ℕ → ℝ)
    (hr : ∀ p : ℕ, r p = if p ∣ a then (0 : ℝ) else if p%8 = 1 then 1/((p-1:ℕ):ℝ) else 0)
    (b : ArithmeticFunction ℝ) (hb : b.IsMultiplicative)
    (hbp : ∀ p k : ℕ, p.Prime → b (p^(k+1)) = -4*r p*(-r p)^k)
    (d : ℕ) (hd : d ≠ 0) :
    (∏ p ∈ d.primeFactors, (-1:ℝ)^(d.factorization p)) *
      (∏ p ∈ d.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0) / d *
        (∏ p ∈ d.primeFactors, (1/(1-1/(p:ℝ)))^(d.factorization p)) = b d := by
  have he : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ)^d.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hd
  rw [hb.multiplicative_factorization b hd,Finsupp.prod,Nat.support_factorization,he,
    ← prod_mul_distrib, ← prod_div_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hh := Nat.prime_of_mem_primeFactors hp
  have hn : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
    (by rwa [Nat.support_factorization])
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk,hbp _ _ hh]
  exact local_prediction p hh k a (r p) (hr p)

lemma tilt_bound (b g : ArithmeticFunction ℝ) (hb : b.IsMultiplicative) (hg : g.IsMultiplicative)
    (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p)
    (hbp : ∀ p k : ℕ, p.Prime → b (p^(k+1)) = -4*r p*(-r p)^k)
    (hgp : ∀ p k : ℕ, p.Prime → g (p^(k+1)) = 4*r p*(3*r p)^k)
    (d : ℕ) (hd : d ≠ 0) :
    |b d| * (∏ p ∈ d.primeFactors, (1+1/√(p:ℝ))^(d.factorization p)) ≤
      3^1024 * (d:ℝ)^(1/100:ℝ) * g d := by
  have ht : (∏ p ∈ d.primeFactors, if p < 1024 then (3:ℝ) else 1) ≤ 3^1024 := by
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_le_card (show {p ∈ d.primeFactors | p < 1024} ⊆ range 1024 from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  have he : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ)^d.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hd
  have hn := (abs_nonneg _).trans (majorant b g hb hg r hr hbp hgp d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (d:ℝ)^(1/100:ℝ))) hn)
  rw [hb.multiplicative_factorization b hd, hg.multiplicative_factorization g hd,
    Finsupp.prod,Finsupp.prod,Nat.support_factorization,he,Finset.abs_prod,
    ← Real.finsetProd_rpow _ _ (by intros; positivity),← prod_mul_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod (fun p hp => by positivity) (fun p hp => ?_)
  have hh := Nat.prime_of_mem_primeFactors hp
  have hn : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
    (by rwa [Nat.support_factorization])
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk,hbp _ _ hh,hgp _ _ hh,abs_mul,abs_pow,abs_neg,abs_of_nonneg (hr p),
    abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg (hr p)]
  have hrp := hr p
  apply le_trans (mul_le_mul_of_nonneg_left (extra_root p hh k) (by positivity))
  rw [mul_pow (3:ℝ)]
  exact le_of_eq (by ring)

/-! ## Pointwise discrepancies through the secondary cutoff -/

lemma period_error (d : ℕ) (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (hd : d ≠ 0) (T : ℝ) (_ht : 0 ≤ T) (N : ℕ)
    (R ρ : ℕ → ℝ) (hρ : ∀ l, 0 ≤ ρ l)
    (he : ∀ x y : ℕ, x.primeFactors = y.primeFactors → ρ x = ρ y)
    (hc : ∀ l : ℕ, l ≠ 0 → |R l - N * (ρ l / l)| ≤ ρ l) :
    let a := ∑ j ∈ Icc 1 ⌊exp T⌋₊, v j * (1/(j:ℝ))
    |(∑ j ∈ Icc 1 ⌊exp T⌋₊, v j * R (d*j)) - N * (ρ d / d) * a| ≤
      exp T * ρ d * a := by
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hj0 : j ≠ 0 := by omega
  by_cases hv0 : v j = 0
  · simp [hv0]
  have hsub := ((repeat_properties d v hv hpv j).2 hv0).2
  have heq : ρ (d*j) = ρ d := he _ _ (by
    rw [Nat.primeFactors_mul hd hj0, Finset.union_eq_left.mpr hsub])
  have h := hc (d*j) (mul_ne_zero hd hj0)
  rw [heq,Nat.cast_mul] at h
  have hvj := (repeat_properties d v hv hpv j).1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hj' : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have hjt := (Nat.le_floor_iff (exp_pos T).le).mp hu
  rw [show (N:ℝ) * (ρ d/d) * (v j * (1/(j:ℝ))) =
      v j * (N * (ρ d / ((d:ℝ)*j))) by ring, ← mul_sub, abs_mul, abs_of_nonneg hvj]
  refine (mul_le_mul_of_nonneg_left h hvj).trans ?_
  have h1 : 1 ≤ exp T*(1/(j:ℝ)) := by rw [← mul_div_assoc,mul_one,le_div_iff₀ hj']; simpa
  have h2 := le_mul_of_one_le_right (mul_nonneg hvj (hρ d)) h1
  exact h2.trans_eq (by ring)

lemma local_discrepancy (d : ℕ) (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (hd : d ≠ 0) (N : ℕ) (_hsize : log d ≤ log N)
    (R ρ : ℕ → ℝ) (hρ : ∀ l, 0 ≤ ρ l)
    (he : ∀ x y : ℕ, x.primeFactors = y.primeFactors → ρ x = ρ y)
    (hc : ∀ l : ℕ, l ≠ 0 → |R l - N * (ρ l / l)| ≤ ρ l)
    (σ b g : ℝ)
    (hb : σ * ρ d / d * (∏ p ∈ d.primeFactors, (1/(1-1/(p:ℝ)))^(d.factorization p)) = b)
    (hbg : |b| ≤ g)
    (hbound : |b| * (∏ p ∈ d.primeFactors, (1+1/√(p:ℝ))^(d.factorization p)) ≤
      3^1024 * (d:ℝ)^(1/100:ℝ) * g) :
    |σ * (∑ j ∈ Icc 1 ⌊exp (log N/20)⌋₊, v j * R (d*j)) - N*b| ≤
      (exp (log N/20) * d + N * exp (-(log N/20)/2) * (3^1024 * (d:ℝ)^(1/100:ℝ))) * g := by
  let T := log N/20
  have ht : 0 ≤ T := div_nonneg (log_natCast_nonneg _) (by norm_num)
  let a := ∑ j ∈ Icc 1 ⌊exp T⌋₊, v j * (1/(j:ℝ))
  let u := ∏ p ∈ d.primeFactors, (1/(1-1/(p:ℝ)))^(d.factorization p)
  let w := ∏ p ∈ d.primeFactors, (1/(1-1/√(p:ℝ)))^(d.factorization p)
  let z := ∏ p ∈ d.primeFactors, (1+1/√(p:ℝ))^(d.factorization p)
  let M := ∑ j ∈ Icc 1 ⌊exp T⌋₊, v j * R (d*j)
  let c := σ * ρ d / d
  change c*u = b at hb
  obtain ⟨ha,hau,htail⟩ := repeat_sums d v hv hpv T ht
  change 0 ≤ a at ha
  change a ≤ u at hau
  change u - a ≤ exp (-T/2)*w at htail
  have hu := ha.trans hau
  have h1 : |c| * u = |b| := by rw [← hb,abs_mul,abs_of_nonneg hu]
  have h2 : w = u*z := by
    unfold w u z
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    rw [root_ratio p (Nat.prime_of_mem_primeFactors hp),mul_pow]
  have h3 := period_error d v hv hpv hd T ht N R ρ hρ he hc
  change |M-N*(ρ d/d)*a| ≤ exp T*ρ d*a at h3
  have hd' : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have h4 : |σ| *ρ d = d*|c| := by
    unfold c
    rw [abs_div,abs_mul,abs_of_nonneg (hρ d), abs_of_pos hd']
    field_simp
  rw [add_mul]
  apply le_trans (abs_sub_le (σ*M) (N*c*a) (N*b))
  apply add_le_add
  · rw [show (N:ℝ)*c*a = σ*(N*(ρ d/d)*a) by unfold c; ring,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
    have he' : |c| *a ≤ g := (mul_le_mul_of_nonneg_left hau (abs_nonneg _)).trans (h1.le.trans hbg)
    calc
      _ = exp T * d * (|c| *a) := by linear_combination exp T*a*h4
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)
  · rw [← hb,← mul_assoc,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
      abs_sub_comm a u,abs_of_nonneg (sub_nonneg.mpr hau)]
    refine (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ (N:ℝ)*|c|)).trans ?_
    calc
      _ = N * exp (-T/2) * (|b| * z) := by rw [h2,← h1]; ring
      _ ≤ _ := by
        rw [mul_assoc ((N:ℝ) * exp _)]
        exact mul_le_mul_of_nonneg_left hbound (by positivity)

lemma local_loss (d N : ℕ) (hd : 0 < d) (hN : 0 < N) (hx : log d ≤ 9*(log N/10)) :
    exp (log N/20) * d + N * exp (-(log N/20)/2) * (3^1024 * (d:ℝ)^(1/100:ℝ)) ≤
      N * ((1+3^1024) * exp (-(log N/100))) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hnl := log_natCast_nonneg N
  rw [add_mul,one_mul,mul_add]
  apply add_le_add
  · conv_lhs => rhs; rw [← Real.exp_log hd']
    conv_rhs => lhs; rw [← Real.exp_log hN']
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  · rw [mul_assoc, mul_left_comm (exp _),Real.rpow_def_of_pos hd',
      ← exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
      (by positivity)) hN'.le

lemma log_power_decay (K C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      K * exp (-(log N/100)) * (log N+C) * log N ≤ 1/20000 := by
  have hlim : Tendsto (fun N : ℕ => log N/100) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlim
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hlim
  have h := (h2.const_mul (10000*K)).add (h1.const_mul (100*K*C))
  have he := h.eventually (gt_mem_nhds (show (10000*K)*0+100*K*C*0 < 1/20000 by norm_num))
  filter_upwards [he] with N hn
  simp only [Function.comp_apply] at hn
  linarith only [hn]

lemma sum_loss (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (C : ℝ) (hC : ∀ t : ℝ, 0 ≤ t → (∑ d ∈ Icc 1 ⌊exp t⌋₊, g d) ≤ t + C) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ → ℝ,
      (∀ d : ℕ, 0 < d → log d ≤ 9*(log N/10) →
        e d ≤ (exp (log N/20) * d + N * exp (-(log N/20)/2) *
          (3^1024 * (d:ℝ)^(1/100:ℝ))) * g d) →
      (∑ d ∈ Icc 1 ⌊exp (9*(log N/10))⌋₊, e d) * log N ≤ N/20000 := by
  let K : ℝ := 1+3^1024
  filter_upwards [log_power_decay K C, eventually_gt_atTop 0] with N hn hN
  intro e he
  let A := (N:ℝ) * (K * exp (-(log N/100)))
  have ha : 0 ≤ A := by unfold A K; positivity
  have hl := log_natCast_nonneg N
  have hsum : (∑ d ∈ Icc 1 ⌊exp (9*(log N/10))⌋₊, e d) ≤ A * (log N+C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hC (9*(log N/10)) (by linarith)).trans
      (by linarith : 9*(log N/10)+C ≤ log N+C)) ha)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd',hx⟩ := in_block.mp hd
    exact (he d hd' hx).trans (mul_le_mul_of_nonneg_right (local_loss d N hd' hN hx) (hg d))
  refine (mul_le_mul_of_nonneg_right hsum hl).trans ?_
  unfold A
  rw [mul_assoc (N:ℝ) _ (log N+C),mul_assoc (N:ℝ), div_eq_mul_one_div (N:ℝ) 20000]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg N)

lemma repeated_model (a : ℕ) (R : ℕ → ℕ → ℝ)
    (ρ σ : ℕ → ℝ)
    (hρ : ∀ l : ℕ, ρ l = ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0)
    (hσ : ∀ d : ℕ, σ d = ∏ p ∈ d.primeFactors, (-1:ℝ)^d.factorization p)
    (hR : ∀ N l : ℕ, l ≠ 0 → |R N l - N * (ρ l / l)| ≤ ρ l)
    (v : ℕ → ArithmeticFunction ℝ) (hv : ∀ d, (v d).IsMultiplicative)
    (hpv : ∀ d p k : ℕ, p.Prime → v d (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0) :
    let M := fun N d : ℕ => σ d *
      ∑ j ∈ Icc 1 ⌊exp (log N/20)⌋₊, v d j * R N (d*j)
    ∃ b : ArithmeticFunction ℝ, (∀ B : ℕ, ∃ N : ℕ, B < N ∧
        let A := fun t : ℝ => ∑ e ∈ Icc 1 ⌊exp t⌋₊, b e * (t - log e)
        5307/1000 < 12*A (9*(log N/10)) - 11*A (8*(log N/10))) ∧
      ∀ᶠ N : ℕ in atTop, (∑ d ∈ Icc 1 ⌊exp (9*(log N/10))⌋₊, |M N d - N*b d|) *
        log N ≤ N/20000 := by
  let r := fun p : ℕ => if p ∣ a then (0 : ℝ) else
    if p % 8 = 1 then 1 / ((p-1 : ℕ) : ℝ) else 0
  have hr (p : ℕ) : 0 ≤ r p := by unfold r; split_ifs <;> positivity
  obtain ⟨b,hb,hbp,g,hg,hgp,hbg,⟨L,hL⟩,hmodel⟩ := model_and_majorant a
  refine ⟨b,hmodel,?_⟩
  have hg0 (d : ℕ) := (abs_nonneg _).trans (hbg d)
  have hp (l : ℕ) : 0 ≤ ρ l := by
    rw [hρ]; exact prod_nonneg fun p _ => by split <;> norm_num
  have he (x y : ℕ) (h : x.primeFactors = y.primeFactors) : ρ x = ρ y := by
    rw [hρ,hρ,h]
  filter_upwards [sum_loss g hg0 L hL] with N hN
  apply hN
  intro d hd hx
  refine local_discrepancy d (v d) (hv d) (hpv d) hd.ne' N
    (by linarith [log_natCast_nonneg N]) (R N) ρ hp he (hR N) (σ d) (b d) (g d)
    ?_ (hbg d) (tilt_bound b g hb hg r hr hbp hgp d hd.ne')
  rw [hσ,hρ]
  exact predicted a r (fun _ => rfl) b hb hbp d hd.ne'

lemma repeat_exists :
    ∃ v : ℕ → ArithmeticFunction ℝ, (∀ d, (v d).IsMultiplicative) ∧
      (∀ d p k : ℕ, p.Prime → v d (p^(k+1)) = if p ∈ d.primeFactors then
        (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0) := by
  have h (d : ℕ) := assemble (fun p k => if p ∈ d.primeFactors then
    (Nat.choose (k+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
  choose v hv _ hpv using h
  exact ⟨v,hv,hpv⟩

/-! ## Square divisors forced by many skipped copies -/

lemma repeated_square {d j : ℕ} (hd : d ≠ 0) (hj : j ≠ 0)
    (hsub : j.primeFactors ⊆ d.primeFactors) :
    ∃ t : ℕ, t ∣ j ∧ j ∣ t^2 ∧ t^2 ∣ d*j := by
  let f := Finsupp.mapRange (fun k : ℕ => (k+1)/2) (by decide) j.factorization
  have hf (p : ℕ) : f p = (j.factorization p+1)/2 := Finsupp.mapRange_apply ..
  have hle : f ≤ j.factorization := by intro p; rw [hf]; omega
  let t := f.prod (· ^ ·)
  have ht : t ∣ j := Nat.prod_pow_dvd_of_le_factorization hle
  have ht' : t ≠ 0 := ne_zero_of_dvd_ne_zero hj ht
  have he : t.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hle
  refine ⟨t,ht,?_,?_⟩
  · rw [← Nat.factorization_le_iff_dvd hj (pow_ne_zero _ ht'),Nat.factorization_pow,he]
    intro p
    rw [Finsupp.smul_apply,hf,smul_eq_mul]
    omega
  · rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ ht') (mul_ne_zero hd hj),
      Nat.factorization_pow,he,Nat.factorization_mul hd hj]
    intro p
    rw [Finsupp.smul_apply,hf,smul_eq_mul,Finsupp.add_apply]
    by_cases h : j.factorization p = 0
    · omega
    have hh : p ∈ j.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
    have h' : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (by rw [Nat.support_factorization]; exact hsub hh)
    omega

lemma packed_divisor (Y Z : ℝ) (_hy : 0 ≤ Y) (hz : 0 ≤ Z) (t : ℕ)
    (ht : t ≠ 0) (hlarge : Z < log t)
    (hp : ∀ p : ℕ, p.Prime → p ∣ t → log p ≤ Y) :
    ∃ r : ℕ, r ∣ t ∧ Z < log r ∧ log r ≤ Z+Y := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have h1 : t ≠ 1 := by rintro rfl; norm_num at hlarge; linarith
    obtain ⟨p,hp',hpt⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨q,rfl⟩ := hpt
    have hq := right_ne_zero_of_mul ht
    have hlog := hp p hp' (dvd_mul_right _ _)
    rcases le_or_gt (log q) Z with hh|hh
    · refine ⟨p*q,dvd_refl _,hlarge,?_⟩
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp'.ne_zero) (by exact_mod_cast hq)]
      linarith
    · have hlt : q < p*q := by
        simpa using Nat.mul_lt_mul_of_pos_right hp'.one_lt (Nat.pos_of_ne_zero hq)
      obtain ⟨r,hr,hz',hu⟩ := ih q hlt hq hh
        (fun a ha hd => hp a ha (hd.trans (dvd_mul_left _ _)))
      exact ⟨r,hr.trans (dvd_mul_left _ _),hz',hu⟩

lemma square_event {m d j : ℕ} (hm : m ≠ 0) (hj : d*j ∣ m)
    (hsub : j.primeFactors ⊆ d.primeFactors) (x : ℝ) (hx : 0 ≤ x)
    (hd : log d ≤ 9*(x/10)) (hlarge : x/20 < log j) :
    ∃ r : ℕ, r^2 ∣ m ∧ x/40 < log r ∧ log r ≤ 37*x/40 := by
  have hn := ne_zero_of_dvd_ne_zero hm hj
  obtain ⟨t,ht,hl,hr⟩ := repeated_square (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) hsub
  have ht0 := ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul hn) ht
  have hpos : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
  have hle := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero ht0) 2) hl
  have hlog := Real.log_le_log hpos (by exact_mod_cast hle : (j:ℝ) ≤ ((↑(t^2:ℕ)):ℝ))
  rw [Nat.cast_pow,Real.log_pow] at hlog
  norm_num at hlog
  have hp (p : ℕ) (hpp : p.Prime) (hpt : p ∣ t) : log p ≤ 9*(x/10) := by
    have hpj := (Nat.mem_primeFactors.mpr ⟨hpp,hpt.trans ht,right_ne_zero_of_mul hn⟩)
    have hpd := Nat.le_of_mem_primeFactors (hsub hpj)
    exact (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpd : (p:ℝ) ≤ d)).trans hd
  obtain ⟨r,hdv,hl',hu⟩ := packed_divisor (9*(x/10)) (x/40) (by linarith) (by linarith)
    t ht0 (by linarith) hp
  exact ⟨r,(pow_dvd_pow_of_dvd hdv 2).trans (hr.trans hj),hl',by linarith⟩

/-! ## Controlling the sublist multiplicity on exceptional indices -/

lemma smooth_weight (P : ℕ) (hP : 2^4000 ≤ P) (L : List ℕ)
    (hl : ∀ p ∈ L, 17 ≤ p) :
    ∃ q ∈ P.smoothNumbers, q ∣ L.prod ∧
      (L.length:ℝ) * log 2 ≤ log L.prod / 4000 + 49/200 * log q := by
  induction L with
  | nil => exact ⟨1,by simp [Nat.mem_smoothNumbers],by simp,by simp⟩
  | cons p L ih =>
    have hp := hl p (by simp)
    have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hL : ∀ p ∈ L, 17 ≤ p := fun p h => hl p (by simp [h])
    have hL' := List.prod_pos (s := L) fun p h => lt_of_lt_of_le (by decide : 0 < 17) (hL p h)
    obtain ⟨q,hq,hd,h⟩ := ih hL
    have hq' := Nat.ne_zero_of_mem_smoothNumbers hq
    rw [List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      Real.log_mul hpp.ne' (by exact_mod_cast hL'.ne')]
    by_cases hlt : p < P
    · refine ⟨p*q,Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt (by omega) hlt) hq,
        Nat.mul_dvd_mul_left p hd,?_⟩
      rw [Nat.cast_mul,Real.log_mul hpp.ne' (by exact_mod_cast hq')]
      have hu : (2:ℝ)^200 ≤ (17:ℝ)^49 := by norm_num
      have hh := log_le_log (by positivity) hu
      rw [Real.log_pow,Real.log_pow] at hh
      push_cast at hh
      have hp17 := log_le_log (by norm_num : (0:ℝ)<17) (by exact_mod_cast hp : (17:ℝ) ≤ p)
      linarith [log_natCast_nonneg p]
    · refine ⟨q,hq,hd.trans (dvd_mul_left _ _),?_⟩
      have hu : (2:ℝ)^4000 ≤ (p:ℝ) := by exact_mod_cast hP.trans (le_of_not_gt hlt)
      have hh := log_le_log (by positivity) hu
      rw [Real.log_pow] at hh
      push_cast at hh
      linarith

lemma smooth_mass (P : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q ∈ P.smoothNumbers) →
      (∑ q ∈ S, exp (-(log q/1000))) ≤ A := by
  let v := fun j : ℕ => exp (-(log j/1000))
  have hv (j : ℕ) : 0 ≤ v j := (exp_pos _).le
  have h1 : v 1 = 1 := by simp [v]
  let F := fun j : ℕ => if j = 0 then (0:ℝ) else v j
  have hf1 : F 1 = 1 := by simp [F,h1]
  have hf {m n : ℕ} (_ : m.Coprime n) : F (m*n) = F m * F n := by
    by_cases hm : m = 0
    · simp [F,hm]
    by_cases hn : n = 0
    · simp [F,hn]
    simp only [F,v,if_neg hm,if_neg hn,if_neg (mul_ne_zero hm hn),Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hm : (m:ℝ) ≠ 0) (by exact_mod_cast hn : (n:ℝ) ≠ 0),← Real.exp_add]
    ring_nf
  have hsum {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖F (p^k)‖) := by
    have hlog := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
    have hlt : v p < 1 := exp_lt_one_iff.mpr (by linarith)
    refine (summable_geometric_of_lt_one (hv _) hlt).congr (fun k => ?_)
    rw [Real.norm_eq_abs, show F (p^k) = v (p^k) from if_neg (pow_ne_zero _ hp.ne_zero),
      abs_of_nonneg (hv _)]
    unfold v
    rw [Nat.cast_pow, Real.log_pow,← Real.exp_nat_mul]; ring_nf
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1 hf hsum P).2
  have hn (q : P.smoothNumbers) : 0 ≤ F q := by
    unfold F; split; exact le_rfl; exact hv _
  refine ⟨(∑' q : P.smoothNumbers, F q), tsum_nonneg hn, ?_⟩
  intro S hs
  let e : ↥S ↪ P.smoothNumbers := ⟨fun q => ⟨q.val,hs _ q.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun q : P.smoothNumbers => q.val) he)⟩
  have hu := h.summable.sum_le_tsum (S.attach.map e) (fun q _ => hn q)
  rw [Finset.sum_map] at hu
  refine le_trans ?_ hu
  change (∑ q ∈ S, v q) ≤ _
  rw [← sum_attach S v]
  exact le_of_eq (sum_congr rfl fun q _ =>
    (if_neg (Nat.ne_zero_of_mem_smoothNumbers (hs _ q.property)) : F q.val = v q.val).symm)

lemma rho_bounds (a : ℕ) (ρ : ℕ → ℝ)
    (hρ : ∀ l : ℕ, ρ l = ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0) :
    (∀ l, 0 ≤ ρ l) ∧ (∀ P q : ℕ, q ∈ P.smoothNumbers → ρ q ≤ 4^P) ∧
    ∃ (g : ℕ → ℝ) (C : ℝ), (∀ n, 0 ≤ g n) ∧ (∀ r : ℕ, r ≠ 0 → ρ (r^2) ≤ r * g r) ∧
      ∀ x : ℝ, 0 ≤ x → (∑ r ∈ Icc 1 ⌊exp x⌋₊, g r) ≤ x + C := by
  refine ⟨fun l => ?_,fun P q hq => ?_,?_⟩
  · rw [hρ]; exact prod_nonneg fun _ _ => by split <;> norm_num
  · have hs : q.primeFactors ⊆ range P :=
      (Nat.primeFactors_subset_of_mem_smoothNumbers hq).trans (Finset.filter_subset _ _)
    rw [hρ]
    refine le_trans (b := ∏ _p ∈ q.primeFactors, (4:ℝ)) ?_ ?_
    · apply Finset.prod_le_prod <;> intros <;> split <;> norm_num
    · rw [prod_const]
      exact pow_le_pow_right₀ (by norm_num) ((card_le_card hs).trans (card_range _).le)
  obtain ⟨b,hb,hbp,g,hg,hgp,hbg,⟨C,hC⟩,_⟩ := model_and_majorant a
  refine ⟨g,C,fun n => (abs_nonneg _).trans (hbg n),?_,hC⟩
  intro r hr
  have he : (r:ℝ) = ∏ p ∈ r.primeFactors, (p:ℝ)^r.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hr
  rw [hρ,Nat.primeFactors_pow _ (by decide : 2 ≠ 0),hg.multiplicative_factorization g hr,
    Finsupp.prod,Nat.support_factorization,he,← prod_mul_distrib]
  apply Finset.prod_le_prod (fun p hp => by split <;> norm_num)
  intro p hp
  have hh := Nat.prime_of_mem_primeFactors hp
  have hn : r.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
    (by rwa [Nat.support_factorization])
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  by_cases hf : p%8=1 ∧ ¬ p ∣ a
  · rw [if_pos hf,hk,hgp _ _ hh]
    simp only [if_neg hf.2,if_pos hf.1]
    have hpp : 1 < (p:ℝ) := by exact_mod_cast hh.one_lt
    rw [Nat.cast_sub hh.one_lt.le,Nat.cast_one]
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have h1 : 1 ≤ (p:ℝ) * (1/(p-1:ℝ)) := by
      rw [← mul_div_assoc,le_div_iff₀ hp1]; linarith
    have h2 := one_le_pow₀ (show 1 ≤ (p:ℝ)*(3*(1/(p-1:ℝ))) by linarith) (n:=k)
    have h3 := one_le_mul_of_one_le_of_one_le h1 h2
    rw [mul_pow (p:ℝ)] at h3
    rw [pow_succ]
    linarith only [h3]
  · rw [if_neg hf]
    exact mul_nonneg (by positivity) ((abs_nonneg _).trans (hbg _))

lemma count_majorant {N l : ℕ} (R ρ : ℝ) (hc : |R - N * (ρ / l)| ≤ ρ) (_hl : 0 < l) :
    R ≤ ((N:ℝ)/l + 1) * ρ := by
  have h := (abs_le.mp hc).2
  rw [add_mul,one_mul,div_mul_eq_mul_div,← mul_div_assoc] at *
  linarith

lemma growth (a : ℕ) (f : ℕ → ℕ) (ha : 0 < a)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4))) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ range N, f (N+i) ≠ 0 ∧ log (f (N+i)) ≤ 401*log N/100 := by
  let c := 2*(4*a+2)^4
  have hc : 0 < c := by unfold c; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (100*log c))] with N hN hn
  change 100*log c ≤ log N at hn
  intro i hi
  have hi' := mem_range.mp hi
  have h : 0 < f (N+i) ∧ f (N+i) ≤ c*N^4 := by
    have hu : c*N^4 = ((4*a+2)*N)^4 + ((4*a+2)*N)^4 := by unfold c; ring
    rw [hu]
    rcases hf with ⟨rfl,rfl⟩|rfl
    · dsimp
      constructor
      · positivity
      · gcongr <;> omega
    · dsimp
      have h1 : 2*(N+i)+1 ≤ 4*N := by omega
      have h2 := Nat.mul_le_mul_right a h1
      constructor
      · positivity
      · gcongr <;> nlinarith
  refine ⟨h.1.ne',?_⟩
  have hl := Real.log_le_log (by exact_mod_cast h.1 : 0 < (f (N+i):ℝ))
    (by exact_mod_cast h.2 : (f (N+i):ℝ) ≤ ((c*N^4:ℕ):ℝ))
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by exact_mod_cast hc.ne') (by positivity),
    Real.log_pow] at hl
  push_cast at hl
  linarith

lemma large_factors (N a : ℕ) (f : ℕ → ℕ)
    (ρ : ℕ → ℝ)
    (hρ : ∀ l : ℕ, ρ l = ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0)
    (hR : ∀ l : ℕ, l ≠ 0 →
      |(∑ i ∈ range N, if l ∣ f (N+i) then (1:ℝ) else 0) - N * (ρ l / l)| ≤ ρ l)
    (i : ℕ) (hi : i ∈ range N) : ∀ p ∈ (f (N+i)).primeFactorsList, 17 ≤ p := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactorsList hp
  apply good_lower hp'
  by_contra ht
  have hz : ρ p = 0 := by simp [hρ,hp'.primeFactors,ht]
  have h := hR p hp'.ne_zero
  rw [hz,zero_div,mul_zero,sub_zero] at h
  have hu := (abs_le.mp h).2
  have hl := single_le_sum (f := fun j => if p ∣ f (N+j) then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) hi
  rw [if_pos (Nat.dvd_of_mem_primeFactorsList hp)] at hl
  exact one_pos.not_ge (hl.trans hu)

/-! ## Two bounds for the contribution of the exceptional indices -/

lemma cover_error (P : ℕ) (hP : 2^4000 ≤ P) (x : ℝ) (_hx : 0 ≤ x)
    (S Q : Finset ℕ)
    (hS : ∀ r : ℕ, x/40 < log r → log r ≤ 37*x/40 → r ∈ S)
    (hQ : ∀ q : ℕ, q ∈ P.smoothNumbers → x/25 < log q → log q ≤ 401*x/100 → q ∈ Q)
    (m : ℕ) (hm : m ≠ 0) (hsize : log m ≤ 401*x/100)
    (hl : ∀ p ∈ m.primeFactorsList, 17 ≤ p)
    (e : ℝ) (he : e ≤ 2^m.primeFactorsList.length)
    (hbad : 0 < e → ∃ r : ℕ, r^2 ∣ m ∧ x/40 < log r ∧ log r ≤ 37*x/40) :
    e ≤ (∑ r ∈ S, exp (3*x/250) * (if r^2 ∣ m then (1:ℝ) else 0)) +
      ∑ q ∈ Q, exp (x/800+49/200*log q) * (if q ∣ m then (1:ℝ) else 0) := by
  have hn (r : ℕ) (_ : r ∈ S) : 0 ≤ exp (3*x/250) * (if r^2 ∣ m then (1:ℝ) else 0) :=
    mul_nonneg (exp_pos _).le (by split <;> norm_num)
  have hn' (q : ℕ) (_ : q ∈ Q) : 0 ≤ exp (x/800+49/200*log q) * (if q ∣ m then (1:ℝ) else 0) :=
    mul_nonneg (exp_pos _).le (by split <;> norm_num)
  rcases le_or_gt e 0 with h|h
  · exact h.trans (add_nonneg (sum_nonneg hn) (sum_nonneg hn'))
  obtain ⟨q,hq,hd,hq'⟩ := smooth_weight P hP m.primeFactorsList hl
  rw [Nat.prod_primeFactorsList hm] at hd hq'
  have hqp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hq)
  have hu := Real.log_le_log hqp (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd : (q:ℝ) ≤ m)
  have hpow : (2:ℝ)^m.primeFactorsList.length = exp (m.primeFactorsList.length * log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [hpow] at he
  rcases le_or_gt (log q) (x/25) with ht|ht
  · obtain ⟨r,hr,h1,h2⟩ := hbad h
    apply le_add_of_le_of_nonneg _ (sum_nonneg hn')
    apply le_trans _ (single_le_sum hn (hS r h1 h2))
    rw [if_pos hr,mul_one]
    exact he.trans (exp_le_exp.mpr (by linarith))
  · apply le_add_of_nonneg_of_le (sum_nonneg hn)
    apply le_trans _ (single_le_sum hn' (hQ q hq ht (hu.trans hsize)))
    rw [if_pos hd,mul_one]
    exact he.trans (exp_le_exp.mpr (by linarith))

lemma square_cost {N r : ℕ} (hN : 0 < N)
    (hlo : log N/40 < log r) (hhi : log r ≤ 37*log N/40)
    {R ρ g : ℝ} (hc : |R - N * (ρ / (↑(r^2:ℕ):ℝ))| ≤ ρ)
    (hρ : ρ ≤ r*g) (hg : 0 ≤ g) :
    exp (3*log N/250)*R ≤ 2*exp (99*log N/100)*g := by
  have hx := log_natCast_nonneg N
  have hr : r ≠ 0 := by rintro rfl; norm_num at hlo; linarith
  have hr' : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := (count_majorant _ _ hc (pow_pos (Nat.pos_of_ne_zero hr) _)).trans
    (mul_le_mul_of_nonneg_left hρ (by positivity))
  rw [Nat.cast_pow,← mul_assoc,show ((N:ℝ)/r^2+1)*r = N/r + r by field_simp] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hg
  rw [mul_add,two_mul]
  apply add_le_add
  · rw [← exp_log (div_pos hN' hr'),log_div hN'.ne' hr'.ne',← exp_add,exp_le_exp]
    linarith
  · conv_lhs => rhs; rw [← exp_log hr']
    rw [← exp_add,exp_le_exp]; linarith

lemma smooth_cost {N q P : ℕ} (hN : 0 < N)
    (hlo : log N/25 < log q) (hhi : log q ≤ 401*log N/100)
    {R ρ : ℝ} (hc : |R - N * (ρ / (q:ℝ))| ≤ ρ) (hρ : ρ ≤ 4^P) :
    exp (log N/800+49/200*log q)*R ≤ 2*exp (99*log N/100)*4^P*exp (-(log q/1000)) := by
  have hx := log_natCast_nonneg N
  have hq : q ≠ 0 := by rintro rfl; norm_num at hlo; linarith
  have hq' : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := (count_majorant _ _ hc (Nat.pos_of_ne_zero hq)).trans
    (mul_le_mul_of_nonneg_left hρ (by positivity))
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_right_comm _ ((4:ℝ)^P)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_add, mul_one, mul_assoc (2:ℝ), ← exp_add,two_mul]
  apply add_le_add
  · rw [← exp_log (div_pos hN' hq'),log_div hN'.ne' hq'.ne',← exp_add,exp_le_exp]
    linarith
  · rw [exp_le_exp]; linarith

lemma error_total (a : ℕ) (f : ℕ → ℕ) (ha : 0 < a)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4)))
    (ρ : ℕ → ℝ)
    (hρ : ∀ l : ℕ, ρ l = ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0)
    (hR : ∀ N l : ℕ, l ≠ 0 →
      |(∑ i ∈ range N, if l ∣ f (N+i) then (1:ℝ) else 0) - N * (ρ l / l)| ≤ ρ l) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ → ℝ,
      (∀ i ∈ range N, e i ≤ 2^(f (N+i)).primeFactorsList.length) →
      (∀ i ∈ range N, 0 < e i → ∃ r : ℕ, r^2 ∣ f (N+i) ∧ log N/40 < log r ∧
        log r ≤ 37*log N/40) →
      (∑ i ∈ range N, e i) * log N ≤ N/20000 := by
  classical
  obtain ⟨_,hsm,g,C,hg,hg',hC⟩ := rho_bounds a ρ hρ
  obtain ⟨P,hP⟩ : ∃ P : ℕ, 2^4000 ≤ P := ⟨_,le_rfl⟩
  obtain ⟨A,hA,hA'⟩ := smooth_mass P
  filter_upwards [growth a f ha hf,eventually_gt_atTop 0,
    log_power_decay 2 (C+4^P*A)] with N hm hN hlim
  intro e he hbad
  let x := log N
  have hx : 0 ≤ x := log_natCast_nonneg N
  let S := (Icc 1 ⌊exp x⌋₊).filter (fun r : ℕ => x/40 < log r ∧ log r ≤ 37*x/40)
  let Q := (Icc 1 ⌊exp (401*x/100)⌋₊).filter (fun q : ℕ => q ∈ P.smoothNumbers ∧ x/25 < log q)
  have hs (r : ℕ) (hl : x/40 < log r) (hu : log r ≤ 37*x/40) : r ∈ S := by
    have hr : r ≠ 0 := by rintro rfl; norm_num at hl; linarith
    exact mem_filter.mpr ⟨in_block.mpr ⟨Nat.pos_of_ne_zero hr,by linarith⟩,hl,hu⟩
  have hq (q : ℕ) (hq : q ∈ P.smoothNumbers) (hl : x/25 < log q)
      (hu : log q ≤ 401*x/100) : q ∈ Q :=
    mem_filter.mpr ⟨in_block.mpr ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hq),hu⟩,hq,hl⟩
  let R := fun l : ℕ => ∑ i ∈ range N, if l ∣ f (N+i) then (1:ℝ) else 0
  let D := 2*exp (99*x/100)
  have hd : 0 ≤ D := by unfold D; positivity
  have htot : (∑ i ∈ range N, e i) ≤ (∑ r ∈ S, exp (3*x/250)*R (r^2)) +
      ∑ q ∈ Q, exp (x/800+49/200*log q)*R q := by
    have h := Finset.sum_le_sum (s := range N) fun i hi => cover_error P hP x hx S Q hs hq
      (f (N+i)) (hm i hi).1 (hm i hi).2 (large_factors N a f ρ hρ (hR N) i hi)
      (e i) (he i hi) (hbad i hi)
    rw [sum_add_distrib] at h
    refine h.trans_eq ?_
    unfold R
    simp_rw [Finset.mul_sum]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  have hsmall : (∑ r ∈ S, exp (3*x/250)*R (r^2)) ≤ D*(x+C) := by
    have hsub : S ⊆ Icc 1 ⌊exp x⌋₊ := filter_subset _ _
    have hl := (sum_le_sum_of_subset_of_nonneg hsub (f := g) (fun r _ _ => hg r)).trans (hC x hx)
    apply le_trans _ (mul_le_mul_of_nonneg_left hl hd)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hr' := (in_block.mp (mem_filter.mp hr).1).1.ne'
    obtain ⟨hl,hu⟩ := (mem_filter.mp hr).2
    exact square_cost hN hl hu (hR N _ (pow_ne_zero 2 hr')) (hg' r hr') (hg r)
  have hlarge : (∑ q ∈ Q, exp (x/800+49/200*log q)*R q) ≤ D*4^P*A := by
    have hq' : ∀ q ∈ Q, q ∈ P.smoothNumbers := fun q h => (mem_filter.mp h).2.1
    apply le_trans _ (mul_le_mul_of_nonneg_left (hA' Q hq') (by positivity : 0 ≤ D*4^P))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q h
    obtain ⟨hl,hu⟩ := in_block.mp (mem_filter.mp h).1
    exact smooth_cost hN (mem_filter.mp h).2.2 hu (hR N q hl.ne') (hsm P q (hq' q h))
  have hsum := htot.trans (add_le_add hsmall hlarge)
  have hd' : D = N * (2 * exp (-(x/100))) := by
    unfold D
    rw [mul_left_comm (N:ℝ) 2]
    conv_rhs => rhs; lhs; rw [← exp_log (by exact_mod_cast hN : 0 < (N:ℝ))]
    rw [← exp_add]
    unfold x
    congr 2
    ring
  have hu : (∑ i ∈ range N, e i) ≤ D*(x+(C+4^P*A)) := hsum.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right hu hx).trans ?_
  rw [hd',mul_assoc (N:ℝ) _ (x+_),mul_assoc (N:ℝ), div_eq_mul_one_div (N:ℝ) 20000]
  exact mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg N)

/-! ## From the exact binomial identity to a uniform short estimate -/

lemma total_sublists (L : List (List ℕ)) (D : Finset ℕ) :
    (∑ d ∈ D, |(L.map (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum|) ≤
      (L.length:ℝ) := by
  induction L with
  | nil => simp
  | cons S L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine le_trans (sum_le_sum fun d _ => abs_add_le _ _) ?_
    rw [Finset.sum_add_distrib, add_comm (L.length:ℝ)]
    refine add_le_add ?_ ih
    simp only [apply_ite abs, abs_pow,abs_neg,abs_one, one_pow,abs_zero,sum_ite_eq]
    split <;> norm_num

lemma one_error (m d : ℕ) (hm : m ≠ 0) (x : ℝ) (hx : 0 ≤ x) (hd : log d ≤ 9*(x/10))
    (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (u σ : ℝ)
    (heq : u = σ * ∑ j ∈ m.divisors, v j * (if d*j ∣ m then (1:ℝ) else 0)) :
    let a := σ * ∑ j ∈ Icc 1 ⌊exp (x/20)⌋₊, v j * (if d*j ∣ m then (1:ℝ) else 0)
    |u - a| ≤ |u| ∧ (0 < |u-a| → ∃ r : ℕ, r^2 ∣ m ∧ x/40 < log r ∧ log r ≤ 37*x/40) := by
  let S := Icc 1 ⌊exp (x/20)⌋₊
  let T := m.divisors ∩ S
  let F := fun j => v j * (if d*j ∣ m then (1:ℝ) else 0)
  have hF (j : ℕ) : 0 ≤ F j := mul_nonneg (repeat_properties d v hv hpv j).1
    (by split <;> norm_num)
  have ht : (∑ j ∈ T, F j) = ∑ j ∈ S, F j := by
    refine sum_subset inter_subset_right (fun j hj h => ?_)
    have hx : ¬d*j ∣ m := fun hj' => h (mem_inter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_of_mul_left_dvd hj',hm⟩,hj⟩)
    simp [F,hx]
  let U := m.divisors \ T
  have hdif : u - σ*(∑ j ∈ S, F j) = σ * ∑ j ∈ U, F j := by
    rw [← ht, heq,← mul_sub]
    exact congrArg (σ * ·) (sum_sdiff_eq_sub (f := F) (inter_subset_left : T ⊆ m.divisors)).symm
  dsimp only
  rw [hdif]
  constructor
  · rw [heq,abs_mul,abs_mul,abs_of_nonneg (sum_nonneg (s := U) (fun j _ => hF j)),
      abs_of_nonneg (sum_nonneg (s := m.divisors) (fun j _ => hF j))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun j _ _ => hF j)) (abs_nonneg _)
  · intro hn
    obtain ⟨j,hj,hj'⟩ : ∃ j ∈ U, F j ≠ 0 := by
      by_contra! h
      rw [sum_eq_zero h,mul_zero,abs_zero] at hn
      exact lt_irrefl _ hn
    have hv' : v j ≠ 0 := left_ne_zero_of_mul hj'
    have hdiv : d*j ∣ m := by by_contra ht'; simp [F,ht'] at hj'
    obtain ⟨h0,hsub⟩ := (repeat_properties d v hv hpv j).2 hv'
    apply square_event hm hdiv hsub x hx hd
    by_contra! h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    exact h2 (mem_inter.mpr ⟨h1, in_block.mpr ⟨Nat.pos_of_ne_zero h0,h⟩⟩)

/-! ## The two finite inputs and the transfer to the required inequality -/

/-- Count roots in complete periods, with at most one unit of error per residue. -/
def PeriodBound : Prop :=
  ∀ (a : ℕ) (f : ℕ → ℕ), 0 < a →
    ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4)) →
    let ρ := fun l : ℕ => ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0
    ∀ N l : ℕ, l ≠ 0 →
      |(∑ i ∈ range N, if l ∣ f (N+i) then (1:ℝ) else 0) - N * (ρ l / l)| ≤ ρ l

/-- Finite sublist enumeration by the last selected copy at each prime.
Here d*j is the product through those last copies. No limiting assertion
or hypothesis about the polynomial values is used in this identity. -/
def SublistIdentity : Prop :=
  ∀ m d : ℕ, m ≠ 0 → d ≠ 0 →
    ∀ v : ArithmeticFunction ℝ, v.IsMultiplicative →
      (∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
        (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0) →
      (m.primeFactorsList.sublists'.map
        (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum =
      (∏ p ∈ d.primeFactors, (-1:ℝ)^d.factorization p) *
        ∑ j ∈ m.divisors, v j * (if d*j ∣ m then (1:ℝ) else 0)

lemma empirical (hr : PeriodBound) (hs : SublistIdentity) (a : ℕ) (f : ℕ → ℕ) (ha : 0 < a)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4)))
    (v : ℕ → ArithmeticFunction ℝ) (hv : ∀ d, (v d).IsMultiplicative)
    (hpv : ∀ d p k : ℕ, p.Prime → v d (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0) :
    let R := fun N l : ℕ => ∑ i ∈ range N, if l ∣ f (N+i) then (1:ℝ) else 0
    let σ := fun d : ℕ => ∏ p ∈ d.primeFactors, (-1:ℝ)^d.factorization p
    ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ Icc 1 ⌊exp (9*(log N/10))⌋₊,
        |(∑ i ∈ range N, ((f (N+i)).primeFactorsList.sublists'.map
          (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum) -
          σ d * (∑ j ∈ Icc 1 ⌊exp (log N/20)⌋₊, v d j * R N (d*j))|) *
        log N ≤ N/20000 := by
  intro R σ
  let ρ := fun l : ℕ => ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0
  have ht := error_total a f ha hf ρ (fun _ => rfl) (hr a f ha hf)
  filter_upwards [ht,growth a f ha hf] with N hN hsize
  let x := log N
  let D := Icc 1 ⌊exp (9*(x/10))⌋₊
  let J := Icc 1 ⌊exp (x/20)⌋₊
  let L := fun i => (f (N+i)).primeFactorsList.sublists'
  let u := fun i d => ((L i).map (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum
  let F := fun i d => σ d * ∑ j ∈ J, v d j * (if d*j ∣ f (N+i) then (1:ℝ) else 0)
  let e := fun i => ∑ d ∈ D, |u i d - F i d|
  have hx := log_natCast_nonneg N
  have he (i : ℕ) (hi : i ∈ range N) (d : ℕ) (hd : d ∈ D) :
      |u i d - F i d| ≤ |u i d| ∧ (0 < |u i d - F i d| →
       ∃ r : ℕ, r^2 ∣ f (N+i) ∧ x/40 < log r ∧ log r ≤ 37*x/40) := by
    obtain ⟨hd0,hd'⟩ := in_block.mp hd
    exact one_error (f (N+i)) d (hsize i hi).1 x hx hd' (v d) (hv d) (hpv d)
      (u i d) (σ d) (hs _ _ (hsize i hi).1 hd0.ne' _ (hv d) (hpv d))
  have he' (i : ℕ) (hi : i ∈ range N) : e i ≤ 2^(f (N+i)).primeFactorsList.length := by
    have hu := total_sublists (L i) D
    unfold L at hu
    rw [List.length_sublists',Nat.cast_pow,Nat.cast_ofNat] at hu
    exact (sum_le_sum (fun d hd => (he i hi d hd).1)).trans hu
  have hbad (i : ℕ) (hi : i ∈ range N) (hp : 0 < e i) :
      ∃ r : ℕ, r^2 ∣ f (N+i) ∧ x/40 < log r ∧ log r ≤ 37*x/40 := by
    by_contra hn
    have hle : e i ≤ 0 := sum_nonpos fun d hd =>
      le_of_not_gt fun h => hn ((he i hi d hd).2 h)
    exact hp.not_ge hle
  apply le_trans _ (hN e he' hbad)
  apply mul_le_mul_of_nonneg_right _ hx
  unfold e
  rw [Finset.sum_comm (s := range N)]
  apply sum_le_sum
  intro d hd
  have eq : σ d * (∑ j ∈ J, v d j * R N (d*j)) = ∑ i ∈ range N, F i d := by
    unfold R F
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [eq,← Finset.sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

lemma two_losses (S : Finset ℕ) (u v b : ℕ → ℝ) (N : ℕ)
    (hu : (∑ d ∈ S, |u d - v d|) * log N ≤ N/20000)
    (hv : (∑ d ∈ S, |v d - N*b d|) * log N ≤ N/20000) :
    (∑ d ∈ S, |u d - N*b d|) * log N ≤ N/10000 := by
  have hh : (∑ d ∈ S, |u d - N*b d|) ≤
      (∑ d ∈ S, |u d - v d|) + ∑ d ∈ S, |v d - N*b d| := by
    rw [← Finset.sum_add_distrib]
    exact sum_le_sum fun d _ => abs_sub_le _ _ _
  linarith only [mul_le_mul_of_nonneg_right hh (log_natCast_nonneg N),hu,hv]

theorem from_counts : PeriodBound → SublistIdentity → OMA.R_oeis_a158979_R3.H1 := by
  intro density discrepancy f hf B
  obtain ⟨a, ha, hfa⟩ : ∃ a : ℕ, 0 < a ∧
      ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
       f = (fun i => a^4 + ((2*i+1)*a+1)^4)) := by
    rcases hf with h | ⟨a,ha,h⟩
    · exact ⟨1,by decide,.inl ⟨rfl,h⟩⟩
    · exact ⟨a,ha,.inr h⟩
  let R := fun N l : ℕ => ∑ i ∈ range N, if l ∣ f (N+i) then (1:ℝ) else 0
  let ρ := fun l : ℕ => ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0
  let σ := fun d : ℕ => ∏ p ∈ d.primeFactors, (-1:ℝ)^d.factorization p
  obtain ⟨v,hv,hpv⟩ := repeat_exists
  obtain ⟨b,hmodel,herror⟩ := repeated_model a R ρ σ (fun _ => rfl) (fun _ => rfl)
    (density a f ha hfa) v hv hpv
  obtain ⟨D,hD⟩ := eventually_atTop.1 herror
  obtain ⟨E,hE⟩ := eventually_atTop.1 (empirical density discrepancy a f ha hfa v hv hpv)
  obtain ⟨N,hN,hbig⟩ := hmodel (max B (max D E))
  obtain ⟨hB,hDE⟩ := max_lt_iff.mp hN
  obtain ⟨hd,he⟩ := max_lt_iff.mp hDE
  exact ⟨N,hB,combine f b N (by omega) (two_losses _ _ _ _ N (hE N he.le) (hD N hd.le)) hbig⟩

/-! ## Proof of the sublist enumeration -/

lemma signed_pascal (L : List ℕ) (D : Finset ℕ) (hL : ∀ p ∈ L, p.Prime ∧ p ∈ D)
    (d : ℕ) (hd : d ≠ 0) (hD : d.primeFactors ⊆ D) :
    (L.sublists'.map (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum =
      ∏ p ∈ D, (-1:ℝ)^d.factorization p * ((L.count p).choose (d.factorization p):ℝ) := by
  induction L generalizing d with
  | nil =>
    by_cases h : d = 1
    · simp [h]
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
    have hm : p ∈ D := hD (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd⟩)
    have hpos := hp.factorization_pos_of_dvd hd hpd
    rw [prod_eq_zero hm (by simp [Nat.choose_eq_zero_of_lt hpos])]
    simp [Ne.symm h]
  | cons p L ih =>
    obtain ⟨hp,hpD⟩ := hL p (by simp)
    have ht (q : ℕ) (hq : q ∈ L) := hL q (List.mem_cons_of_mem _ hq)
    rw [List.sublists'_cons,List.map_append,List.sum_append,ih ht d hd hD,List.map_map]
    let F := fun (l : List ℕ) (n q : ℕ) =>
      (-1:ℝ)^n.factorization q * ((l.count q).choose (n.factorization q):ℝ)
    have he : (∏ q ∈ D.erase p, F (p::L) d q) = ∏ q ∈ D.erase p, F L d q := by
      exact prod_congr rfl fun q hq => by
        unfold F; rw [List.count_cons_of_ne (Ne.symm (mem_erase.mp hq).1)]
    by_cases h : p ∣ d
    · obtain ⟨e,rfl⟩ := h
      have he0 := right_ne_zero_of_mul hd
      have heD := (Nat.primeFactors_mono (dvd_mul_left e p) hd).trans hD
      have he' : (∏ q ∈ D.erase p, F L (p*e) q) = ∏ q ∈ D.erase p, F L e q := by
        refine prod_congr rfl (fun q hq => ?_)
        have hne := (mem_erase.mp hq).1
        simp [F,Nat.factorization_mul hp.ne_zero he0,hp.factorization,hne]
      have hsum : (L.sublists'.map ((fun S : List ℕ => if S.prod = p*e then
          (-1:ℝ)^S.length else 0) ∘ List.cons p)).sum = -(∏ q ∈ D, F L e q) := by
        unfold F
        rw [← ih ht e he0 heD,List.sum_neg,List.map_map]
        refine congrArg List.sum (List.map_congr_left fun S _ => ?_)
        simp [mul_right_inj' hp.ne_zero,pow_succ]; split <;> simp
      rw [hsum]
      change (∏ q ∈ D, F L (p*e) q) + -(∏ q ∈ D, F L e q) = ∏ q ∈ D, F (p::L) (p*e) q
      rw [← mul_prod_erase D (F L (p*e)) hpD,← mul_prod_erase D (F L e) hpD,
        ← mul_prod_erase D (F (p::L) (p*e)) hpD,he,he',← sub_eq_add_neg,← sub_mul]
      congr 1
      have hpow : (p*e).factorization p = e.factorization p + 1 := by
        rw [Nat.factorization_mul hp.ne_zero he0,Finsupp.add_apply,hp.factorization_self,add_comm]
      unfold F
      rw [hpow,List.count_cons_self,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring
    · have hsum : (L.sublists'.map ((fun S : List ℕ => if S.prod = d then
          (-1:ℝ)^S.length else 0) ∘ List.cons p)).sum = 0 := by
        have hne (S : List ℕ) : p*S.prod ≠ d := fun heq => h ⟨S.prod,heq.symm⟩
        simp [Function.comp_def,hne]
      rw [hsum,add_zero]
      change (∏ q ∈ D, F L d q) = ∏ q ∈ D, F (p::L) d q
      rw [← mul_prod_erase D (F L d) hpD,← mul_prod_erase D (F (p::L) d) hpD,he]
      simp [F,Nat.factorization_eq_zero_of_not_dvd h]

lemma signed_enum (m d : ℕ) (hd : d ≠ 0) :
    (m.primeFactorsList.sublists'.map (fun S => if S.prod = d then (-1:ℝ)^S.length else 0)).sum =
      (∏ p ∈ d.primeFactors, (-1:ℝ)^d.factorization p) *
        ∏ p ∈ d.primeFactors, ((m.factorization p).choose (d.factorization p):ℝ) := by
  let D := d.primeFactors ∪ m.primeFactorsList.toFinset
  have hm (p : ℕ) (hp : p ∈ m.primeFactorsList) : p.Prime ∧ p ∈ D :=
    ⟨Nat.prime_of_mem_primeFactorsList hp,mem_union_right _ (List.mem_toFinset.mpr hp)⟩
  rw [signed_pascal _ D hm d hd subset_union_left,← prod_mul_distrib]
  simp only [Nat.primeFactorsList_count_eq]
  symm
  apply Finset.prod_subset subset_union_left
  intro p hp hpd
  have hz : d.factorization p = 0 := by
    by_contra ht
    exact hpd (Finsupp.mem_support_iff.mpr ht)
  simp [hz]

lemma v_power_sum (d : ℕ) (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (∑ j ∈ (p^n).divisors, v j) =
      ((n + d.factorization p).choose (d.factorization p) : ℝ) := by
  rw [Nat.sum_divisors_prime_pow hp]
  by_cases h : p ∈ d.primeFactors
  · have hh : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp h
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hh
    have hu (i : ℕ) : v (p^i) = ((i+k).choose k : ℝ) := by
      cases i with
      | zero => simp [hv.1]
      | succ i => rw [hpv _ _ hp, if_pos h,hk,show k.succ-1 = k by omega]
    simp_rw [hu,hk]
    exact_mod_cast Nat.sum_range_add_choose n k
  · have hz : d.factorization p = 0 := by
      by_contra ht
      exact h (Finsupp.mem_support_iff.mpr ht)
    rw [hz,sum_range_succ']
    simp [hpv p _ hp,h,hv.1]

lemma v_divisor_sum (d : ℕ) (v : ArithmeticFunction ℝ) (hv : v.IsMultiplicative)
    (hpv : ∀ p k : ℕ, p.Prime → v (p^(k+1)) = if p ∈ d.primeFactors then
      (Nat.choose (k+1+(d.factorization p-1)) (d.factorization p-1):ℝ) else 0)
    (t : ℕ) (ht : t ≠ 0) :
    (∑ j ∈ t.divisors, v j) =
      ∏ p ∈ d.primeFactors, ((t.factorization p + d.factorization p).choose (d.factorization p):ℝ) := by
  have hm := hv.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℝ))
  rw [← ArithmeticFunction.coe_mul_zeta_apply,hm.multiplicative_factorization _ ht,
    Finsupp.prod,Nat.support_factorization]
  simp_rw [ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.prod_congr_of_eq_on_inter
  · intro p hp hx
    have hz : d.factorization p = 0 := by
      by_contra h
      exact hx (Finsupp.mem_support_iff.mpr h)
    rw [v_power_sum d v hv hpv p (Nat.prime_of_mem_primeFactors hp),hz]
    simp
  · intro p hp hx
    have hz : t.factorization p = 0 := by
      by_contra h
      exact hx (Finsupp.mem_support_iff.mpr h)
    simp [hz]
  · intro p hp _
    exact v_power_sum d v hv hpv p (Nat.prime_of_mem_primeFactors hp) _

lemma finite_enumeration : SublistIdentity := by
  intro m d hm hd v hv hpv
  rw [signed_enum m d hd]
  congr 1
  by_cases h : d ∣ m
  · obtain ⟨t,rfl⟩ := h
    have ht := right_ne_zero_of_mul hm
    simp only [Nat.factorization_mul hd ht,Finsupp.add_apply]
    have hsum : (∑ j ∈ (d*t).divisors, v j * (if d*j ∣ d*t then (1:ℝ) else 0)) =
        ∑ j ∈ t.divisors, v j := by
      have hh : ((d*t).divisors.filter (fun j => d*j ∣ d*t)) = t.divisors := by
        ext j
        simp only [mem_filter, Nat.mem_divisors, hm,ht, ne_eq, not_false_eq_true,
          and_true,Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd)]
        exact ⟨fun h => h.2,fun hj => ⟨hj.trans (dvd_mul_left _ _),hj⟩⟩
      simp only [mul_ite,mul_one,mul_zero,← sum_filter,hh]
    rw [hsum,v_divisor_sum d v hv hpv t ht]
    exact prod_congr rfl fun p _ => by rw [add_comm]
  · have hn := mt (Nat.factorization_le_iff_dvd hd hm).mp h
    obtain ⟨p,hp⟩ : ∃ p, m.factorization p < d.factorization p := by
      by_contra! hle
      exact hn (fun p => hle p)
    have hpd : p ∈ d.primeFactors := Finsupp.mem_support_iff.mpr (show d.factorization p ≠ 0 by omega)
    rw [prod_eq_zero hpd (by simp [Nat.choose_eq_zero_of_lt hp])]
    symm
    exact sum_eq_zero fun j _ => by rw [if_neg (fun hj => h (dvd_of_mul_right_dvd hj)),mul_zero]

/-! ## Counting fourth roots of minus one by multiplicative order -/

lemma eighth_order {R : Type} [CommRing R] [Fintype Rˣ] [IsCyclic Rˣ]
    (hne : (-1:R) ≠ 1) (u : Rˣ) : (u:R)^4 = -1 ↔ orderOf u = 8 := by
  classical
  have hn : (-1:Rˣ) ≠ 1 := fun h => hne (by simpa using congrArg (fun w : Rˣ => (w:R)) h)
  have he : (u:R)^4 = -1 ↔ u^4 = (-1:Rˣ) := by
    constructor
    · intro h; ext; simpa using h
    · intro h; simpa using congrArg (fun w : Rˣ => (w:R)) h
  rw [he]
  have hsq : (-1:Rˣ)^2 = 1 := by ext; simp
  constructor
  · intro h
    have hu : u^4 ≠ 1 := by rw [h]; exact hn
    have hu' : u^8 = 1 := by rw [show 8 = 4*2 by decide,pow_mul,h,hsq]
    exact orderOf_eq_prime_pow (p:=2) (n:=2) hu hu'
  · intro h
    have h2 := orderOf_eq_prime hsq hn
    have hu : u^4 ≠ 1 := fun heq => by
      have hh := orderOf_dvd_iff_pow_eq_one.mpr heq
      rw [h] at hh
      norm_num at hh
    have h8 : u^8 = 1 := by rw [← h, pow_orderOf_eq_one]
    have h4 : orderOf (u^4) = 2 := orderOf_eq_prime
      (by rw [← pow_mul]; exact h8) hu
    have hcard := IsCyclic.card_orderOf_eq_totient (α := Rˣ)
      (d := 2) (by rw [← h2]; exact orderOf_dvd_card)
    have hle : (univ.filter (fun v : Rˣ => orderOf v = 2)).card ≤ 1 :=
      hcard.le.trans (by decide)
    exact card_le_one.mp hle (u^4) (mem_filter.mpr ⟨mem_univ _,h4⟩) (-1) (mem_filter.mpr ⟨mem_univ _,h2⟩)

lemma count_eighth {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    [Fintype Rˣ] [IsCyclic Rˣ] (hne : (-1:R) ≠ 1) :
    (univ.filter (fun x : R => x^4 = -1)).card =
      if 8 ∣ Fintype.card Rˣ then 4 else 0 := by
  classical
  let S := univ.filter (fun u : Rˣ => orderOf u = 8)
  have hs : S.card = (univ.filter (fun x : R => x^4 = -1)).card := by
    refine card_bij (fun u _ => (u:R)) (fun u hu => ?_) (fun u _ v _ h => Units.ext h) ?_
    · exact mem_filter.mpr ⟨mem_univ _, (eighth_order hne u).mpr (mem_filter.mp hu).2⟩
    · intro x hx
      have h := (mem_filter.mp hx).2
      have hu : IsUnit x := IsUnit.of_mul_eq_one (-(x^3)) (by
        rw [mul_neg,← pow_succ']; rw [h, neg_neg])
      exact ⟨hu.unit, mem_filter.mpr ⟨mem_univ _, (eighth_order hne hu.unit).mp
        (by rwa [hu.unit_spec])⟩,hu.unit_spec⟩
  rw [← hs]
  split
  next h => exact (IsCyclic.card_orderOf_eq_totient h).trans (by decide)
  next h =>
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun u hu => h
      (by rw [← (mem_filter.mp hu).2]; exact orderOf_dvd_card)

lemma quartic_order_count (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    [NeZero (p^k)] :
    (univ.filter (fun x : ZMod (p^k) => x^4 = -1)).card = if p%8 = 1 then 4 else 0 := by
  have hodd : p%2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have ht : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  have hne : (-1:ZMod (p^k)) ≠ 1 := by
    intro he
    have htwo : ((2:ℕ):ZMod (p^k)) = 0 := by
      push_cast; linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff 2 (p^k)).mp htwo
    have hpd : p ∣ 2 := (dvd_pow_self p hk.ne').trans hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd)
  let : IsCyclic (ZMod (p^k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  rw [count_eighth hne,ZMod.card_units_eq_totient,Nat.totient_prime_pow hp hk]
  have hc : Nat.Coprime 8 (p^(k-1)) := (ht.pow_left 3).pow_right _
  have hx : 8 ∣ p^(k-1)*(p-1) ↔ p%8 = 1 := by
    have hh := hp.two_le
    constructor
    · intro h; have := hc.dvd_of_dvd_mul_left h; omega
    · intro h; exact dvd_mul_of_dvd_right (by omega) _
  simp only [hx]

/-! ## The changes of variable in the two quartics -/

lemma linear_unit {R : Type} [CommRing R] (a b : R) (ha : IsUnit a) :
    ∃! x : R, a*x = b := by
  have hh := Ring.mul_inverse_cancel a ha
  refine ⟨Ring.inverse a*b,by dsimp; rw [← mul_assoc,hh,one_mul],?_⟩
  intro x hx
  rw [← hx,mul_left_comm,← mul_assoc,hh,one_mul]

lemma ratio_roots {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (U V : R → R) (hV : ∀ x, U x ^ 4 + V x ^ 4 = 0 → IsUnit (V x))
    (hU : ∀ z : R, z^4 = -1 → ∃! x, V x * z = U x) :
    (univ.filter (fun x => U x ^ 4 + V x ^ 4 = 0)).card =
      (univ.filter (fun z : R => z^4 = -1)).card := by
  symm
  let S := univ.filter (fun z : R => z^4 = -1)
  have he (z : R) (hz : z ∈ S) := (hU z (mem_filter.mp hz).2).exists
  choose X hX using he
  have hroot (z : R) (hz : z ∈ S) : U (X z hz)^4 + V (X z hz)^4 = 0 := by
    rw [← hX z hz,mul_pow,(mem_filter.mp hz).2]; ring
  refine Finset.card_bij X (fun z hz => mem_filter.mpr ⟨mem_univ _,hroot z hz⟩) ?_ ?_
  · intro z hz w hw h
    have hu := linear_unit _ (U (X z hz)) (hV _ (hroot z hz))
    exact hu.unique (hX z hz) (by rw [h];exact hX w hw)
  · intro x hx
    have hf := (mem_filter.mp hx).2
    have hu := hV x hf
    obtain ⟨z,hz,_⟩ := linear_unit _ (U x) hu
    have hpow : z^4 = -1 := by
      have hh := linear_unit _ (-(V x)^4) (hu.pow 4)
      refine hh.unique ?_ (by ring)
      rw [← mul_pow,hz]
      linear_combination hf
    have hs : z ∈ S := mem_filter.mpr ⟨mem_univ _,hpow⟩
    exact ⟨z,hs,(hU z hpow).unique (hX z hs) hz⟩

lemma adjacent_roots {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (h2 : IsUnit (2:R)) :
    (univ.filter (fun x : R => x^4 + (x+1)^4 = 0)).card =
      (univ.filter (fun z : R => z^4 = -1)).card := by
  apply ratio_roots (fun x => x) (fun x => x+1)
  · intro x hx
    apply IsUnit.of_mul_eq_one (-((x-1)*(x^2+1)) - (x+1)^3)
    linear_combination -hx
  · intro z hz
    have hu : IsUnit (1-z) := by
      apply IsUnit.of_mul_eq_one ((1+z+z^2+z^3)*Ring.inverse 2)
      rw [← mul_assoc, show (1-z)*(1+z+z^2+z^3) = 2 by linear_combination -hz]
      exact Ring.mul_inverse_cancel _ h2
    have he (x : R) : (x+1)*z = x ↔ (1-z)*x = z := by
      constructor <;> intro h <;> linear_combination -h
    simp_rw [he]
    exact linear_unit _ _ hu

lemma fixed_roots {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (a : R) (ha : IsUnit a) (h2 : IsUnit (2:R)) :
    (univ.filter (fun x : R => a^4 + ((2*x+1)*a+1)^4 = 0)).card =
      (univ.filter (fun z : R => z^4 = -1)).card := by
  simp_rw [add_comm (a^4)]
  apply ratio_roots (fun x => (2*x+1)*a+1) (fun _ => a) (fun _ _ => ha)
  intro z _
  have he (x : R) : a*z = (2*x+1)*a+1 ↔ (2*a)*x = a*z-a-1 := by
    constructor <;> intro h <;> linear_combination -h
  simp_rw [he]
  exact linear_unit _ _ (h2.mul ha)

lemma quartic_congr (a : ℕ) (f : ℕ → ℕ)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4))) (l i j : ℕ)
    (he : (i:ZMod l) = (j:ZMod l)) :
    l ∣ f i ↔ l ∣ f j := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  rcases hf with ⟨_,rfl⟩|rfl <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,he]

lemma inadmissible (a : ℕ) (f : ℕ → ℕ)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4))) (p : ℕ) (hp : p.Prime)
    (hbad : p=2 ∨ p ∣ a) (i : ℕ) : ¬ p ∣ f i := by
  rw [← ZMod.natCast_eq_zero_iff]
  rcases hbad with rfl|h
  · rcases hf with ⟨_,rfl⟩|rfl
    · push_cast
      generalize (i:ZMod 2) = z
      fin_cases z <;> decide
    · push_cast
      generalize (i:ZMod 2) = z
      generalize (a:ZMod 2) = b
      fin_cases z <;> fin_cases b <;> decide
  · rcases hf with ⟨rfl,_⟩|rfl
    · exact (hp.not_dvd_one h).elim
    · have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
      have : Fact p.Prime := ⟨hp⟩
      simp [h0]

lemma prime_count (a : ℕ) (f : ℕ → ℕ)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4)))
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k) [NeZero (p^k)] :
    (univ.filter (fun x : ZMod (p^k) => p^k ∣ f x.val)).card =
      if p%8=1 ∧ ¬ p ∣ a then 4 else 0 := by
  by_cases hb : p = 2 ∨ p ∣ a
  · have hh : ¬ (p%8=1 ∧ ¬ p ∣ a) := by
      rintro ⟨h1,h2⟩
      rcases hb with rfl|h
      · norm_num at h1
      · exact h2 h
    rw [if_neg hh,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact inadmissible a f hf p hp hb x.val ((dvd_pow_self p hk.ne').trans (mem_filter.mp hx).2)
  push Not at hb
  obtain ⟨hp2,hpa⟩ := hb
  have ht := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2))
  have h2 : IsUnit (2:ZMod (p^k)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p^k)).mpr (ht.pow_right k)
  have ha := (ZMod.isUnit_iff_coprime a (p^k)).mpr
    ((hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right k)
  simp only [hpa,not_false_eq_true,and_true]
  apply Eq.trans _ (quartic_order_count p k hp hp2 hk)
  rcases hf with ⟨_,rfl⟩|rfl
  · refine Eq.trans ?_ (adjacent_roots h2)
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
  · refine Eq.trans ?_ (fixed_roots _ ha h2)
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]

/-! ## Multiplication of root counts and the interval error -/

lemma combine_roots (a : ℕ) (f : ℕ → ℕ)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4)))
    (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    (univ.filter (fun x : ZMod (m*n) => m*n ∣ f x.val)).card =
      (univ.filter (fun x : ZMod m => m ∣ f x.val)).card *
      (univ.filter (fun x : ZMod n => n ∣ f x.val)).card := by
  rw [← card_product]
  apply Finset.card_equiv (ZMod.chineseRemainder h).toEquiv
  intro x
  have he : ZMod.chineseRemainder h x = ((x.val:ZMod m),(x.val:ZMod n)) := by
    conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
    rfl
  have he' : (ZMod.chineseRemainder h).toEquiv x = ((x.val:ZMod m),(x.val:ZMod n)) := he
  simp only [mem_filter,mem_univ,true_and,mem_product,he']
  have hm := quartic_congr a f hf m _ x.val (ZMod.natCast_zmod_val (x.val:ZMod m))
  have hn := quartic_congr a f hf n _ x.val (ZMod.natCast_zmod_val (x.val:ZMod n))
  rw [hm, hn]
  exact ⟨fun hmn => ⟨dvd_of_mul_right_dvd hmn,dvd_of_mul_left_dvd hmn⟩,
    fun hmn => h.mul_dvd_of_dvd_of_dvd hmn.1 hmn.2⟩

lemma all_roots (a : ℕ) (f : ℕ → ℕ)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4)))
    (l : ℕ) [hl : NeZero l] :
    (univ.filter (fun x : ZMod l => l ∣ f x.val)).card =
      ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then 4 else 0 := by
  revert hl
  induction l using Nat.recOnPosPrimePosCoprime with
  | zero => intro hz; exact (hz.out rfl).elim
  | one => intro hz; simp
  | prime_pow p n hp hn =>
    intro hz
    rw [prime_count a f hf p n hp hn,Nat.primeFactors_pow p hn.ne',hp.primeFactors,prod_singleton]
  | coprime m n hm hn h ih1 ih2 =>
    intro hz
    have hm' : m ≠ 0 := by omega
    have hn' : n ≠ 0 := by omega
    have : NeZero m := ⟨hm'⟩
    have : NeZero n := ⟨hn'⟩
    rw [combine_roots a f hf m n h,ih1,ih2,Nat.primeFactors_mul hm' hn',prod_union h.disjoint_primeFactors]

lemma full_period (a : ℕ) (f : ℕ → ℕ)
    (hf : ((a = 1 ∧ f = (fun i => i^4 + (i+1)^4)) ∨
      f = (fun i => a^4 + ((2*i+1)*a+1)^4)))
    (l : ℕ) [NeZero l] (K : ℕ) :
    (∑ i ∈ range l, if l ∣ f (K+i) then (1:ℝ) else 0) =
      ∏ p ∈ l.primeFactors, if p%8=1 ∧ ¬ p ∣ a then (4:ℝ) else 0 := by
  have he : ((range l).filter (fun i => l ∣ f (K+i))).card =
      (univ.filter (fun x : ZMod l => l ∣ f x.val)).card := by
    refine card_bij (fun i _ => (K:ZMod l)+i) ?_ ?_ ?_
    · intro i hi
      have hh := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact (quartic_congr a f hf l _ (K+i) (by rw [ZMod.natCast_zmod_val,Nat.cast_add])).mpr hh
    · intro i hi j hj hh
      have h := congrArg ZMod.val (add_left_cancel hh)
      rw [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] at h
      exact h
    · intro x hx
      let i := (x-(K:ZMod l)).val
      have hh : (K:ZMod l)+i = x := by unfold i; rw [ZMod.natCast_zmod_val,add_sub_cancel]
      refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩,hh⟩
      exact (quartic_congr a f hf l (K+i) x.val
        (by rw [Nat.cast_add,hh,ZMod.natCast_zmod_val])).mpr (mem_filter.mp hx).2
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,he,all_roots a f hf]
  rw [Nat.cast_prod]
  refine prod_congr rfl fun p _ => ?_
  split <;> norm_num

lemma interval_error (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (l : ℕ) (hl : 0 < l) (ρ : ℝ)
    (h : ∀ K : ℕ, (∑ i ∈ range l, u (K+i)) = ρ) (N : ℕ) :
    |(∑ i ∈ range N, u (N+i)) - N*(ρ/l)| ≤ ρ := by
  have hρ : 0 ≤ ρ := (h 0).symm ▸ sum_nonneg (fun _ _ => hu _)
  have he (k : ℕ) : (∑ i ∈ range (l*k), u (N+i)) = k * ρ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      simp_rw [← Nat.add_assoc]
      rw [h]
  let r := N%l
  let k := N/l
  have hN : l*k + r = N := Nat.div_add_mod N l
  let a := ∑ i ∈ range r, u (N+l*k+i)
  have ha : 0 ≤ a := sum_nonneg fun _ _ => hu _
  have hb : a ≤ ρ := (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.mod_lt N hl).le) (fun _ _ _ => hu _)).trans_eq (h (N+l*k))
  have hs : (∑ i ∈ range N, u (N+i)) = k*ρ+a := by
    conv_lhs => arg 1; rw [← hN]
    rw [sum_range_add,he]
    simp_rw [← Nat.add_assoc]
    rfl
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hr' : (r:ℝ) ≤ l := by exact_mod_cast (Nat.mod_lt N hl).le
  have hN' : (l:ℝ)*k+r = N := by exact_mod_cast hN
  have hf : (N:ℝ)*(ρ/l) = k*ρ + r*(ρ/l) := by rw [← hN']; field_simp
  have hu' : (r:ℝ)*(ρ/l) ≤ ρ := by
    rw [← mul_div_assoc,div_le_iff₀ hl']
    nlinarith
  have hv : 0 ≤ (r:ℝ)*(ρ/l) := by positivity
  rw [hs,hf,abs_le]; constructor <;> linarith

lemma root_estimate : PeriodBound := by
  intro a f ha hf ρ N l hl
  have : NeZero l := ⟨hl⟩
  exact interval_error (fun i => if l ∣ f i then (1:ℝ) else 0)
    (fun _ => by split <;> norm_num) l (Nat.pos_of_ne_zero hl) (ρ l)
    (full_period a f hf l) N

theorem short_mean : OMA.R_oeis_a158979_R3.H1 :=
  from_counts root_estimate finite_enumeration

end OMA.A158979Short

theorem OMA.solution : OMA.R_oeis_a158979_R3.H1 :=
  OMA.A158979Short.short_mean
