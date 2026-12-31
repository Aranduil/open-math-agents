import OMAStatements.S_oeis_a212490_c2

-- Reduction oeis-a212490-c2.R1 of A212490: Least number m > 1 such that A000203(x)*x = m has exactly n solutions.
-- Credit: @minimumnz

/-
The exact inverse problem for F(x)=x sigma(x).

1. SigmaLifts.eight_solutions gives all eight preimages of
   177556248389044339284600895827534151680. This improves the upper
   bound for a(8) listed by Corneth at https://oeis.org/A212490.
   It makes no assertion of minimality.
2. SigmaLifts.supported proves the conjectured inequality for 1 ≤ n ≤ 21.
   For any n it also suffices that n+6 ≤ 3E, where E counts even perfect
   numbers among the first n. No assertion of infinitude is needed.
3. SigmaLifts.count_lift turns a seed J into an affine series of exact
   multiplicities. Given suitable Mersenne exponents S, count solutions of
       2F(x) = J times the product over S of 2^p (2^p - 1).
   The count is beta + alpha times |S|. Here beta counts all preimages
   under 2F and alpha counts odd preimages under F. Three seeds found
   by intersecting primitive odd collisions have (alpha,beta) equal to
   (3,4), (3,5), (3,6). They work for all Mersenne exponents at least 13.
4. SigmaLifts.certificate is a verified inverse sieve on prime powers.
   SigmaLifts.odd_floor supplies just the elementary lower bound 10^8
   for odd perfects needed here. This is far weaker than published bounds.
5. H1 and H2 isolate the remaining sparse prefixes. In H1 too few usable
   exponents exist even globally. In H2 they exist but the uniform estimate
   with the largest seed is too expensive, even looking beyond the prefix.

The question is due to Daniel Suteu. See https://oeis.org/A212490/internal
for his six, seven and nine solution witnesses used below. The small
seed 196560 also explains @Loungeless's observation in LTS note 3096241
on the original root. The elementary perfect-number and product lemmas
below are credited to @csjune. The inverse sieve, affine count, new seeds,
eight-solution example, odd-perfect check and prefix arguments are supplied
here. See LTS notes 3401398, 3401507, 3401694 and 3401783 on the corrected
root for discovery and intermediate constructions.
-/

namespace SigmaLifts
open Finset
open scoped ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- The following elementary helpers are from @csjune's first reduction
-- of the older, unguarded problem, oeis-a212490.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L24-L26 (via LTS Wiki)
lemma sigma_one_eq_sum_divisors (n : ℕ) :
    ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L28-L40 (via LTS Wiki)
lemma sigma_one_two_pow (k : ℕ) :
    ArithmeticFunction.sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
  have hsum : ∀ t : ℕ, ∑ j ∈ Finset.range (t + 1), 2 ^ (j * 1) = 2 ^ (t + 1) - 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, mul_one]
      have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
      omega
  exact hsum k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L42-L45 (via LTS Wiki)
lemma sigma_one_prime {p : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
  simpa [Finset.sum_range_succ, add_comm] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L47-L59 (via LTS Wiki)
lemma two_pow_odd_split {n : ℕ} (hn : 0 < n) :
    ∃ k u : ℕ, n = 2 ^ k * u ∧ Odd u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · obtain ⟨m, hm⟩ := he
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      obtain ⟨k, u, hmu, hu⟩ := ih m hm_lt hm_pos
      refine ⟨k + 1, u, ?_, hu⟩
      rw [hm, hmu, pow_succ]
      ring
    · exact ⟨0, n, by simp, Nat.not_even_iff_odd.mp he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L80-L174 (via LTS Wiki)
lemma even_perfect_euler {n : ℕ} (he : Even n) (hp : Nat.Perfect n) :
    ∃ q : ℕ, 2 ≤ q ∧ Nat.Prime (2 ^ q - 1) ∧ n = 2 ^ (q - 1) * (2 ^ q - 1) := by
  have hn_pos : 0 < n := hp.2
  obtain ⟨k, u, hnu, hu_odd⟩ := two_pow_odd_split hn_pos
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    rw [hk, pow_zero, one_mul] at hnu
    rw [hnu] at he
    exact (Nat.not_even_iff_odd.mpr hu_odd) he
  have hsig : ArithmeticFunction.sigma 1 n = 2 * n := by
    rw [sigma_one_eq_sum_divisors]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hp
  have hcop_2u : Nat.Coprime (2 ^ k) u := by
    have h2u : ¬ 2 ∣ u := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr h)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2u).pow_left k
  have hsig_mul : ArithmeticFunction.sigma 1 n =
      (2 ^ (k + 1) - 1) * ArithmeticFunction.sigma 1 u := by
    rw [hnu, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_2u, sigma_one_two_pow]
  have heq : (2 ^ (k + 1) - 1) * ArithmeticFunction.sigma 1 u = 2 ^ (k + 1) * u := by
    rw [← hsig_mul, hsig, hnu, pow_succ]
    ring
  have hcop_m : Nat.Coprime (2 ^ (k + 1) - 1) (2 ^ (k + 1)) := by
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := (Nat.sub_add_cancel h1).symm
    rw [h2]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hm_dvd_u : (2 ^ (k + 1) - 1) ∣ u := by
    have hdvd : (2 ^ (k + 1) - 1) ∣ 2 ^ (k + 1) * u := ⟨ArithmeticFunction.sigma 1 u, heq.symm⟩
    exact hcop_m.dvd_of_dvd_mul_left hdvd
  obtain ⟨d, hd⟩ := hm_dvd_u
  have hm_ge3 : 3 ≤ 2 ^ (k + 1) - 1 := by
    have h4 : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    rw [h0, mul_zero] at hd
    rw [hd, mul_zero] at hnu
    omega
  have hsig_u : ArithmeticFunction.sigma 1 u = u + d := by
    have h1 : (2 ^ (k + 1) - 1) * ArithmeticFunction.sigma 1 u =
        (2 ^ (k + 1) - 1) * (2 ^ (k + 1) * d) := by
      rw [heq, hd]
      ring
    have h2 : ArithmeticFunction.sigma 1 u = 2 ^ (k + 1) * d :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 ^ (k + 1) - 1) h1
    have h3 : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [h2, h3, add_mul, one_mul, ← hd]
  have hd_eq1 : d = 1 := by
    by_contra hdne1
    have hd_gt1 : 1 < d := by omega
    have hu_gt_d : d < u := by
      rw [hd]
      nlinarith
    have hu_pos : 0 < u := by omega
    have hsub : ({1, d, u} : Finset ℕ) ⊆ u.divisors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Nat.mem_divisors]
      rcases hr with rfl | rfl | rfl
      · exact ⟨one_dvd u, by omega⟩
      · exact ⟨⟨2 ^ (k + 1) - 1, by rw [hd]; ring⟩, by omega⟩
      · exact ⟨dvd_refl _, by omega⟩
    have hsum_le : ∑ r ∈ ({1, d, u} : Finset ℕ), r ≤ ∑ r ∈ u.divisors, r :=
      Finset.sum_le_sum_of_subset hsub
    have hsum3 : ∑ r ∈ ({1, d, u} : Finset ℕ), r = 1 + d + u := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      ring
    rw [← sigma_one_eq_sum_divisors, hsig_u] at hsum_le
    omega
  have hu_eq : u = 2 ^ (k + 1) - 1 := by rw [hd, hd_eq1, mul_one]
  have hu_prime : Nat.Prime u := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun r hr1 hru hr_dvd => ?_⟩
    have hu_pos : 0 < u := by omega
    have hsub : ({1, r, u} : Finset ℕ) ⊆ u.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd u, by omega⟩
      · exact ⟨hr_dvd, by omega⟩
      · exact ⟨dvd_refl _, by omega⟩
    have hsum_le : ∑ x ∈ ({1, r, u} : Finset ℕ), x ≤ ∑ x ∈ u.divisors, x :=
      Finset.sum_le_sum_of_subset hsub
    have hsum3 : ∑ x ∈ ({1, r, u} : Finset ℕ), x = 1 + r + u := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      ring
    rw [← sigma_one_eq_sum_divisors, hsig_u, hd_eq1] at hsum_le
    omega
  refine ⟨k + 1, by omega, hu_eq ▸ hu_prime, ?_⟩
  rw [hnu, hu_eq, Nat.add_sub_cancel]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L176-L182 (via LTS Wiki)
lemma coprime_prod_of_distinct_primes {ι : Type} (s : Finset ι) (M : ι → ℕ)
    (hprime : ∀ i ∈ s, Nat.Prime (M i))
    (hinj : Set.InjOn M (s : Set ι)) :
    (s : Set ι).Pairwise (Function.onFun Nat.Coprime M) := by
  intro i hi j hj hij
  have hne : M i ≠ M j := fun h => hij (hinj hi hj h)
  exact (Nat.coprime_primes (hprime i hi) (hprime j hj)).mpr hne

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L184-L201 (via LTS Wiki)
lemma prod_dvd_of_prime_dvd {ι : Type} [DecidableEq ι] (S : Finset ι) (M : ι → ℕ)
    (y : ℕ) (hprime : ∀ i ∈ S, Nat.Prime (M i))
    (hinj : Set.InjOn M (S : Set ι)) (hdvd : ∀ i ∈ S, M i ∣ y) :
    (∏ i ∈ S, M i) ∣ y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha]
    have hprime' : ∀ i ∈ S', Nat.Prime (M i) := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinj' : Set.InjOn M (S' : Set ι) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a S'))
    have hS'dvd : (∏ i ∈ S', M i) ∣ y := ih hprime' hinj' (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have ha_dvd : M a ∣ y := hdvd a (Finset.mem_insert_self a S')
    have hcop : Nat.Coprime (M a) (∏ i ∈ S', M i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hne : M a ≠ M i := fun h => ha (hinj (Finset.mem_insert_self a S') (Finset.mem_insert_of_mem hi) h ▸ hi)
      exact (Nat.coprime_primes (hprime a (Finset.mem_insert_self a S')) (hprime' i hi)).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hS'dvd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a212490.R1.lean#L203-L242 (via LTS Wiki)
lemma dvd_prod_distinct_primes_eq {ι : Type} [DecidableEq ι] (I : Finset ι) (M : ι → ℕ)
    {y : ℕ} (hy_pos : 0 < y) (hprime : ∀ i ∈ I, Nat.Prime (M i))
    (hinj : Set.InjOn M (I : Set ι)) (hdvd : y ∣ ∏ i ∈ I, M i) :
    ∃ S : Finset ι, S ⊆ I ∧ y = ∏ i ∈ S, M i := by
  let S : Finset ι := I.filter (fun i => M i ∣ y)
  have hS_sub : S ⊆ I := Finset.filter_subset _ I
  have hS_dvd : (∏ i ∈ S, M i) ∣ y :=
    prod_dvd_of_prime_dvd S M y (fun i hi => hprime i (hS_sub hi))
      (hinj.mono (Finset.coe_subset.mpr hS_sub)) (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨r, hr⟩ := hS_dvd
  have hr_eq1 : r = 1 := by
    by_contra hrne1
    have hr_pos : 0 < r := by
      by_contra hr0
      have h0 : r = 0 := by omega
      rw [h0, mul_zero] at hr
      omega
    obtain ⟨p, hp_prime, hp_dvd_r⟩ := Nat.exists_prime_and_dvd hrne1
    have hp_dvd_y : p ∣ y := by rw [hr]; exact dvd_mul_of_dvd_right hp_dvd_r _
    have hp_dvd_prod : p ∣ ∏ i ∈ I, M i := hp_dvd_y.trans hdvd
    obtain ⟨k, hkI, hpk⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hp_dvd_prod
    have hp_eq : p = M k := ((Nat.prime_dvd_prime_iff_eq hp_prime (hprime k hkI)).mp hpk)
    subst hp_eq
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkI, hp_dvd_y⟩
    have hprod_S : ∏ i ∈ S, M i = M k * ∏ i ∈ S.erase k, M i := (Finset.mul_prod_erase S M hkS).symm
    have hsq_dvd_y : M k * M k ∣ y := by
      rw [hr, hprod_S]
      obtain ⟨t, ht⟩ := hp_dvd_r
      rw [ht]
      exact ⟨(∏ i ∈ S.erase k, M i) * t, by ring⟩
    have hsq_dvd_prod : M k * M k ∣ ∏ i ∈ I, M i := hsq_dvd_y.trans hdvd
    rw [← Finset.mul_prod_erase I M hkI] at hsq_dvd_prod
    have hMk_dvd_rest : M k ∣ ∏ i ∈ I.erase k, M i :=
      (mul_dvd_mul_iff_left (hprime k hkI).ne_zero).mp hsq_dvd_prod
    obtain ⟨j, hj_er, hkj⟩ := (Prime.dvd_finsetProd_iff (hprime k hkI).prime _).mp hMk_dvd_rest
    have hj_ne : j ≠ k := (Finset.mem_erase.mp hj_er).1
    have hjI : j ∈ I := (Finset.mem_erase.mp hj_er).2
    have hMk_eq_Mj : M k = M j := (Nat.prime_dvd_prime_iff_eq (hprime k hkI) (hprime j hjI)).mp hkj
    exact hj_ne (hinj hjI hkI hMk_eq_Mj.symm)
  exact ⟨S, hS_sub, by rw [hr, hr_eq1, mul_one]⟩

lemma inject : Function.Injective (fun p : ℕ => 2^p-1 : ℕ → ℕ) := by
  intro p q h
  have ep := Nat.one_le_pow p 2 (by decide)
  have eq := Nat.one_le_pow q 2 (by decide)
  apply Nat.pow_right_injective (by decide : (1:ℕ)<2)
  change (2:ℕ)^p=2^q
  dsimp at h
  omega

lemma exponent_dvd {p q : ℕ} (h : 2^p-1 ∣ 2^q-1) : p ∣ q := by
  have he := Nat.gcd_eq_left h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at he
  exact Nat.gcd_eq_left_iff_dvd.mp (inject he)

lemma power_odd {p : ℕ} (hp : 0 < p) : Odd (2^p-1 : ℕ) := by
  obtain ⟨k,hk⟩ := (dvd_pow_self 2 hp.ne')
  have := Nat.one_le_pow p 2 (by decide)
  exact ⟨k-1,by omega⟩

/-- A second distinct exponent makes the product larger than the sum,
even allowing e units of slack. -/
lemma exponent_gap (S : Finset ℕ) {e : ℕ}
    (hp : ∀ p ∈ S, (e < p ∨ (5 ≤ p ∧ e < 2*p)) ∧ (3 ≤ p ∨ e = 0) ∧ 2 ≤ p) (hs : 2 ≤ S.card) :
    (∑ p ∈ S, p) + e < ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hs
    rw [sum_insert ha,prod_insert ha]
    obtain ⟨ea,za,pa⟩ := hp a (mem_insert_self a S)
    have hS := fun p (u : p ∈ S) => hp p (mem_insert_of_mem u)
    by_cases h : 2 ≤ S.card
    · have q := ih hS h
      have pos : 2 ≤ ∑ p ∈ S, p := by
        obtain ⟨p,mp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact (hS p mp).2.2.trans (single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) mp)
      nlinarith [(show 2 ≤ ∏ p ∈ S,p by omega)]
    · obtain ⟨b,rfl⟩ := card_eq_one.mp (by omega : S.card=1)
      obtain ⟨eb,zb,pb⟩ := hS b (mem_singleton_self _)
      simp only [sum_singleton,prod_singleton]
      have ne : a ≠ b := by simpa using ha
      by_cases z : e=0
      · rcases lt_or_gt_of_ne ne with ab|ab <;> nlinarith
      · have a3 := za.resolve_right z
        have b3 := zb.resolve_right z
        rcases ea with ea|⟨a5,ea⟩
        · nlinarith
        rcases eb with eb|⟨b5,eb⟩ <;> nlinarith

lemma unique_gap (S : Finset ℕ) {q e J : ℕ} (pq : 0 < q)
    (hp : ∀ p ∈ S, p.Prime ∧ (e < p ∨ (5 ≤ p ∧ e < 2*p ∧ ¬ (2^p+1) ∣ J)) ∧
      (3 ≤ p ∨ e=0))
    (lo : ∀ p ∈ S, 2^p-1 ∣ 2^q-1)
    (hi : q ≤ (∑ p ∈ S, p) + e) : S = ∅ ∨ S = {q} ∨
      ∃ p, S = {p} ∧ q=p+p ∧ ¬ (2^p+1) ∣ J := by
  have div := fun p (h : p ∈ S) => exponent_dvd (lo p h)
  have all : (∏ p ∈ S, p) ∣ q :=
    prod_dvd_of_prime_dvd S id q (fun p h => (hp p h).1)
      (Function.injective_id.injOn) div
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact Or.inl rfl
  have card : S.card = 1 := by
    have h1 := card_pos.mpr hne
    by_contra fail
    have gap := exponent_gap S (e:=e)
      (fun p h => ⟨(hp p h).2.1.imp_right (fun g => ⟨g.1,g.2.1⟩),
        (hp p h).2.2,(hp p h).1.two_le⟩) (by omega)
    exact (not_lt.mpr ((Nat.le_of_dvd pq all).trans hi)) gap
  obtain ⟨p,rfl⟩ := card_eq_one.mp card
  have m := mem_singleton_self p
  have d := div p m
  have ep := (hp p m).2.1
  rw [sum_singleton] at hi
  right
  obtain ⟨a,ha⟩ := d
  rcases a with _|_|a
  · simp [ha] at pq
  · exact Or.inl (by simp [ha])
  · rcases ep with ep|⟨_,ep,ex⟩
    · nlinarith
    right
    have k : a=0 := by
      by_contra bad
      nlinarith [show 1 ≤ a by omega]
    exact ⟨p,rfl,by rw [ha,k];ring,ex⟩

lemma max_twos {J q A e : ℕ} (no : ¬ 2^(e+1) ∣ J)
    (dv : 2^q ∣ J*2^A) : q ≤ A+e := by
  by_contra! bad
  have b := (pow_dvd_pow 2 (by omega : e+1+A ≤ q)).trans dv
  rw [pow_add] at b
  exact no ((Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 2^A)) b)

lemma ctwo {d : ℕ} (hd : Odd d) : Nat.Coprime 2 d :=
  Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun u => (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr u))

lemma prod_sigma (S : Finset ℕ)
    (hp : ∀ p ∈ S, (2^p-1).Prime) :
    σ 1 (∏ p ∈ S, (2^p-1)) = 2^(∑ p ∈ S,p) := by
  have h := coprime_prod_of_distinct_primes S (fun p => 2^p-1) hp inject.injOn
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod _ S h,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro p hm
  exact (sigma_one_prime (hp p hm)).trans (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)))

lemma prod_p (S : Finset ℕ) (hp : ∀ p ∈ S, (2^p-1).Prime) :
    0 < ∏ p ∈ S, (2^p-1) := prod_pos fun i hi => (hp i hi).pos

lemma prod_cop (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    Nat.Coprime 2 (∏ p ∈ S, (2^p-1)) :=
  Nat.Coprime.prod_right fun p h => ctwo (power_odd (hp p h).pos)

/-- At a remaining set T, the missing exponents must divide the exponent
of the geometric sum. They cannot fit in the available power of two
unless T is a singleton. The extra factor 2^p+1 rules out a possible
doubled exponent when p ≤ e < 2p. -/
lemma last_step {J d a e : ℕ} (T : Finset ℕ)
    (no : ¬ 2^(e+1) ∣ J)
    (hp : ∀ p ∈ T, p.Prime ∧ (e < p ∨ (5 ≤ p ∧ e < 2*p ∧ ¬ (2^p+1) ∣ J)) ∧
      (3 ≤ p ∨ e=0))
    (cp : ∀ p ∈ T, Nat.Coprime (2^p-1) (σ 1 d*d))
    (eq : 2^(a+1)*((2^(a+1)-1)*(σ 1 d*d)) =
           J*2^(∑ p ∈ T,p)*(∏ p ∈ T,(2^p-1))) :
    T = ∅ ∨ (T = {a+1} ∧ σ 1 d*d=J) := by
  have h0 : 2^(a+1) ∣ J*2^(∑ p ∈ T,p)*(∏ p ∈ T,(2^p-1)) :=
    ⟨_,eq.symm⟩
  have h1 := ((prod_cop T (fun p h => (hp p h).1)).pow_left (a+1)).dvd_of_dvd_mul_right h0
  have hi := max_twos no h1
  have lo : ∀ p ∈ T, 2^p-1 ∣ 2^(a+1)-1 := by
    intro p h
    have u := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => 2^i-1) h)
      (J*2^(∑ p ∈ T,p))
    rw [← eq] at u
    exact (cp p h).dvd_of_dvd_mul_right
      (((ctwo (power_odd (hp p h).1.pos)).symm.pow_right _).dvd_of_dvd_mul_left u)
  rcases unique_gap T (by omega : 0 < a+1) hp lo hi with ht|ht
  · exact Or.inl ht
  rcases ht with ht|⟨p,ht,eqp,nd⟩
  · refine Or.inr ⟨ht,?_⟩
    rw [ht,sum_singleton,prod_singleton] at eq
    have hm : 0 < 2^(a+1)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(a+1)*(2^(a+1)-1))
    rw [mul_assoc,eq];ring
  · have pp : 0 < p := by omega
    have pm : 0 < 2^p-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) pp.ne')
    have form : 2^(p+p)-1=(2^p+1)*(2^p-1) := by
      rw [pow_add]
      have h := Nat.one_le_pow p 2 (by decide)
      generalize 2^p = z at *
      obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h
      rw [hw,Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring
    rw [ht,sum_singleton,prod_singleton,eqp,form,pow_add] at eq
    exfalso
    apply nd
    refine ⟨2^p*(σ 1 d*d),?_⟩
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^p*(2^p-1))
    rw [←mul_assoc J,←eq]
    ring

lemma attach_factors {x : ℕ} (S : Finset ℕ)
    (hM : ∀ p ∈ S, (2^p-1).Prime)
    (cp : ∀ p ∈ S, Nat.Coprime (2^p-1) x) :
    σ 1 (x*(∏ p ∈ S, (2^p-1))) * (x*(∏ p ∈ S, (2^p-1))) =
    σ 1 x*x * 2^(∑ p ∈ S,p) * ∏ p ∈ S, (2^p-1) := by
  have c : Nat.Coprime x (∏ p ∈ S, (2^p-1)) := (Nat.Coprime.prod_left cp).symm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c,prod_sigma _ hM]
  ring

lemma dyadic {d : ℕ} (hd : Odd d) (a : ℕ) :
    2 * (σ 1 (2^a*d)*(2^a*d)) = 2^(a+1)*((2^(a+1)-1)*(σ 1 d*d)) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((ctwo hd).pow_left a), sigma_one_two_pow]
  ring

lemma peel_core {J x : ℕ} (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hM : ∀ p ∈ S, (2^p-1).Prime)
    (cj : ∀ p ∈ S, Nat.Coprime (2^p-1) J)
    (px : 0 < x) (eq : 2 * (σ 1 x*x) = J*2^(∑ p ∈ S,p)*(∏ p ∈ S, (2^p-1))) :
    ∃ (a d : ℕ) (U : Finset ℕ), d ∣ J ∧ Odd d ∧ U ⊆ S ∧
      x=2^a*d*(∏ p ∈ U,(2^p-1)) ∧
      2 * (σ 1 (2^a*d)*(2^a*d)) =
        J*2^(∑ p ∈ S \ U,p)*(∏ p ∈ S \ U,(2^p-1)) := by
  obtain ⟨a,u,eu,ou⟩ := two_pow_odd_split px
  have dv : u ∣ J*2^(∑ p ∈ S,p)*(∏ p ∈ S, (2^p-1)) := by
    rw [←eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨_,eu.trans (mul_comm _ _)⟩ _) _
  rw [mul_comm J,mul_assoc] at dv
  have rem := ((ctwo ou).symm.pow_right _).dvd_of_dvd_mul_left dv
  obtain ⟨d,v,dj,vs,uv⟩ := exists_dvd_and_dvd_of_dvd_mul rem
  have od : Odd d := Nat.not_even_iff_odd.mp (fun he =>
    Nat.not_even_iff_odd.mpr ou (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans ⟨_,uv⟩)))
  have pv : 0 < v := by
    have h : 0 < u := Nat.pos_of_mul_pos_left (eu ▸ px : 0 < 2^a*u)
    rw [uv] at h
    exact Nat.pos_of_mul_pos_left h
  obtain ⟨U,us,vu⟩ := dvd_prod_distinct_primes_eq S (fun p => 2^p-1) pv hM inject.injOn vs
  have ex : x=2^a*d*(∏ p ∈ U,(2^p-1)) := by rw [eu,uv,vu,mul_assoc]
  refine ⟨a,d,U,dj,od,us,ex,?_⟩
  have mx : ∀ p ∈ U, (2^p-1).Prime := fun p h => hM p (us h)
  have cp : ∀ p ∈ U, Nat.Coprime (2^p-1) (2^a*d) := by
    intro p h
    exact ((ctwo (power_odd (hp p (us h)).pos)).symm.pow_right a).mul_right
      ((cj p (us h)).of_dvd_right dj)
  have shift (w : ℕ) :
      w*2^(∑ p ∈ S,p)*(∏ p ∈ S, (2^p-1)) =
      w*2^(∑ p ∈ S \ U,p)*(∏ p ∈ S \ U,(2^p-1))*
        (2^(∑ p ∈ U,p)*(∏ p ∈ U,(2^p-1))) := by
    rw [← sum_sdiff (f:=fun p => p) us,← prod_sdiff (f:=fun p => 2^p-1) us,pow_add]
    ring
  rw [ex,attach_factors U mx cp,shift] at eq
  have pp := prod_p U mx
  apply Nat.eq_of_mul_eq_mul_right
    (by positivity : 0 < 2^(∑ p ∈ U,p)*(∏ p ∈ U,(2^p-1)))
  rw [← eq];ring

lemma sigma_divides {J d : ℕ} (h : σ 1 d*d=J) : d ∣ J :=
  h ▸ dvd_mul_left _ _

lemma classify {J e : ℕ} (S : Finset ℕ)
    (pj : 0 < J) (no : ¬ 2^(e+1) ∣ J)
    (hp : ∀ p ∈ S, p.Prime ∧ (e < p ∨ (5 ≤ p ∧ e < 2*p ∧ ¬ (2^p+1) ∣ J)) ∧
      (3 ≤ p ∨ e=0))
    (hM : ∀ p ∈ S, (2^p-1).Prime)
    (cj : ∀ p ∈ S, Nat.Coprime (2^p-1) J)
    (clean : ∀ p ∈ S, ∀ d, d ∣ J → Odd d → Nat.Coprime (2^p-1) (σ 1 d))
    (x : ℕ) :
    2*(σ 1 x*x) = J*2^(∑ p ∈ S,p)*(∏ p ∈ S,(2^p-1)) ↔
      (∃ z, 2*(σ 1 z*z)=J ∧ x=z*(∏ p ∈ S,(2^p-1))) ∨
      (∃ p ∈ S, ∃ d, (Odd d ∧ σ 1 d*d=J) ∧
        x=2^(p-1)*d*(∏ i ∈ S.erase p,(2^i-1))) := by
  constructor
  · intro he
    have px : 0 < x := by
      have u := prod_p S hM
      have h : 0 < 2*(σ 1 x*x) := he.symm ▸ (by positivity : 0 < J*2^(∑ p ∈ S,p)*(∏ p ∈ S,(2^p-1)))
      exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h)
    obtain ⟨a,d,U,dj,od,us,ex,rest⟩ :=
      peel_core S (fun p h => (hp p h).1) hM cj px he
    rw [dyadic od] at rest
    have cp (p : ℕ) (h : p ∈ S \ U) :=
      let k := (mem_sdiff.mp h).1
      (clean p k d dj od).mul_right ((cj p k).of_dvd_right dj)
    have diff : S \ (S \ U) = U := by
      ext t
      simp only [mem_sdiff]
      exact ⟨fun ⟨h,g⟩ => by_contradiction fun nh => g ⟨h,nh⟩,
        fun k => ⟨us k,fun r => r.2 k⟩⟩
    rcases last_step (S \ U) no (fun p h => hp p (mem_sdiff.mp h).1) cp rest with ht|⟨ht,ed⟩
    · rw [ht,sdiff_empty] at diff
      refine Or.inl ⟨2^a*d,?_,by rw [diff,ex]⟩
      rw [dyadic od,rest,ht]
      simp
    · have hs := (mem_sdiff.mp (ht.symm ▸ mem_singleton_self (a+1) : a+1 ∈ S \ U)).1
      rw [ht,sdiff_singleton_eq_erase] at diff
      exact Or.inr ⟨a+1,hs,d,⟨od,ed⟩,by rw [diff,ex,Nat.add_sub_cancel]⟩
  · rintro (⟨z,hz,rfl⟩|⟨p,h,d,⟨od,ed⟩,rfl⟩)
    · have zj : z ∣ J := by rw [← hz]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      rw [attach_factors S hM (fun p k => (cj p k).of_dvd_right zj),← hz]
      ring
    · have cp (i : ℕ) (k : i ∈ S.erase p) :=
        let j := (mem_erase.mp k).2
        ((ctwo (power_odd (hp i j).1.pos)).symm.pow_right (p-1)).mul_right
          ((cj i j).of_dvd_right (sigma_divides ed))
      rw [attach_factors (S.erase p) (fun i k => hM i (mem_erase.mp k).2) cp,
          ← mul_assoc,← mul_assoc,dyadic od,Nat.sub_add_cancel (hp p h).1.pos,ed,
          ← add_sum_erase S (fun i => i) h,← mul_prod_erase S (fun i => 2^i-1) h,pow_add]
      ring

lemma absent {J p d : ℕ} (S : Finset ℕ) (h : p ∈ S)
    (hp : p.Prime) (hM : ∀ i ∈ S, (2^i-1).Prime) (cj : Nat.Coprime (2^p-1) J)
    (ed : σ 1 d*d=J) :
    ¬ (2^p-1) ∣ 2^(p-1)*d*(∏ i ∈ S.erase p,(2^i-1)) := by
  apply (hM p h).coprime_iff_not_dvd.mp
  refine (((ctwo (power_odd hp.pos)).symm.pow_right (p-1)).mul_right
    (cj.of_dvd_right (sigma_divides ed))).mul_right (Nat.Coprime.prod_right ?_)
  intro i k
  obtain ⟨n,u⟩ := mem_erase.mp k
  exact (Nat.coprime_primes (hM p h) (hM i u)).mpr (inject.ne n.symm)

/-- The number of solutions is affine in the number of exponents.
The constant counts all solutions at J/2. The slope counts odd solutions at J. -/
lemma count_lift {J e m : ℕ} (S A B : Finset ℕ)
    (pj : 0 < J) (no : ¬ 2^(e+1) ∣ J)
    (hp : ∀ p ∈ S, p.Prime ∧ (e < p ∨ (5 ≤ p ∧ e < 2*p ∧ ¬ (2^p+1) ∣ J)) ∧
      (3 ≤ p ∨ e=0))
    (hM : ∀ p ∈ S, (2^p-1).Prime)
    (cj : ∀ p ∈ S, Nat.Coprime (2^p-1) J)
    (clean : ∀ p ∈ S, ∀ d, d ∣ J → Odd d → Nat.Coprime (2^p-1) (σ 1 d))
    (oddcase : ∀ z, z ∈ A ↔ Odd z ∧ σ 1 z*z=J)
    (base : ∀ z, z ∈ B ↔ 2*(σ 1 z*z)=J)
    (he : 2*m=J*2^(∑ p ∈ S,p)*(∏ p ∈ S,(2^p-1))) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = B.card + S.card * A.card := by
  let g := fun z : ℕ => z*(∏ p ∈ S,(2^p-1))
  let f := fun t : ℕ × ℕ => 2^(t.1-1)*t.2*(∏ i ∈ S.erase t.1,(2^i-1))
  have pp := prod_p S hM
  have eq : ((Icc 1 m).filter fun x => σ 1 x*x=m) = (B.image g) ∪ ((S ×ˢ A).image f) := by
    ext x
    have eh : x ∈ ((Icc 1 m).filter fun y => σ 1 y*y=m) ↔
        2*(σ 1 x*x)=J*2^(∑ p ∈ S,p)*(∏ p ∈ S,(2^p-1)) := by
      rw [mem_filter,mem_Icc,←he]
      constructor
      · exact fun h => congrArg (2*·) h.2
      intro h
      have a := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
      have pm : 0 < 2*m := by rw [he];positivity
      have px : 0 < x := Nat.pos_of_mul_pos_left (a.symm ▸ (Nat.pos_of_mul_pos_left pm : 0 < m))
      exact ⟨⟨px, a ▸ Nat.le_mul_of_pos_left x (ArithmeticFunction.sigma_pos 1 x px.ne')⟩,a⟩
    rw [eh,classify S pj no hp hM cj clean,mem_union,mem_image,mem_image]
    constructor
    · rintro (⟨z,h,e⟩|⟨p,h,d,k,e⟩)
      · exact Or.inl ⟨z,(base z).mpr h,e.symm⟩
      exact Or.inr ⟨(p,d),mem_product.mpr ⟨h,(oddcase d).mpr k⟩,e.symm⟩
    rintro (⟨z,h,e⟩|⟨⟨p,d⟩,h,e⟩)
    · exact Or.inl ⟨z,(base z).mp h,e.symm⟩
    exact Or.inr ⟨p,(mem_product.mp h).1,d,(oddcase d).mp (mem_product.mp h).2,e.symm⟩
  have miss (p d : ℕ) (h : (p,d) ∈ S ×ˢ A) : ¬ (2^p-1) ∣ f (p,d) := by
    obtain ⟨a,b⟩ := mem_product.mp h
    exact absent S a (hp p a).1 hM (cj p a) ((oddcase d).mp b).2
  have dis : Disjoint (B.image g) ((S ×ˢ A).image f) := by
    rw [disjoint_left]
    intro x hb ha
    obtain ⟨⟨p,d⟩,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨z,_,e⟩ := mem_image.mp hb
    apply miss p d hd
    rw [←e]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => 2^i-1) (mem_product.mp hd).1) _
  have fi : Set.InjOn f (↑(S ×ˢ A)) := by
    rintro ⟨p,d⟩ h ⟨q,u⟩ k e
    have ep : p=q := by
      by_contra ne
      apply miss p d h
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => 2^i-1)
        (mem_erase.mpr ⟨ne,(mem_product.mp h).1⟩ : p ∈ S.erase q)) _
    subst q
    have pn := prod_p (S.erase p) (fun i h => hM i (mem_erase.mp h).2)
    have ed : d=u := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(p-1))
      (Nat.eq_of_mul_eq_mul_right pn e)
    rw [ed]
  have gi : Set.InjOn g (↑B) := fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e
  rw [eq,card_union_of_disjoint dis,card_image_of_injOn gi,card_image_of_injOn fi,card_product]

/-- Split a preimage over coprime blocks p^k and N. -/
lemma split_F {p k N : ℕ} (hp : p.Prime) (cp : p.Coprime N) (x m : ℕ) :
    x ∣ p^k * N ∧ σ 1 x*x=m ↔ ∃ i ≤ k, ∃ d, d ∣ N ∧ x=p^i*d ∧
       (σ 1 (p^i)*p^i) * (σ 1 d*d) = m := by
  have mul (i d : ℕ) (h : d ∣ N) :
      σ 1 (p^i*d)*(p^i*d) = (σ 1 (p^i)*p^i)*(σ 1 d*d) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((cp.of_dvd_right h).pow_left i)]
    ring
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨w,d,u,v,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp u
    exact ⟨i,hi,d,v,rfl,(mul i d v).symm.trans e⟩
  rintro ⟨i,hi,d,v,rfl,e⟩
  exact ⟨mul_dvd_mul (pow_dvd_pow p hi) v,(mul i d v).trans e⟩

/- Exact inverse sieve. Each stage records a product of allowed prime powers,
a common multiple of F on its divisors, and the inverse list. Prune a choice
of p^i when its F does not divide the target or the residual does not divide
the common multiple of the remaining stages. -/
set_option maxHeartbeats 1200000 in
lemma certificate (L : List (ℕ × ℕ)) (N C m : ℕ) (out : List ℕ)
    (primes : ∀ v ∈ L, v.1.Prime) :
    let F := fun p i : ℕ => ((p^(i+1)-1)/(p-1)) * p^i
    let step := fun (v : ℕ × ℕ) (r : ℕ × ℕ × (ℕ → List ℕ) × Bool) =>
      let p := v.1
      let R := List.range (v.2+1)
      (p^v.2 * r.1, (R.map (F p)).prod * r.2.1,
        (fun a : ℕ => R.flatMap (fun i =>
          if F p i ∣ a ∧ a / F p i ∣ r.2.1 then
            (r.2.2.1 (a / F p i)).map (fun d => p^i*d) else [])),
        decide (p.Coprime r.1) && r.2.2.2)
    let runTable := fun l : List (ℕ × ℕ) => l.foldr step
      (1,1,(fun a => if a = 1 then [1] else []),true)
    let t := runTable L
    (t.2.2.2 = true ∧ t.1=N ∧ t.2.1=C ∧ t.2.2.1 m = out) →
      (∀ d, d ∣ N → σ 1 d*d ∣ C) ∧ (∀ x, x ∈ out ↔ x ∣ N ∧ σ 1 x*x=m) := by
  intro F step runTable t h
  obtain ⟨ht,rfl,rfl,rfl⟩ := h
  suffices h : ∀ l : List (ℕ × ℕ), (∀ v ∈ l, v.1.Prime) → (runTable l).2.2.2 = true →
      (∀ d, d ∣ (runTable l).1 → σ 1 d*d ∣ (runTable l).2.1) ∧
      (∀ a x, x ∈ (runTable l).2.2.1 a ↔ x ∣ (runTable l).1 ∧ σ 1 x*x=a) from
    ⟨(h L primes ht).1,(h L primes ht).2 m⟩
  intro l
  induction l with
  | nil =>
    intro _ _
    change (∀ d, d ∣ 1 → σ 1 d*d ∣ 1) ∧
      (∀ a x, x ∈ (if a=1 then [1] else [] : List ℕ) ↔ x ∣ 1 ∧ σ 1 x*x=a)
    constructor
    · intro d h
      rw [Nat.eq_one_of_dvd_one h]
      simp
    intro a x
    rw [Nat.dvd_one]
    by_cases hx : x=1
    · subst x
      by_cases ha : a=1
      · simp [ha]
      · simp [ha,Ne.symm ha]
    split <;> simp [hx]
  | cons v l ih =>
    obtain ⟨p,k⟩ := v
    let r := runTable l
    intro pr
    have hp : p.Prime := pr (p,k) (by simp)
    change (decide (p.Coprime r.1) && r.2.2.2) = true → _
    rw [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨cp,good⟩
    obtain ⟨cap,sol⟩ := ih (fun v hv => pr v (List.mem_cons_of_mem _ hv)) good
    have hf (i : ℕ) : F p i = σ 1 (p^i)*p^i := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,Nat.geomSum_eq hp.two_le]
    have pf (i : ℕ) : 0 < F p i := by
      rw [hf]
      have h := hp.pos
      exact Nat.mul_pos (ArithmeticFunction.sigma_pos 1 _ (by positivity)) (by positivity)
    constructor
    · intro d hd
      change σ 1 d*d ∣ ((List.range (k+1)).map (F p)).prod * r.2.1
      obtain ⟨i,hi,x,hx,_,e⟩ := (split_F (k:=k) hp cp d (σ 1 d*d)).mp ⟨hd,rfl⟩
      rw [←e,←hf]
      exact mul_dvd_mul (List.dvd_prod (List.mem_map.mpr
        ⟨i,List.mem_range.mpr (by omega),rfl⟩)) (cap x hx)
    intro a x
    change x ∈ (List.range (k+1)).flatMap (fun i =>
      if F p i ∣ a ∧ a / F p i ∣ r.2.1 then
        (r.2.2.1 (a / F p i)).map (fun d => p^i*d) else []) ↔ x ∣ p^k*r.1 ∧ σ 1 x*x=a
    rw [List.mem_flatMap,split_F hp cp]
    constructor
    · rintro ⟨i,hi,g⟩
      rw [List.mem_range] at hi
      split at g
      next h =>
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp g
        obtain ⟨dv,eq⟩ := (sol _ d).mp hd
        exact ⟨i,by omega,d,dv,rfl,by rw [←hf,eq,Nat.mul_div_cancel' h.1]⟩
      next => simp at g
    rintro ⟨i,hi,d,hd,rfl,e⟩
    rw [← hf] at e
    refine ⟨i,List.mem_range.mpr (by omega),?_⟩
    have eq : a / F p i = σ 1 d*d := by rw [←e,Nat.mul_div_cancel_left _ (pf i)]
    rw [if_pos (And.intro (show F p i ∣ a from ⟨_,e.symm⟩)
      (show a / F p i ∣ r.2.1 by rw [eq]; exact cap d hd))]
    exact List.mem_map.mpr ⟨d,(sol _ d).mpr ⟨hd,eq.symm⟩,rfl⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma small_odd :
    (∀ d, d ∣ 12285 → σ 1 d*d ∣
      463630003200) ∧
    (∀ x, x ∈ ([315, 351] : List ℕ) ↔
      x ∣ 12285 ∧ σ 1 x*x=196560) := by
  apply certificate
    [(3,3),(13,1),(7,1),(5,1)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma small_all :
    (∀ d, d ∣ 98280 → σ 1 d*d ∣
      9346780864512000) ∧
    (∀ x, x ∈ ([180] : List ℕ) ↔
      x ∣ 98280 ∧ σ 1 x*x=98280) := by
  apply certificate
    [(3,3),(13,1),(7,1),(5,1),(2,3)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

lemma coprime_small {r b c : ℕ} (pr : r.Prime) (br : b ≤ r) (L : List (ℕ × ℕ))
    (hc : c = (L.map (fun v => v.1^v.2)).prod)
    (hb : L.all (fun v => decide (0 < v.1 ∧ v.1 < b)) = true) :
    Nat.Coprime r c := by
  rw [hc]
  clear hc
  induction L with
  | nil => simp
  | cons v l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
    rw [List.map_cons,List.prod_cons]
    exact ((pr.coprime_iff_not_dvd.mpr
      (fun h => (Nat.le_of_dvd hb.1.1 h).not_gt (hb.1.2.trans_le br))).pow_right _).mul_right
        (ih hb.2)

lemma odd_dvd {d J N e : ℕ} (he : 2^e*N=J) (hd : d ∣ J) (ho : Odd d) : d ∣ N := by
  rw [←he] at hd
  exact ((ctwo ho).symm.pow_right e).dvd_of_dvd_mul_left hd

lemma odd_output {J N e : ℕ} {o : List ℕ} (he : 2^e*N=J) (on : Odd N)
    (c : ∀ x, x ∈ o ↔ x ∣ N ∧ σ 1 x*x=J) (x : ℕ) :
    x ∈ o ↔ Odd x ∧ σ 1 x*x=J := by
  rw [c]
  exact ⟨fun h => ⟨Nat.coprime_two_left.mp ((ctwo on).of_dvd_right h.1),h.2⟩,
    fun h => ⟨odd_dvd he (sigma_divides h.2) h.1,h.2⟩⟩

lemma half_output {J N : ℕ} {o : List ℕ} (he : 2*N=J)
    (c : ∀ x, x ∈ o ↔ x ∣ N ∧ σ 1 x*x=N) (x : ℕ) :
    x ∈ o ↔ 2*(σ 1 x*x)=J := by
  rw [c,← he]
  constructor
  · exact fun h => congrArg (2*·) h.2
  intro h
  have e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  exact ⟨sigma_divides e,e⟩

lemma seeded {J N e C m : ℕ} (S : Finset ℕ) (A B : List ℕ)
    (pj : 0 < J) (no : ¬ 2^(e+1) ∣ J) (he : 2^e*N=J) (on : Odd N)
    (evenJ : 2*(J/2)=J) (jc : J ∣ C)
    (cap : ∀ d, d ∣ N → σ 1 d*d ∣ C)
    (alpha : ∀ x, x ∈ A ↔ x ∣ N ∧ σ 1 x*x=J)
    (beta : ∀ x, x ∈ B ↔ x ∣ J/2 ∧ σ 1 x*x=J/2)
    (hp : ∀ p ∈ S, p.Prime ∧ (e < p ∨ (5 ≤ p ∧ e < 2*p ∧ ¬ (2^p+1) ∣ J)) ∧
      (3 ≤ p ∨ e=0))
    (hM : ∀ p ∈ S, (2^p-1).Prime)
    (cc : ∀ p ∈ S, Nat.Coprime (2^p-1) C)
    (eq : 2*m=J*2^(∑ p ∈ S,p)*(∏ p ∈ S,(2^p-1))) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = B.toFinset.card + S.card*A.toFinset.card := by
  refine count_lift S A.toFinset B.toFinset pj no hp hM
    (fun p h => (cc p h).of_dvd_right jc) ?_ ?_ ?_ eq
  · exact fun p h d hd ho => (cc p h).of_dvd_right
      ((dvd_mul_right _ d).trans (cap d (odd_dvd he hd ho)))
  · intro x
    rw [List.mem_toFinset, odd_output he on alpha]
  · intro x
    rw [List.mem_toFinset, half_output evenJ beta]

lemma product_form (S : Finset ℕ) (J : ℕ) :
    J*(∏ p ∈ S, 2^p*(2^p-1)) = J*2^(∑ p ∈ S,p)*(∏ p ∈ S,(2^p-1)) := by
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,mul_assoc]

lemma unshifted (S : Finset ℕ) {m : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime)
    (eq : 2*m=∏ p ∈ S, 2^p*(2^p-1)) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = S.card := by
  have alpha (x : ℕ) : x ∈ ({1} : Finset ℕ) ↔ Odd x ∧ σ 1 x*x=1 := by
    rw [mem_singleton]
    exact ⟨by rintro rfl; simp, fun h => Nat.eq_one_of_dvd_one (sigma_divides h.2)⟩
  have beta (x : ℕ) : x ∈ (∅ : Finset ℕ) ↔ 2*(σ 1 x*x)=1 := by
    simp only [notMem_empty,false_iff]
    omega
  have val := count_lift (e:=0) S _ _ (by decide : (0:ℕ)<1) (by decide)
    (fun p h => ⟨(hp p h).1,Or.inl (hp p h).1.pos,Or.inr rfl⟩) (fun p h => (hp p h).2)
    (by simp) (by
      intro p h d hd _
      rw [Nat.eq_one_of_dvd_one hd]
      simp) alpha beta (m:=m) (by rw [←product_form,eq,one_mul])
  simpa using val

lemma small_clean {p : ℕ} (_hp : p.Prime) (hM : (2^p-1).Prime) (lo : 5 ≤ p) :
    Nat.Coprime (2^p-1)
      463630003200 := by
  have bd : 4 ≤ p := by omega
  have low := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) bd) 1
  exact coprime_small hM low
    [(2,10),(3,7),(5,2),(7,2),(13,2)]
    (by decide +kernel) (by decide +kernel)

lemma small_lift (S : Finset ℕ) {m : ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 5 ≤ p)
    (eq : 2*m=196560*(∏ p ∈ S, 2^p*(2^p-1))) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = 2*S.card+1 := by
  have val := seeded (J:=196560) (e:=4) (m:=m)
    (N:=12285)
    (C:=463630003200)
    S [315, 351] [180] (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    (by decide) (by decide) small_odd.1 small_odd.2 small_all.2
    (fun p h => ⟨(hp p h).1,Or.inl (hp p h).2.2,Or.inl (by have := (hp p h).2.2;omega)⟩)
    (fun p h => (hp p h).2.1)
    (fun p h => small_clean (hp p h).1 (hp p h).2.1 (hp p h).2.2)
    (eq.trans (product_form _ _))
  rw [val,show ([315, 351] : List ℕ).toFinset.card = 2 by decide,
    show ([180] : List ℕ).toFinset.card = 1 by decide]
  omega

lemma exact_preimages {m : ℕ} {o : List ℕ} (pm : 0 < m)
    (h : ∀ x, x ∈ o ↔ x ∣ m ∧ σ 1 x*x=m) :
    (Icc 1 m).filter (fun x => σ 1 x*x=m) = o.toFinset := by
  ext x
  rw [mem_filter,mem_Icc,List.mem_toFinset,h]
  refine ⟨fun g => ⟨sigma_divides g.2,g.2⟩,fun g => ⟨⟨?_,Nat.le_of_dvd pm g.1⟩,g.2⟩⟩
  exact Nat.pos_of_mul_pos_left (g.2.symm ▸ pm : 0 < σ 1 x*x)

-- The six-solution upper bound is Daniel Suteu's, OEIS A212490 (1 Nov 2020).
-- Source: https://oeis.org/A212490/internal

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma six_solutions :
    (Icc 1 7089671638182002688000).filter
      (fun x => σ 1 x*x=7089671638182002688000) =
    ([56433942250, 48371950500, 43690794000, 42658728000, 53261158400, 42330624000] : List ℕ).toFinset := by
  apply exact_preimages (by decide)
  refine (certificate [(2, 31), (5, 3), (31, 1), (127, 1), (8191, 1), (3, 2), (7, 1), (13, 1)]
    7089671638182002688000
    364444306387851638335140508852975183161855920745208221278728532471817540824051385734510226524675810198978133294972830336672059559145966644114290906690070229575616901543256716324738230328454968669517447998595101045220077141701738345228860092406165332474280452983708406826843794687888261927222644070284551602452911908429234176000000000000000
    7089671638182002688000
    [56433942250, 48371950500, 43690794000, 42658728000, 53261158400, 42330624000] ?_ ?_).2
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

lemma six_count :
    ((Icc 1 7089671638182002688000).filter
      (fun x => σ 1 x*x=7089671638182002688000)).card=6 := by
  rw [six_solutions]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma eight_solutions :
    (Icc 1 177556248389044339284600895827534151680).filter
      (fun x => σ 1 x*x=177556248389044339284600895827534151680) =
    ([7321696852563300636, 6402563459340546960, 6456929507772359616, 6251321802820691520, 6407266883063574528, 6203240582752604160, 6406533623965483008, 6202530672789749760] : List ℕ).toFinset := by
  apply exact_preimages (by decide)
  refine (certificate [(2, 45), (8191, 1), (131071, 1), (127, 1), (31, 1), (61, 1), (11, 3), (3, 5), (5, 1), (19, 1), (13, 1), (7, 2)]
    177556248389044339284600895827534151680
    341959437050894002772120349261076411755944890496823664330774791583510922562008966098240738422610718909522853512299887202487767713989741209491841087029644828455691121285462106083887692166879296803375651505220904094051272658944748548004201509700530679138700195220728076904129013327613454032099804360239934123045450692929665471110119991769384618266879983385356093571869557526089523410956099161684382937424287605716535324870326291470620217929598990334368939237735163353165984339139340087437690087484135984415672976719854430333976811360166497859387069005806144560752128046518591912349045410908422700672047002619520458673794150251356612236593288726781947007464641430808577357202909467059442155520000000000000000
    177556248389044339284600895827534151680
    [7321696852563300636, 6402563459340546960, 6456929507772359616, 6251321802820691520, 6407266883063574528, 6203240582752604160, 6406533623965483008, 6202530672789749760] ?_ ?_).2
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

lemma eight_count :
    ((Icc 1 177556248389044339284600895827534151680).filter
      (fun x => σ 1 x*x=177556248389044339284600895827534151680)).card=8 := by
  rw [eight_solutions]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma multi_odd :
    (∀ d, d ∣ 4700484408835215 → σ 1 d*d ∣
      107691412604617914241316182907427720053680766976000) ∧
    (∀ x, x ∈ ([11934555633, 11554524135] : List ℕ) ↔
      x ∣ 4700484408835215 ∧ σ 1 x*x=308050946217424650240) := by
  apply certificate
    [(127,1),(31,1),(61,1),(11,3),(3,5),(5,1),(7,2),(13,1),(19,1)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma multi_all :
    (∀ d, d ∣ 154025473108712325120 → σ 1 d*d ∣
      3601188681995110407875051892371706771210669199375979240549413871163254508077637049030131764637675819144549607623874314240000000) ∧
    (∀ x, x ∈ ([6819746076, 5963625360, 6014264256, 5822752320] : List ℕ) ↔
      x ∣ 154025473108712325120 ∧ σ 1 x*x=154025473108712325120) := by
  apply certificate
    [(2,15),(127,1),(31,1),(61,1),(11,3),(3,5),(5,1),(13,1),(19,1),(7,2)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

lemma multi_clean {p : ℕ} (hp : p.Prime) (hM : (2^p-1).Prime) (lo : 13 ≤ p) :
    Nat.Coprime (2^p-1)
      107691412604617914241316182907427720053680766976000 := by
  by_cases h : p < 16
  · interval_cases p <;> first | decide | exact absurd hp (by decide)
  have bd : 16 ≤ p := le_of_not_gt h
  have low := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) bd) 1
  exact coprime_small hM low
    [(2,32),(3,19),(5,3),(7,6),(11,8),(13,3),(19,3),(31,2),(61,2),(127,1)]
    (by decide +kernel) (by decide +kernel)

lemma multi_gap {p : ℕ} (lo : 13 ≤ p) :
    16 < p ∨ (5 ≤ p ∧ 16 < 2*p ∧ ¬ (2^p+1) ∣ 308050946217424650240) := by
  by_cases h : 16 < p
  · exact Or.inl h
  refine Or.inr ⟨by omega,by omega,?_⟩
  interval_cases p <;> decide

lemma multi_lift (S : Finset ℕ) {m : ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p)
    (eq : 2*m=308050946217424650240*(∏ p ∈ S, 2^p*(2^p-1))) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = 2*S.card+4 := by
  have val := seeded (J:=308050946217424650240) (e:=16) (m:=m)
    (N:=4700484408835215)
    (C:=107691412604617914241316182907427720053680766976000)
    S [11934555633, 11554524135]
    [6819746076, 5963625360, 6014264256, 5822752320]
    (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    (by decide) (by decide) multi_odd.1 multi_odd.2 multi_all.2
    (fun p h => ⟨(hp p h).1,multi_gap (hp p h).2.2,
      Or.inl (by have := (hp p h).2.2;omega)⟩)
    (fun p h => (hp p h).2.1)
    (fun p h => multi_clean (hp p h).1 (hp p h).2.1 (hp p h).2.2)
    (eq.trans (product_form _ _))
  rw [val,show ([11934555633, 11554524135] : List ℕ).toFinset.card = 2 by decide,
    show ([6819746076, 5963625360, 6014264256, 5822752320] : List ℕ).toFinset.card = 4 by decide]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma zero_odd :
    (∀ d, d ∣ 293460679909955472571915259456780325 → σ 1 d*d ∣
      323773791377039216395585934929065458565134450482755465387875714146280862320711299878080621994635419095451954053120000000000) ∧
    (∀ x, x ∈ ([689086310128830891585, 767839031286411564909, 746277552767704856283] : List ℕ) ↔
      x ∣ 293460679909955472571915259456780325 ∧ σ 1 x*x=1230863303589045878430274460400611544268800) := by
  apply certificate
    [(17,2),(271,1),(5419,1),(307,1),(127,2),(19,3),(181,1),(3,8),(11,2),(7,3),(31,1),(13,1),(5,2),(41,1)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma zero_all :
    (∀ d, d ∣ 615431651794522939215137230200305772134400 → σ 1 d*d ∣
      4670237662378962179077047252095846917724164733788872436692295728972732553673053595254478119659672154467619124813826228174230454877531786227863334496757900661469446319183754783544061836230494858147428331223683007350431960261988022586180057732058070384640000000000000000) ∧
    (∀ x, x ∈ ([393763605787903366620, 355657450389074008560, 396304016147825323824, 376076876985300085056, 426444315867259917876, 385175511105912183888] : List ℕ) ↔
      x ∣ 615431651794522939215137230200305772134400 ∧ σ 1 x*x=615431651794522939215137230200305772134400) := by
  apply certificate
    [(5419,1),(271,1),(127,2),(2,21),(17,2),(307,1),(19,3),(181,1),(3,8),(11,2),(13,1),(41,1),(7,3),(31,1),(5,2)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

lemma zero_clean {p : ℕ} (hp : p.Prime) (hM : (2^p-1).Prime) (lo : 13 ≤ p) :
    Nat.Coprime (2^p-1)
      323773791377039216395585934929065458565134450482755465387875714146280862320711299878080621994635419095451954053120000000000 := by
  by_cases h : p < 16
  · interval_cases p <;> first | decide | exact absurd hp (by decide)
  have bd : 16 ≤ p := le_of_not_gt h
  have low := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) bd) 1
  exact coprime_small hM low
    [(2,50),(3,44),(5,10),(7,12),(11,6),(13,5),(17,4),(19,8),(31,2),(41,2),(127,4),(181,2),(271,2),(307,2),(757,1),(1093,1),(5419,2)]
    (by decide +kernel) (by decide +kernel)

lemma zero_gap {p : ℕ} (lo : 13 ≤ p) :
    22 < p ∨ (5 ≤ p ∧ 22 < 2*p ∧ ¬ (2^p+1) ∣ 1230863303589045878430274460400611544268800) := by
  by_cases h : 22 < p
  · exact Or.inl h
  refine Or.inr ⟨by omega,by omega,?_⟩
  interval_cases p <;> decide

lemma zero_lift (S : Finset ℕ) {m : ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p)
    (eq : 2*m=1230863303589045878430274460400611544268800*(∏ p ∈ S, 2^p*(2^p-1))) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = 3*S.card+6 := by
  have val := seeded (J:=1230863303589045878430274460400611544268800) (e:=22) (m:=m)
    (N:=293460679909955472571915259456780325)
    (C:=323773791377039216395585934929065458565134450482755465387875714146280862320711299878080621994635419095451954053120000000000)
    S [689086310128830891585, 767839031286411564909, 746277552767704856283]
    [393763605787903366620, 355657450389074008560, 396304016147825323824, 376076876985300085056, 426444315867259917876, 385175511105912183888]
    (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    (by decide) (by decide) zero_odd.1 zero_odd.2 zero_all.2
    (fun p h => ⟨(hp p h).1,zero_gap (hp p h).2.2,
      Or.inl (by have := (hp p h).2.2;omega)⟩)
    (fun p h => (hp p h).2.1)
    (fun p h => zero_clean (hp p h).1 (hp p h).2.1 (hp p h).2.2)
    (eq.trans (product_form _ _))
  rw [val,show ([689086310128830891585, 767839031286411564909, 746277552767704856283] : List ℕ).toFinset.card = 3 by decide,
    show ([393763605787903366620, 355657450389074008560, 396304016147825323824, 376076876985300085056, 426444315867259917876, 385175511105912183888] : List ℕ).toFinset.card = 6 by decide]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma one_odd :
    (∀ d, d ∣ 2491212892427463099891351868419329296875 → σ 1 d*d ∣
      255018594014895081952802252431937909475004177109592167932787320202074471031997808142084177247371141210917084181776671936564181893120000000000000000000000000000000000000000000) ∧
    (∀ x, x ∈ ([46295767440297641784375, 45192913524450163828125, 45012377480083491121875] : List ℕ) ↔
      x ∣ 2491212892427463099891351868419329296875 ∧ σ 1 x*x=5224452099780039094863348353559333273600000000) := by
  apply certificate
    [(11,6),(43,1),(45319,1),(103,1),(5,8),(3,6),(13,1),(7,3),(31,1),(79,1),(157,1),(19,2),(313,1),(127,1)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma one_all :
    (∀ d, d ∣ 2612226049890019547431674176779666636800000000 → σ 1 d*d ∣
      418195570013144222644225460859786873795389264599930376427821255828189918764613567521061392598007638778578602145304108391901504153293244251933743893868358366768661305422090043372444314629764369597103582625806430051229277111110708264009857944673741562120765440000000000000000000000000000000000000000000000000) ∧
    (∀ x, x ∈ ([22683402824609003400000, 23325374722296858750000, 23330150521094874600000, 22774381618620555000000] : List ℕ) ↔
      x ∣ 2612226049890019547431674176779666636800000000 ∧ σ 1 x*x=2612226049890019547431674176779666636800000000) := by
  apply certificate
    [(45319,1),(11,6),(103,1),(2,20),(43,1),(5,8),(7,3),(19,2),(3,6),(13,1),(31,1),(127,1),(79,1),(157,1),(313,1)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

lemma one_clean {p : ℕ} (hp : p.Prime) (hM : (2^p-1).Prime) (lo : 13 ≤ p) :
    Nat.Coprime (2^p-1)
      255018594014895081952802252431937909475004177109592167932787320202074471031997808142084177247371141210917084181776671936564181893120000000000000000000000000000000000000000000 := by
  by_cases h : p < 16
  · interval_cases p <;> first | decide | exact absurd hp (by decide)
  have bd : 16 ≤ p := le_of_not_gt h
  have low := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) bd) 1
  exact coprime_small hM low
    [(2,57),(3,32),(5,43),(7,11),(11,26),(13,6),(19,7),(31,4),(37,1),(43,2),(61,1),(71,1),(79,2),(103,2),(127,2),(157,2),(313,2),(829,1),(1093,1),(3221,1),(19531,1),(45319,2)]
    (by decide +kernel) (by decide +kernel)

lemma one_gap {p : ℕ} (lo : 13 ≤ p) :
    21 < p ∨ (5 ≤ p ∧ 21 < 2*p ∧ ¬ (2^p+1) ∣ 5224452099780039094863348353559333273600000000) := by
  by_cases h : 21 < p
  · exact Or.inl h
  refine Or.inr ⟨by omega,by omega,?_⟩
  interval_cases p <;> decide

lemma one_lift (S : Finset ℕ) {m : ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p)
    (eq : 2*m=5224452099780039094863348353559333273600000000*(∏ p ∈ S, 2^p*(2^p-1))) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = 3*S.card+4 := by
  have val := seeded (J:=5224452099780039094863348353559333273600000000) (e:=21) (m:=m)
    (N:=2491212892427463099891351868419329296875)
    (C:=255018594014895081952802252431937909475004177109592167932787320202074471031997808142084177247371141210917084181776671936564181893120000000000000000000000000000000000000000000)
    S [46295767440297641784375, 45192913524450163828125, 45012377480083491121875]
    [22683402824609003400000, 23325374722296858750000, 23330150521094874600000, 22774381618620555000000]
    (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    (by decide) (by decide) one_odd.1 one_odd.2 one_all.2
    (fun p h => ⟨(hp p h).1,one_gap (hp p h).2.2,
      Or.inl (by have := (hp p h).2.2;omega)⟩)
    (fun p h => (hp p h).2.1)
    (fun p h => one_clean (hp p h).1 (hp p h).2.1 (hp p h).2.2)
    (eq.trans (product_form _ _))
  rw [val,show ([46295767440297641784375, 45192913524450163828125, 45012377480083491121875] : List ℕ).toFinset.card = 3 by decide,
    show ([22683402824609003400000, 23325374722296858750000, 23330150521094874600000, 22774381618620555000000] : List ℕ).toFinset.card = 4 by decide]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma pair_odd :
    (∀ d, d ∣ 81167337347260702502725750098875390625 → σ 1 d*d ∣
      524536437306877962916781830518864973297918170863651684299513447187717979527952761906711065865930370925081162886939156889600000000000000000000000000000000000000000) ∧
    (∀ x, x ∈ ([11942059331450722134375, 11989956649343921015625, 11657576588747350078125] : List ℕ) ↔
      x ∣ 81167337347260702502725750098875390625 ∧ σ 1 x*x=340440487704964953549992624542713446400000000) := by
  apply certificate
    [(127,1),(5,8),(11,6),(45319,1),(3,5),(103,1),(13,2),(31,1),(19,1),(313,1),(157,1),(79,1),(7,2),(43,1)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
lemma pair_all :
    (∀ d, d ∣ 170220243852482476774996312271356723200000000 → σ 1 d*d ∣
      7566115263319570592723566369214474428521105661157007512053885555173123996079149532846730374788006987719420904967363116571835250092671895426599339730732770818015070470352385930111331943378186491922912114866602110617494251020026799021643459695378231954569900851200000000000000000000000000000000000000000000000) ∧
    (∀ x, x ∈ ([6188364722242023750000, 6042182878409535000000, 6016813723224438750000, 6018045647345245800000, 5874684265195515000000] : List ℕ) ↔
      x ∣ 170220243852482476774996312271356723200000000 ∧ σ 1 x*x=170220243852482476774996312271356723200000000) := by
  apply certificate
    [(11,6),(103,1),(45319,1),(2,21),(127,1),(5,8),(31,1),(3,5),(13,2),(157,1),(313,1),(79,1),(19,1),(43,1),(7,2)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

lemma pair_clean {p : ℕ} (hp : p.Prime) (hM : (2^p-1).Prime) (lo : 13 ≤ p) :
    Nat.Coprime (2^p-1)
      524536437306877962916781830518864973297918170863651684299513447187717979527952761906711065865930370925081162886939156889600000000000000000000000000000000000000000 := by
  by_cases h : p < 16
  · interval_cases p <;> first | decide | exact absurd hp (by decide)
  have bd : 16 ≤ p := le_of_not_gt h
  have low := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) bd) 1
  exact coprime_small hM low
    [(2,53),(3,26),(5,41),(7,8),(11,26),(13,8),(19,5),(31,4),(37,1),(43,2),(61,2),(71,1),(79,2),(103,2),(127,1),(157,2),(313,2),(829,1),(3221,1),(19531,1),(45319,2)]
    (by decide +kernel) (by decide +kernel)

lemma pair_gap {p : ℕ} (lo : 13 ≤ p) :
    22 < p ∨ (5 ≤ p ∧ 22 < 2*p ∧ ¬ (2^p+1) ∣ 340440487704964953549992624542713446400000000) := by
  by_cases h : 22 < p
  · exact Or.inl h
  refine Or.inr ⟨by omega,by omega,?_⟩
  interval_cases p <;> decide

lemma pair_lift (S : Finset ℕ) {m : ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p)
    (eq : 2*m=340440487704964953549992624542713446400000000*(∏ p ∈ S, 2^p*(2^p-1))) :
    ((Icc 1 m).filter fun x => σ 1 x*x=m).card = 3*S.card+5 := by
  have val := seeded (J:=340440487704964953549992624542713446400000000) (e:=22) (m:=m)
    (N:=81167337347260702502725750098875390625)
    (C:=524536437306877962916781830518864973297918170863651684299513447187717979527952761906711065865930370925081162886939156889600000000000000000000000000000000000000000)
    S [11942059331450722134375, 11989956649343921015625, 11657576588747350078125]
    [6188364722242023750000, 6042182878409535000000, 6016813723224438750000, 6018045647345245800000, 5874684265195515000000]
    (by decide) (by decide) (by decide) (by rw [Nat.odd_iff])
    (by decide) (by decide) pair_odd.1 pair_odd.2 pair_all.2
    (fun p h => ⟨(hp p h).1,pair_gap (hp p h).2.2,
      Or.inl (by have := (hp p h).2.2;omega)⟩)
    (fun p h => (hp p h).2.1)
    (fun p h => pair_clean (hp p h).1 (hp p h).2.1 (hp p h).2.2)
    (eq.trans (product_form _ _))
  rw [val,show ([11942059331450722134375, 11989956649343921015625, 11657576588747350078125] : List ℕ).toFinset.card = 3 by decide,
    show ([6188364722242023750000, 6042182878409535000000, 6016813723224438750000, 6018045647345245800000, 5874684265195515000000] : List ℕ).toFinset.card = 5 by decide]
  omega

lemma select_large {k : ℕ} (V : Finset ℕ)
    (hv : ∀ p ∈ V, p.Prime ∧ (2^p-1).Prime) (hs : k+4 ≤ V.card) :
    ∃ S ⊆ V, S.card=k ∧ ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p := by
  have sz : k ≤ (V \ {2,3,5,7}).card := by
    have h1 := card_sdiff_add_card_inter V {2,3,5,7}
    have h2 : (V ∩ {2,3,5,7}).card ≤ 4 :=
      (card_le_card inter_subset_right).trans (by decide)
    omega
  obtain ⟨S,i,n⟩ := exists_subset_card_eq sz
  refine ⟨S,fun p h => (mem_sdiff.mp (i h)).1,n,?_⟩
  intro p h
  obtain ⟨u,v⟩ := mem_sdiff.mp (i h)
  obtain ⟨hp,hm⟩ := hv p u
  refine ⟨hp,hm,?_⟩
  by_contra! small
  apply v
  interval_cases p <;> first | decide | exact absurd hp (by decide) | exact absurd hm (by norm_num)

lemma weight_mono : Monotone (fun p : ℕ => 2^p*(2^p-1) : ℕ → ℕ) := by
  intro p q h
  have d := Nat.pow_le_pow_right (by decide : 0<2) h
  exact Nat.mul_le_mul d (Nat.sub_le_sub_right d 1)

/-- Compare V and r additional terms of cost at least c with a fixed set T.
An exponent missing from T can only be replaced by something at least as
expensive. This also works when V contains none of the small exponents. -/
lemma floor_price (T V : Finset ℕ) (r c : ℕ) (ht : T.card ≤ V.card+r)
    (cl : c ≤ 200000000)
    (lo : ∀ p ∈ T, 2^p*(2^p-1) ≤ c)
    (hi : ∀ p ∈ V, p ∉ T → c ≤ 2^p*(2^p-1)) :
    (∏ p ∈ T, 2^p*(2^p-1)) * c^(V.card+r-T.card) ≤
      (∏ p ∈ V, 2^p*(2^p-1)) * 200000000^r := by
  let w : ℕ → ℕ := fun p => 2^p*(2^p-1)
  let I := T ∩ V
  have it : I ⊆ T := inter_subset_left
  have iv : I ⊆ V := inter_subset_right
  have hb : (T \ I).card + (V.card+r-T.card) = (V \ I).card+r := by
    have := card_sdiff_add_card_eq_card it
    have := card_sdiff_add_card_eq_card iv
    omega
  change (∏ p ∈ T, w p) * _ ≤ (∏ p ∈ V, w p) * _
  rw [← prod_sdiff (f:=w) it,← prod_sdiff (f:=w) iv,
      mul_right_comm,mul_right_comm (∏ p ∈ V \ I, w p)]
  refine Nat.mul_le_mul_right _ ?_
  calc
    _ ≤ (∏ _p ∈ T \ I,c) * c^(V.card+r-T.card) :=
      Nat.mul_le_mul_right _ (prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p g => lo p (mem_sdiff.mp g).1))
    _ = (∏ _p ∈ V \ I,c) * c^r := by rw [prod_const,prod_const,←pow_add,hb,pow_add]
    _ ≤ _ := by
      refine Nat.mul_le_mul (prod_le_prod (fun _ _ => Nat.zero_le _) ?_) (Nat.pow_le_pow_left cl _)
      intro p g
      obtain ⟨hv,hn⟩ := mem_sdiff.mp g
      exact hi p hv fun g => hn (mem_inter.mpr ⟨g,hv⟩)

lemma lower_five (V : Finset ℕ) (r : ℕ) (ht : 5 ≤ V.card+r)
    (hv : ∀ p ∈ V, p.Prime ∧ (2^p-1).Prime) :
    727145809044307968 * 200000000^(V.card+r-5) ≤
      (∏ p ∈ V, 2^p*(2^p-1)) * 200000000^r := by
  let T : Finset ℕ := {2,3,5,7,13}
  have ct : T.card=5 := by decide +revert
  have v : (∏ p ∈ T,2^p*(2^p-1))=727145809044307968 := by decide +revert
  rw [←v,←ct]
  refine floor_price T V r 200000000 (by rwa [ct]) le_rfl ?_ ?_
  · intro p h
    have bp : p ≤ 13 := by simp [T] at h;omega
    exact (weight_mono bp).trans (by decide)
  intro p hp hn
  have bp : 17 ≤ p := by
    obtain ⟨pr,m⟩ := hv p hp
    by_contra! b
    apply hn
    unfold T
    interval_cases p <;> first | decide | exact absurd pr (by decide) | exact absurd m (by norm_num)
  exact le_trans (by decide) (weight_mono bp)

/-- Three checked seeds cover the three residue classes modulo three. -/
lemma ladder {n k : ℕ} (low : 3*k+4 ≤ n) (high : n ≤ 3*k+6)
    (S : Finset ℕ) (card : S.card=k)
    (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p) :
    ∃ m : ℕ, 1 < m ∧ ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n ∧
      2*m ≤ 5224452099780039094863348353559333273600000000 * (∏ p ∈ S,2^p*(2^p-1)) := by
  have pos : 1 ≤ ∏ p ∈ S,2^p*(2^p-1) :=
    prod_pos (fun p h => Nat.mul_pos (by positivity) (hp p h).2.1.pos)
  have prodCost (J : ℕ) (j : 1 < J)
      (l : 2*J ≤ 5224452099780039094863348353559333273600000000)
      (f : ∀ m : ℕ, 2*m=2*J*(∏ p ∈ S,2^p*(2^p-1)) →
        ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n) :
      ∃ m : ℕ, 1 < m ∧ ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n ∧
        2*m ≤ 5224452099780039094863348353559333273600000000 * (∏ p ∈ S,2^p*(2^p-1)) :=
    ⟨_,lt_of_lt_of_le j (Nat.le_mul_of_pos_right J pos),f _ (mul_assoc _ _ _).symm,
      by rw [←mul_assoc];exact Nat.mul_le_mul_right _ l⟩
  rcases (show n=3*k+4 ∨ n=3*k+5 ∨ n=3*k+6 by omega) with h|h|h
  · apply prodCost 2612226049890019547431674176779666636800000000 (by decide) (by decide)
    intro m eq
    rw [one_lift S hp eq,card,h]
  · apply prodCost 170220243852482476774996312271356723200000000 (by decide) (by decide)
    intro m eq
    rw [pair_lift S hp eq,card,h]
  · apply prodCost 615431651794522939215137230200305772134400 (by decide) (by decide)
    intro m eq
    rw [zero_lift S hp eq,card,h]

/-- From n=11 on, at least a third of n plus two even perfects suffice. -/
lemma fractional {n : ℕ} (hn : 11 ≤ n) (V : Finset ℕ) (size : V.card ≤ n)
    (hv : ∀ p ∈ V, p.Prime ∧ (2^p-1).Prime) (dense : n+6 ≤ 3*V.card) :
    ∃ m : ℕ, 1 < m ∧ ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n ∧
      2*m ≤ (∏ p ∈ V,2^p*(2^p-1))*200000000^(n-V.card) := by
  let k := (n-4)/3
  have lo : 3*k+4 ≤ n := by dsimp [k];omega
  have hi : n ≤ 3*k+6 := by dsimp [k];omega
  obtain ⟨S,sub,cs,hp⟩ := select_large (k:=k) V hv (by omega)
  obtain ⟨m,pm,cm,ub⟩ := ladder lo hi S cs hp
  refine ⟨m,pm,cm,ub.trans ?_⟩
  have rem := card_sdiff_add_card_eq_card sub
  have ht : 9 ≤ (V \ S).card + (n-V.card) := by omega
  have q := lower_five (V \ S) (n-V.card) (by omega) (fun p u => hv p (mem_sdiff.mp u).1)
  have base : 5224452099780039094863348353559333273600000000 ≤
      (∏ p ∈ V \ S,2^p*(2^p-1))*200000000^(n-V.card) := by
    apply le_trans _ q
    exact le_trans (by decide +kernel) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<200000000) (by omega : 4 ≤ (V \ S).card+(n-V.card)-5)))
  rw [← prod_sdiff (f:=fun p => 2^p*(2^p-1)) sub,mul_right_comm (∏ p ∈ V \ S,2^p*(2^p-1))]
  exact Nat.mul_le_mul_right _ base

lemma tiny (S V : Finset ℕ) {a n : ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime)
    (hv : ∀ p ∈ V, p.Prime ∧ (2^p-1).Prime)
    (ct : S.card=n) (size : V.card ≤ n) (ha : a ≤ 13) (mem : a ∈ S)
    (lo : ∀ p ∈ S, p ≤ a)
    (hi : ∀ p, p.Prime → (2^p-1).Prime → p < a → p ∈ S) :
    ∃ m : ℕ, 1 < m ∧ ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n ∧
      2*m ≤ (∏ p ∈ V,2^p*(2^p-1))*200000000^(n-V.card) := by
  have bd := floor_price S V (n-V.card) (2^a*(2^a-1)) (by omega)
    ((weight_mono ha).trans (by decide))
    (fun p h => weight_mono (lo p h))
    (fun p h g => weight_mono (le_of_not_gt fun l => g (hi p (hv p h).1 (hv p h).2 l)))
  rw [Nat.add_sub_of_le size,ct,Nat.sub_self,pow_zero,mul_one] at bd
  have dv := dvd_prod_of_mem (fun p => 2^p*(2^p-1)) mem
  have ev := (dvd_mul_of_dvd_left (dvd_pow_self 2 (hs a mem).1.pos.ne') (2^a-1)).trans dv
  obtain ⟨m,em⟩ := ev
  have pos : 0 < ∏ p ∈ S,2^p*(2^p-1) :=
    prod_pos fun p h => Nat.mul_pos (by positivity) (hs p h).2.pos
  have large := (weight_mono (hs a mem).1.two_le).trans (Nat.le_of_dvd pos dv)
  rw [em] at large
  change 12 ≤ 2*m at large
  exact ⟨m,by omega,(unshifted S hs em.symm).trans ct,em.symm.le.trans bd⟩

lemma nine_known (p : ℕ) (hp : p ∈ ({2,3,5,7,13,17,19,31,61} : Finset ℕ)) :
    p.Prime ∧ (2^p-1).Prime := by
  constructor
  · fin_cases hp <;> norm_num
  by_cases h : p=2
  · rw [h];decide
  exact lucas_lehmer_sufficiency p (by simp at hp;omega) (by fin_cases hp <;> norm_num at *)

lemma bank (k : ℕ) (k0 : 2 ≤ k) (k1 : k ≤ 5) :
    ∃ S : Finset ℕ, S.card=k ∧ (∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p) ∧
      5224452099780039094863348353559333273600000000*(∏ p ∈ S,2^p*(2^p-1)) ≤
        727145809044307968 * 200000000^(max 11 (3*k+4)-5) := by
  suffices h : ∃ S : Finset ℕ, S.card=k ∧
      (∀ p ∈ S, p ∈ ({2,3,5,7,13,17,19,31,61} : Finset ℕ) ∧ 13 ≤ p) ∧
      5224452099780039094863348353559333273600000000*(∏ p ∈ S,2^p*(2^p-1)) ≤
        727145809044307968 * 200000000^(max 11 (3*k+4)-5) by
    obtain ⟨S,u,v,w⟩ := h
    exact ⟨S,u,fun p t => ⟨(nine_known _ (v p t).1).1,(nine_known _ (v p t).1).2,(v p t).2⟩,w⟩
  interval_cases k
  · exact ⟨{13,17},by decide +kernel⟩
  · exact ⟨{13,17,19},by decide +kernel⟩
  · exact ⟨{13,17,19,31},by decide +kernel⟩
  · exact ⟨{13,17,19,31,61},by decide +kernel⟩

lemma through_twenty_one {n : ℕ} (hn : 11 ≤ n) (hi : n ≤ 21) :
    ∃ m : ℕ, 1 < m ∧ ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n ∧
      2*m ≤ 727145809044307968 * 200000000^(n-5) := by
  let k := (n-4)/3
  obtain ⟨S,hc,hp,pay⟩ := bank k (by dsimp [k];omega) (by dsimp [k];omega)
  have l : 3*k+4 ≤ n := by dsimp [k];omega
  obtain ⟨m,p,c,b⟩ := ladder l (by dsimp [k];omega : n ≤ 3*k+6) S hc hp
  exact ⟨m,p,c,b.trans (pay.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (by omega))))⟩

lemma five_or_less {n : ℕ} (hn : 1 ≤ n) (hi : n ≤ 5)
    (V : Finset ℕ) (size : V.card ≤ n)
    (hv : ∀ p ∈ V, p.Prime ∧ (2^p-1).Prime) :
    ∃ m : ℕ, 1 < m ∧ ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n ∧
      2*m ≤ (∏ p ∈ V,2^p*(2^p-1))*200000000^(n-V.card) := by
  obtain ⟨S,a,ct,ha,mem,lo,hi⟩ : ∃ (S : Finset ℕ) (a : ℕ),
      S.card=n ∧ a ≤ 13 ∧ a ∈ S ∧
      (∀ p ∈ S, p ≤ a ∧ p ∈ ({2,3,5,7,13,17,19,31,61} : Finset ℕ)) ∧
      (∀ p ∈ ({2,3,5,7,13} : Finset ℕ), p < a → p ∈ S) := by
    interval_cases n
    · exact ⟨{2},2,by decide +kernel⟩
    · exact ⟨{2,3},3,by decide +kernel⟩
    · exact ⟨{2,3,5},5,by decide +kernel⟩
    · exact ⟨{2,3,5,7},7,by decide +kernel⟩
    · exact ⟨{2,3,5,7,13},13,by decide +kernel⟩
  refine tiny S V (fun p h => nine_known p (lo p h).2) hv ct size ha mem
    (fun p h => (lo p h).1) ?_
  intro p hp hm h
  apply hi p _ h
  have hh : p < 13 := by omega
  interval_cases p <;> first | decide | exact absurd hp (by decide) | exact absurd hm (by norm_num)

lemma six_to_ten {n : ℕ} (hn : 6 ≤ n) (hi : n ≤ 10) :
    ∃ m : ℕ, 1 < m ∧ ((Icc 1 m).filter fun x => σ 1 x*x=m).card=n ∧
      2*m ≤ 727145809044307968 * 200000000^(n-5) := by
  interval_cases n
  · exact ⟨_,by decide,six_count,by decide +kernel⟩
  · refine ⟨106345074572730040320, by decide,?_,by decide +kernel⟩
    rw [small_lift {5,7,13} ?_ (by decide +kernel)]
    · decide +kernel
    · intro p h
      have hp := nine_known p (by simp at h ⊢;omega)
      exact ⟨hp.1,hp.2,by simp at h;omega⟩
  · exact ⟨_,by decide,eight_count,by decide +kernel⟩
  · refine ⟨1826980530660612389572800675840,by decide,?_,by decide +kernel⟩
    rw [small_lift {5,7,13,17} ?_ (by decide +kernel)]
    · decide +kernel
    · intro p h
      have hp := nine_known p (by simp at h ⊢;omega)
      exact ⟨hp.1,hp.2,by simp at h;omega⟩
  · refine ⟨48806196831399124407683933730625498792251705262080,by decide,?_,by decide +kernel⟩
    rw [multi_lift {13,17,19} ?_ (by decide +kernel)]
    · decide +kernel
    · intro p h
      have hp := nine_known p (by simp at h ⊢;omega)
      exact ⟨hp.1,hp.2,by simp at h;omega⟩

/-- Evaluate sigma on odd squares by verified successive prime-power splits.
An insufficient fuel bound or a failed split returns zero. -/
lemma square_range (B offset len : ℕ) :
    let eval := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun t => if t=1 then 1 else 0)
      (fun _ r t => if t=1 then 1 else
        let p := t.minFac
        let a := ((List.range 8).find? (fun i => decide (¬ p^(i+1) ∣ t))).getD 0
        let d := t / p^a
        if p^a*d=t ∧ ¬ p ∣ d then (p^(2*a+1)-1)/(p-1) * r d else 0)
    let scan := fun (z u : ℕ) =>
      let E := 2*z^2-u
      let d := (u-1)%E+1
      decide (u ≠ 0 ∧ ¬(u < 2*z^2 ∧ 2*E+1 ≤ u ∧ d ∣ u ∧ u/d*z^2 < B))
    (List.range len).all (fun i =>
      let z := 2*(i+offset)+1
      scan z (eval 4 z)) = true →
    ∀ i, offset ≤ i → i < offset+len →
      scan (2*i+1) (σ 1 ((2*i+1)^2)) = true := by
  intro ev scan checks i hi hj
  have sound (k t : ℕ) (h : ev k t ≠ 0) : ev k t = σ 1 (t^2) := by
    induction k generalizing t with
    | zero =>
      change (if t=1 then 1 else 0) ≠ 0 at h
      split at h
      next ht => subst t; simp [ev]
      next => contradiction
    | succ k ih =>
      by_cases ht : t = 1
      · subst t; simp [ev]
      let p := t.minFac
      let a := ((List.range 8).find? (fun i => decide (¬ p^(i+1) ∣ t))).getD 0
      let d := t / p^a
      have e : ev (k+1) t = (if p^a*d=t ∧ ¬ p ∣ d then
          (p^(2*a+1)-1)/(p-1) * ev k d else 0) := by
        simp only [ev,if_neg ht]
        rfl
      rw [e] at h ⊢
      split at h
      next g =>
        rw [if_pos g,ih d (right_ne_zero_of_mul h)]
        have hp : p.Prime := Nat.minFac_prime ht
        have cp := hp.coprime_iff_not_dvd.mpr g.2
        have ee : t^2 = p^(2*a)*d^2 := by
          calc
            _ = (p^a*d)^2 := congrArg (·^2) g.1.symm
            _ = _ := by rw [mul_pow,← pow_mul,mul_comm a 2]
        rw [ee,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          ((cp.pow_left _).pow_right _),ArithmeticFunction.sigma_one_apply_prime_pow hp,
          Nat.geomSum_eq hp.two_le]
      next => contradiction
  have c := List.all_eq_true.mp checks (i-offset) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at c
  have cc := of_decide_eq_true c
  rw [←sound 4 _ cc.1]
  exact c

lemma geom_parity {p : ℕ} (op : Odd p) (a : ℕ) :
    Odd (∑ i ∈ range (a+1),p^i) ↔ Even a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,Nat.odd_add,ih]
    have hn : ¬ Even (p^(a+1)) := Nat.not_even_iff_odd.mpr (op.pow)
    simp [hn,Nat.even_add]

lemma odd_sum_square {n : ℕ} (on : Odd n) (os : Odd (σ 1 n)) :
    ∃ z : ℕ, n=z^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at on
  | one => exact ⟨1,by simp⟩
  | prime_pow p k hp hk =>
    have op := (Nat.odd_pow_iff hk.ne').mp on
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at os
    obtain ⟨a,ha⟩ := (geom_parity op k).mp os
    exact ⟨p^a,by rw [ha,pow_add,pow_two]⟩
  | coprime a b _ _ cp ha hb =>
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cp] at os
    obtain ⟨x,hx⟩ := ha (Nat.odd_mul.mp on).1 (Nat.odd_mul.mp os).1
    obtain ⟨y,hy⟩ := hb (Nat.odd_mul.mp on).2 (Nat.odd_mul.mp os).2
    exact ⟨x*y,by rw [mul_pow,hx,hy]⟩

lemma even_sum_block {n : ℕ} (pn : 0 < n) (es : Even (σ 1 n)) :
    ∃ p k v : ℕ, p.Prime ∧ 0 < k ∧ n=p^k*v ∧
      Even (σ 1 (p^k)) ∧ σ 1 n=σ 1 (p^k)*σ 1 v := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp at es
  | prime_pow p k hp hk => exact ⟨p,k,1,hp,hk,by simp,es,by simp⟩
  | coprime a b pa pb cp ha hb =>
    have e : σ 1 (a*b) = σ 1 a*σ 1 b :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cp
    rw [e,Nat.even_mul] at es
    rcases es with esa|esb
    · obtain ⟨p,k,v,hp,hk,hv,g,s⟩ := ha (by omega) esa
      refine ⟨p,k,v*b,hp,hk,by rw [hv,mul_assoc],g,?_⟩
      have c := cp.of_dvd_left (show v ∣ a from ⟨_,hv.trans (mul_comm _ _)⟩)
      rw [e,s,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c,mul_assoc]
    obtain ⟨p,k,v,hp,hk,hv,g,s⟩ := hb (by omega) esb
    refine ⟨p,k,v*a,hp,hk,by rw [mul_comm,hv,mul_assoc],g,?_⟩
    have c := cp.symm.of_dvd_left (show v ∣ b from ⟨_,hv.trans (mul_comm _ _)⟩)
    rw [e,s,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c]
    ring

/-- If an odd perfect number is w z^2, where w=p^k is the unique prime
power contributing an even divisor sum, the square determines w.
For u=sigma(z^2) and E=2 z^2-u we have u=w d and
u=(p-1) E+d, with 1 ≤ d ≤ E. Thus d is the least positive residue of u. -/
lemma recover {u z p w A : ℕ} (pu : 0 < u) (pa : 0 < A) (pp : 3 ≤ p)
    (form : w = A*(p-1)+1) (eq : (w+A)*u = 2*(w*z^2)) :
    let E := 2*z^2-u
    let d := (u-1)%E+1
    u < 2*z^2 ∧ 2*E+1 ≤ u ∧ d ∣ u ∧ u/d=w := by
  intro E d
  have pw : 0 < w := by omega
  have l : w*u < w*(2*z^2) := by
    rw [mul_left_comm w 2,← eq,add_mul]
    exact lt_add_of_pos_right _ (Nat.mul_pos pa pu)
  have l' := Nat.lt_of_mul_lt_mul_left l
  have ew : E*w = A*u := by
    dsimp [E]
    rw [Nat.sub_mul,mul_comm (2*z^2),mul_left_comm w 2,←eq,add_mul,mul_comm u,
      Nat.add_sub_cancel_left]
  have eu : w*((p-1)*E)+u = w*u := by
    calc
      _ = E*w*(p-1)+u := by ring
      _ = A*u*(p-1)+u := by rw [ew]
      _ = (A*(p-1)+1)*u := by ring
      _ = w*u := by rw [←form]
  have lt : (p-1)*E < u := Nat.lt_of_mul_lt_mul_left (by omega : w*((p-1)*E)<w*u)
  let b := u-(p-1)*E
  have pb : 0 < b := Nat.sub_pos_of_lt lt
  have wb : w*b=u := by dsimp [b]; rw [Nat.mul_sub];omega
  have eb : E=A*b := by
    apply Nat.mul_right_cancel pw
    rw [ew, mul_assoc, mul_comm b w,wb]
  have be : b ≤ E := by rw [eb];exact Nat.le_mul_of_pos_left _ pa
  have x : u=(p-1)*E+b := (Nat.add_sub_of_le lt.le).symm
  have ed : d=b := by
    have xu : u-1=(p-1)*E+(b-1) := by omega
    dsimp only [d]
    rw [xu,mul_comm (p-1) E,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : b-1<E)]
    omega
  rw [ed]
  exact ⟨l', by have := Nat.mul_le_mul_right E (show 2 ≤ p-1 by omega);omega, ⟨w,wb.symm.trans (mul_comm w b)⟩,
    Nat.div_eq_of_eq_mul_left pb wb.symm⟩

lemma odd_conditions {n : ℕ} (pn : n.Perfect) (on : Odd n) :
    ∃ z : ℕ, Odd z ∧ 3*z^2 ≤ n ∧
      let u := σ 1 (z^2)
      let E := 2*z^2-u
      let d := (u-1)%E+1
      u < 2*z^2 ∧ 2*E+1 ≤ u ∧ d ∣ u ∧ u/d*z^2=n := by
  have es : σ 1 n=2*n := (sigma_one_eq_sum_divisors n).trans
    ((Nat.perfect_iff_sum_divisors_eq_two_mul pn.2).mp pn)
  have sev : Even (σ 1 n) := even_iff_two_dvd.mpr ⟨_,es⟩
  obtain ⟨p,k,v,hp,hk,en,sv,eq⟩ := even_sum_block pn.2 sev
  have ov : Odd (σ 1 v) := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    have dv := mul_dvd_mul (even_iff_two_dvd.mp sv) (even_iff_two_dvd.mp ev)
    rw [←eq,es] at dv
    exact Nat.not_even_iff_odd.mpr on
      (even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv))
  rw [en,Nat.odd_mul] at on
  have op := (Nat.odd_pow_iff hk.ne').mp on.1
  have p3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp op
    omega
  obtain ⟨z,rfl⟩ := odd_sum_square on.2 ov
  have oz := (Nat.odd_pow_iff (by decide : 2≠0)).mp on.2
  have pw : 3 ≤ p^k := p3.trans (Nat.le_self_pow hk.ne' _)
  refine ⟨z,oz,by rw [en];exact Nat.mul_le_mul_right (z^2) pw,?_⟩
  dsimp only
  let A := ∑ i ∈ Finset.range k, p^i
  have w : p^k = A*(p-1)+1 := by
    have h := geom_sum_mul_add (p-1) k
    simp only [show p-1+1=p by omega] at h
    exact h.symm
  have pa : 0 < A := by
    by_contra! ha
    rw [Nat.eq_zero_of_le_zero ha] at w
    simp at w
    omega
  have pu : 0 < σ 1 (z^2) := ArithmeticFunction.sigma_pos 1 _
    (pow_ne_zero _ (by have := Nat.odd_iff.mp oz;omega))
  rw [es,en,ArithmeticFunction.sigma_one_apply_prime_pow hp,geom_sum_succ'] at eq
  obtain ⟨a,b,c,d⟩ := recover pu pa p3 w eq.symm
  exact ⟨a,b,c,by rw [d,en]⟩

set_option maxRecDepth 5500 in
set_option maxHeartbeats 6000000 in
lemma odd_floor {n : ℕ} (pn : n.Perfect) (on : Odd n) : 100000000 ≤ n := by
  by_contra! h
  obtain ⟨z,oz,hz,lu,hu,dv,en⟩ := odd_conditions pn on
  obtain ⟨i,hi⟩ := oz
  rw [show z=2*i+1 by omega] at hz lu hu dv en
  have hh : i < 2900 := by
    by_contra! bad
    have hh := Nat.pow_le_pow_left (show 5801 ≤ 2*i+1 by omega) 2
    omega
  have ck := square_range 100000000 0 2900 (by decide +kernel) i (Nat.zero_le _) hh
  have no := (of_decide_eq_true ck).2
  apply no
  exact ⟨lu,hu,dv,by rw [en];exact h⟩

open OMA.S_oeis_a212490_c2

/-- The even perfect numbers in the prefix supply Mersenne exponents.
Each remaining term contributes at least L to the doubled budget. -/
lemma supply {n L : ℕ} (av : (n : ENat) ≤ Set.encard {N : ℕ | Nat.Perfect N})
    (floor : ∀ t : ℕ, t.Perfect → Odd t → L ≤ 2*t) :
    ∃ V : Finset ℕ,
      V.card = ((Icc 1 n).filter (fun i => Even (perfectNum i))).card ∧ V.card ≤ n ∧
      (∀ p ∈ V, p.Prime ∧ (2^p-1).Prime) ∧
      (∏ p ∈ V, 2^p*(2^p-1)) * L^(n-V.card) ≤
        2^n * ∏ i ∈ Icc 1 n, perfectNum i := by
  let I := Icc 1 n
  let T := I.filter (fun i => Even (perfectNum i))
  have si : I.card=n := by simp [I,Nat.card_Icc]
  have ti : T ⊆ I := filter_subset _ _
  have bound (i : ℕ) (h : i ∈ I) (hf : (Set.ofPred Nat.Perfect).Finite) :
      i-1 < hf.toFinset.card := by
    have hh : (n : ENat) ≤ (Set.ofPred Nat.Perfect).encard := av
    rw [hf.encard_eq_coe_toFinset_card,ENat.natCast_le_natCast] at hh
    obtain ⟨a,b⟩ := mem_Icc.mp h
    omega
  have good (i : ℕ) (h : i ∈ I) : (perfectNum i).Perfect :=
    Nat.nth_mem _ (bound i h)
  have mono : StrictMonoOn perfectNum (↑I) := by
    intro i hi j hj lt
    have := (mem_Icc.mp (show i ∈ I from hi)).1
    exact Nat.nth_lt_nth' (by omega : i-1<j-1) (bound j hj)
  have eu (i : ℕ) (h : i ∈ T) :=
    even_perfect_euler (mem_filter.mp h).2 (good i (ti h))
  let q := fun i : ℕ => if h : i ∈ T then (eu i h).choose else 2
  have spec (i : ℕ) (h : i ∈ T) : 2 ≤ q i ∧ (2^(q i)-1).Prime ∧
      perfectNum i = 2^(q i-1)*(2^(q i)-1) := by
    dsimp [q]
    rw [dif_pos h]
    exact (eu i h).choose_spec
  have inj : Set.InjOn q (↑T) := by
    intro i hi j hj e
    exact mono.injOn (ti hi) (ti hj) (by rw [(spec i hi).2.2,(spec j hj).2.2,e])
  have card := card_image_of_injOn inj
  refine ⟨T.image q,card,card.le.trans ((card_le_card ti).trans_eq si),?_,?_⟩
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨lo,pr,_⟩ := spec i hi
    exact ⟨(Nat.prime_of_pow_sub_one_prime (by omega : q i ≠ 1) pr).2,pr⟩
  have pq : (∏ p ∈ T.image q,2^p*(2^p-1)) = ∏ i ∈ T,2*perfectNum i := by
    rw [prod_image inj]
    refine prod_congr rfl ?_
    intro i h
    obtain ⟨lo,_,e⟩ := spec i h
    rw [e,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ q i)]
  have pt : L^(n-T.card) ≤ ∏ i ∈ I \ T,2*perfectNum i := by
    rw [←si,←card_sdiff_of_subset ti,←prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro i h
    obtain ⟨hi,hx⟩ := mem_sdiff.mp h
    exact floor _ (good i hi) (Nat.not_even_iff_odd.mp (fun he => hx (mem_filter.mpr ⟨hi,he⟩)))
  change _ ≤ 2^n * ∏ i ∈ I, perfectNum i
  rw [card,pq,mul_comm]
  apply le_trans (Nat.mul_le_mul_right _ pt)
  rw [prod_sdiff (f:=fun i => 2*perfectNum i) ti,prod_mul_distrib,prod_const,si]

open OMA.S_oeis_a212490_c2

lemma halve {n m : ℕ} (hn : 1 ≤ n)
    (h : 2*m ≤ 2^n * ∏ i ∈ Icc 1 n,perfectNum i) :
    m ≤ 2^(n-1)*∏ i ∈ Icc 1 n,perfectNum i := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc,←pow_succ',Nat.sub_add_cancel hn]
  exact h

/-- The conjecture holds through 21 without a parity assumption. For larger n
it holds if at least ceil(n/3)+2 of the first n perfect numbers are even. -/
lemma supported {n : ℕ} (hn : 1 ≤ n)
    (av : (n : ENat) ≤ Set.encard {N : ℕ | Nat.Perfect N})
    (enough : n ≤ 21 ∨ n+6 ≤ 3*((Icc 1 n).filter fun i => Even (perfectNum i)).card) :
    ∃ m : ℕ, 1 < m ∧ solCount m = n ∧ m ≤ 2^(n-1)*∏ i ∈ Icc 1 n,perfectNum i := by
  obtain ⟨V,ct,sz,hv,price⟩ := supply (L:=200000000) av
    (fun t good odd => by have := odd_floor good odd;omega)
  suffices h : ∃ m : ℕ, 1 < m ∧ solCount m = n ∧
      2*m ≤ (∏ p ∈ V,2^p*(2^p-1))*200000000^(n-V.card) by
    obtain ⟨m,pm,cm,ub⟩ := h
    exact ⟨m,pm,cm,halve hn (ub.trans price)⟩
  by_cases lo : n ≤ 5
  · exact five_or_less hn lo V sz hv
  by_cases finite : n ≤ 21
  · have floor := lower_five V (n-V.card) (by omega) hv
    rw [Nat.add_sub_of_le sz] at floor
    have ex : ∃ m : ℕ, 1 < m ∧ solCount m = n ∧
        2*m ≤ 727145809044307968*200000000^(n-5) := by
      by_cases b : n ≤ 10
      · exact six_to_ten (by omega) b
      exact through_twenty_one (by omega) finite
    obtain ⟨m,pm,cm,ub⟩ := ex
    exact ⟨m,pm,cm,ub.trans floor⟩
  have dense := enough.resolve_left finite
  exact fractional (by omega) V sz hv (by rwa [ct])

/-- The exponents need not come from the first n perfect numbers. -/
lemma affordable {n : ℕ} (hn : 22 ≤ n) (S : Finset ℕ) (size : S.card=(n-4)/3)
    (hp : ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p)
    (budget : 5224452099780039094863348353559333273600000000 * (∏ p ∈ S,2^p*(2^p-1)) ≤
      2^n * ∏ i ∈ Icc 1 n, perfectNum i) :
    ∃ m : ℕ, 1 < m ∧ solCount m = n ∧ m ≤ 2^(n-1)*∏ i ∈ Icc 1 n,perfectNum i := by
  obtain ⟨m,pm,cm,b⟩ := ladder (by omega) (by omega) S size hp (n:=n)
  exact ⟨m,pm,cm,halve (by omega) (b.trans budget)⟩
end SigmaLifts

namespace OMA.R_oeis_a212490_c2_R1
open OMA.S_oeis_a212490_c2 Finset

/-- Shortage. There are fewer than k admissible exponents, even without a
size constraint. This case forces the set of even perfect numbers to be finite. -/
def H1 : Prop :=
  ∀ n : ℕ, 22 ≤ n → (n : ENat) ≤ Set.encard {N : ℕ | Nat.Perfect N} →
    3*((Icc 1 n).filter fun i => Even (perfectNum i)).card < n+6 →
    (¬ ∃ S : Finset ℕ, S.card=(n-4)/3 ∧
      ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p) →
    ∃ m : ℕ, 1 < m ∧ solCount m=n ∧ m ≤ 2^(n-1)*∏ i ∈ Icc 1 n,perfectNum i

/-- Size obstruction. There are enough exponents, but every such choice
exceeds the budget when paired with the largest of the three seeds. -/
def H2 : Prop :=
  ∀ n : ℕ, 22 ≤ n → (n : ENat) ≤ Set.encard {N : ℕ | Nat.Perfect N} →
    3*((Icc 1 n).filter fun i => Even (perfectNum i)).card < n+6 →
    (∃ S : Finset ℕ, S.card=(n-4)/3 ∧
      ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p) →
    (∀ S : Finset ℕ, S.card=(n-4)/3 →
      (∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p) →
      2^n * (∏ i ∈ Icc 1 n,perfectNum i) <
        5224452099780039094863348353559333273600000000 * ∏ p ∈ S,2^p*(2^p-1)) →
    ∃ m : ℕ, 1 < m ∧ solCount m=n ∧ m ≤ 2^(n-1)*∏ i ∈ Icc 1 n,perfectNum i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212490_c2.main := by
  intro h1 h2 n hn av
  by_cases hi : n ≤ 21
  · exact SigmaLifts.supported hn av (Or.inl hi)
  have hn' : 22 ≤ n := by omega
  by_cases few : 3*((Icc 1 n).filter fun i => Even (perfectNum i)).card < n+6
  · by_cases h : ∃ S : Finset ℕ, S.card=(n-4)/3 ∧
        ∀ p ∈ S, p.Prime ∧ (2^p-1).Prime ∧ 13 ≤ p
    · by_contra no
      apply no
      refine h2 n hn' av few h ?_
      intro S k ok
      exact lt_of_not_ge fun le => no (SigmaLifts.affordable hn' S k ok le)
    · exact h1 n hn' av few h
  exact SigmaLifts.supported hn av (Or.inr (le_of_not_gt few))
end OMA.R_oeis_a212490_c2_R1
