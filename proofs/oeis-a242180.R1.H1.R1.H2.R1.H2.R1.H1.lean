import OMAReductions.R_oeis_a242180_R1_H1_R1_H2_R1_H2_R1

/-!
# A joint prime-factor bound for distinct partitions

For the strict partition number q(n), call a prime old if it divides any
earlier count. We bound the full part D(n) supported on primes at most n
OR old primes. For 4750 < n ≤ 10000 we certify
  288205646058427 * D(n)^2 < q(n),
with best possible integer multiplier, attained at n = 4896.
The weaker square bound holds from 3816 on in this range of computation,
and fails at 3815. Both estimates in R1 follow on the common interval.
We also certify the primitive prime assertion itself for 203 < n ≤ 10000.

We encode subset counts as coefficients in base 2^300. Only the first half
of the factors are multiplied successively. No pair of distinct parts above
5000 can contribute to a degree at most 10000, so the high block is a single
geometric sum. A single running product n! times all earlier counts tests
the union of the two sets of primes and yields the complementary cofactor.

Source https://oeis.org/A242180
The exponential weight, coefficient extraction and gcd argument adapt
@jdehorty's https://github.com/lefttosolve2/open-math-agents/pull/408225
proofs/oeis-a242180.R1.H1.R1.H2.R1.H1.lean on upstream main
(blob 032f51039873cc4cacb41d829e0fc4143d9d48a7). Its credits follow.
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113511
The packed partition computation extends the earlier A234615 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407869
-- Credit: @Genbox, @Bondyboy2001 and @Jwolf52
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/850fa185fce3cf1701e8082355e1313e8d7600fd/proofs/oeis-a234615.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000009.R3.lean

-/

namespace JointPartitionBound
open OMA.S_oeis_a242180 OMA.R_oeis_a242180_R1 Finset

private def radix : ℕ := 2^300

private def mask : ℕ := 2^(300*10001) - 1

private def packed : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let s := packed k
    (s + (s <<< (300*(k+1)))) &&& mask

private def highBlock : ℕ :=
  1 + (radix ^ 5001) * ((radix ^ 5000 - 1) / (radix - 1))

private def digit (i : ℕ) :=
  (((packed 5000 * highBlock) &&& mask) >>> (300*i)) % radix

private noncomputable def weight : ℝ := Real.exp (-(1/100))

private lemma geoBound (k : ℕ) :
    (∑ i ∈ Icc 1 k, weight^i) + 100*weight^k ≤ 100 := by
  have w : 101*weight ≤ 100 := by
    rw [weight,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/100)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left w (pow_nonneg (show 0 ≤ weight from (Real.exp_pos _).le) k)
    change weight^k * (101*weight) ≤ weight^k * 100 at h
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    linarith

private lemma expBound : Real.exp 200 < (2:ℝ)^300 := by
  have h : Real.exp 2 < (2:ℝ)^3 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  calc
    _ = Real.exp 2 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
    _ < ((2:ℝ)^3)^100 := pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide)
    _ = _ := by rw [← pow_mul]

-- This is a bound on all relevant subsets together.
theorem smallSubsets (k : ℕ) :
    ((Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 10000)).card < 2^300 := by
  let S := (Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 10000)
  have pos : 0 < weight := Real.exp_pos _
  have h : (S.card : ℝ)*Real.exp (-100) ≤ Real.exp 100 := by
    calc
      _ = ∑ _s ∈ S, Real.exp (-100) := by simp
      _ ≤ ∑ s ∈ S, ∏ i ∈ s, weight^i := by
        refine Finset.sum_le_sum fun s hs => ?_
        have lim : (∑ i ∈ s, i) ≤ 10000 := (mem_filter.mp hs).2
        have l : (((∑ i ∈ s, i) : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast lim
        rw [Finset.prod_pow_eq_pow_sum, weight, ← Real.exp_nat_mul,Real.exp_le_exp]
        linarith
      _ ≤ ∑ s ∈ (Icc 1 k).powerset, ∏ i ∈ s, weight^i := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun s _ _ => Finset.prod_nonneg (fun _ _ => pow_nonneg pos.le _))
      _ = ∏ i ∈ Icc 1 k, (1+weight^i) := (Finset.prod_one_add _).symm
      _ ≤ ∏ i ∈ Icc 1 k, Real.exp (weight^i) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ ≤ Real.exp 100 := by
        rw [← Real.exp_sum, Real.exp_le_exp]
        linarith [geoBound k, pow_nonneg pos.le k]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add,
    show (100:ℝ) + 100 = 200 by norm_num] at h
  have h' := h.trans_lt expBound
  change S.card < 2^300
  exact_mod_cast h'

private theorem readCoeff {α : Type} (s : Finset α) (w : α → ℕ)
    {b n : ℕ} (hb : 1 < b) (hs : (s.filter (fun x => w x ≤ 10000)).card < b)
    (hn : 0 < n) (hu : n ≤ 10000) :
    (∑ x ∈ s, b ^ w x) / b ^ n % b = (s.filter (fun x => w x = n)).card := by
  let lo := fun x => if w x < n then b ^ w x else 0
  let hi := fun x => if w x < n then 0 else b ^ (w x - n)
  have bp : 0 < b := by omega
  have splitSum : (∑ x ∈ s, b ^ w x) =
      (∑ x ∈ s, lo x) + b ^ n * (∑ x ∈ s, hi x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : w x < n
    · simp [lo, hi, h]
    · simp only [lo, hi, if_neg h, zero_add, ← Nat.pow_add, Nat.add_sub_of_le (not_lt.mp h)]
  have small : (∑ x ∈ s, lo x) < b ^ n := by
    calc
      _ ≤ ∑ x ∈ s, if w x ≤ 10000 then b ^ (n-1) else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold lo
        by_cases hx : w x < n
        · rw [if_pos hx,if_pos (by omega : w x ≤ 10000)]
          exact Nat.pow_le_pow_right bp (by omega)
        · rw [if_neg hx]; exact Nat.zero_le _
      _ = (s.filter (fun x => w x ≤ 10000)).card * b^(n-1) := by
        rw [← Finset.sum_filter]
        simp
      _ < b * b^(n-1) := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos bp)
      _ = b^n := by rw [Nat.mul_comm, ← Nat.pow_succ, show (n - 1).succ = n by omega]
  have high : ∀ x, hi x % b = if w x = n then 1 else 0 := by
    intro x
    rcases lt_trichotomy (w x) n with h | h | h
    · simp [hi, h, ne_of_lt h]
    · simp [hi, h, Nat.mod_eq_of_lt hb]
    · simp only [hi, if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  rw [splitSum, Nat.add_mul_div_left _ _ (Nat.pow_pos bp), Nat.div_eq_of_lt small,
    Nat.zero_add, Finset.sum_nat_mod]
  simp_rw [high]
  rw [Finset.sum_boole, Nat.cast_id, Nat.mod_eq_of_lt]
  apply lt_of_le_of_lt _ hs
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨mem, eq.le.trans hu⟩

private theorem packedForm (k : ℕ) :
    packed k = (∏ i ∈ Icc 1 k, (1 + radix^i)) % radix^10001 := by
  induction k with
  | zero =>
    rw [packed, Finset.Icc_eq_empty_of_lt (by decide), Finset.prod_empty]
    decide +kernel
  | succ k ih =>
    have shift (i : ℕ) : (2:ℕ)^(300*i) = radix^i := pow_mul _ _ _
    have mask (i m : ℕ) : (m &&& (2^(300*i)-1)) = m % radix^i := by
      rw [Nat.and_two_pow_sub_one_eq_mod, shift]
    rw [packed, show JointPartitionBound.mask = 2^(300*10001)-1 from rfl, mask, Nat.shiftLeft_eq, ih, shift (k+1), Finset.prod_Icc_succ_top (by omega)]
    rw [show ∀ x y : ℕ, x + x*y = x*(1+y) from fun x y => by ring]
    exact Nat.mod_mul_mod _ _ _

/-- The terms containing two large parts vanish in the quotient. -/
private theorem upper (b h k : ℕ) :
    (∏ i ∈ Icc 1 (h + k), (1 + b^i)) ≡
    (∏ i ∈ Icc 1 h, (1 + b^i)) *
      (1 + b^(h+1) * ∑ j ∈ range k, b^j) [MOD b^(2*h+1)] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.prod_Icc_succ_top (by omega), sum_range_succ]
    refine (ih.mul (Nat.ModEq.refl (1 + b^(h+k+1)))).trans ?_
    rw [mul_assoc]
    apply Nat.ModEq.mul_left
    have hcross : b ^ (2*h+1) ∣ (b^(h+1) * (∑ j ∈ range k, b^j)) * b^(h+k+1) := by
      rw [mul_right_comm, ← pow_add]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow b (by omega)) _
    let x := b^(h+1) * (∑ j ∈ range k, b^j)
    let y := b^(h+k+1)
    have hz : x * y ≡ 0 [MOD b^(2*h+1)] := Nat.modEq_zero_iff_dvd.mpr hcross
    have he : b^(h+1) * b^k = y := by
      rw [← pow_add, show h + 1 + k = h+k+1 by omega]
    rw [mul_add (b^(h+1)), he]
    change (1+x)*(1+y) ≡ 1+(x+y) [MOD b^(2*h+1)]
    rw [show (1+x)*(1+y) = 1+(x+y) + x*y by ring]
    simpa only [add_zero] using hz.add_left (1+(x+y))

private theorem upper_eq (b h : ℕ) (hb : 2 ≤ b) :
    (((∏ i ∈ Icc 1 h, (1 + b^i)) % b^(2*h+1)) *
     (1 + b^(h+1)*((b^h-1)/(b-1)))) % b^(2*h+1) =
    (∏ i ∈ Icc 1 (h+h), (1 + b^i)) % b^(2*h+1) := by
  rw [Nat.mod_mul_mod, ← Nat.geomSum_eq hb]
  exact (upper b h h).symm

private theorem mask_eq (i m : ℕ) : m &&& (2^(300*i)-1) = m % radix^i := by
  rw [Nat.and_two_pow_sub_one_eq_mod, show 2^(300*i) = radix^i from pow_mul _ _ _]

private theorem packedAll :
    ((packed 5000 * highBlock) &&& mask) =
      (∏ i ∈ Icc 1 10000, (1 + radix^i)) % radix^10001 := by
  rw [mask, mask_eq, packedForm, highBlock]
  have h := upper_eq radix 5000 (by decide +kernel)
  rw [show (2:ℕ)*5000+1=10001 by rfl, show (5000:ℕ)+1=5001 by rfl,
      show (5000:ℕ)+5000=10000 by rfl] at h
  exact h

private theorem digitMod (v b m n : ℕ) (hl : n < m) :
    (v % b^m) / b^n % b = v / b^n % b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ hl

private theorem q_digit (n : ℕ) (hn : 0 < n) (hl : n ≤ 10000) :
    q n = digit n := by
  rw [q_eq_subset_count n, powerset_sum_bounded n 10000 hl, digit, Nat.shiftRight_eq_div_pow,
    show (2:ℕ)^(300*n) = radix^n from pow_mul _ _ _, packedAll,
    digitMod _ radix _ _ (show n < 10001 by omega), Finset.prod_one_add]
  have e (t : Finset ℕ) : (∏ i ∈ t, radix^i) = radix^(∑ i ∈ t, i) :=
    Finset.prod_pow_eq_pow_sum t (fun i => i) radix
  simp_rw [e]
  exact (readCoeff _ (fun s => ∑ i ∈ s, i) (show 1 < radix by decide +kernel)
    (smallSubsets 10000) hn (by omega)).symm


/-- If a single gcd removes all common primes, the whole remaining
cofactor is free of primes of the comparison number. -/
private lemma noCommon (m b p : ℕ) (hp : p.Prime) (hd : p ∣ m / m.gcd b)
    (h : Nat.gcd (m / m.gcd b) (m.gcd b) = 1) : ¬p ∣ b := by
  intro hb
  have hm : p ∣ m := by
    refine hd.trans ⟨m.gcd b, ?_⟩
    rw [Nat.mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left m b)]
  have bad := Nat.dvd_gcd hd (Nat.dvd_gcd hm hb)
  rw [h] at bad
  exact hp.not_dvd_one bad


noncomputable def portion (m B : ℕ) :=
  ∏ p ∈ m.primeFactors with p ∣ B, p ^ m.factorization p

private theorem portion_eq (m b : ℕ) (hm : 0 < m)
    (h : Nat.gcd (m / m.gcd b) (m.gcd b) = 1) :
    portion m b = m.gcd b := by
  let d := m.gcd b
  have hd : d ∣ m := Nat.gcd_dvd_left _ _
  have he : d * (m / d) = m := Nat.mul_div_cancel' hd
  have dd : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hm).ne'
  have rr : m / d ≠ 0 := by
    intro e
    rw [e, mul_zero] at he
    exact hm.ne he
  have primes : m.primeFactors.filter (· ∣ b) = d.primeFactors := by
    ext p
    rw [mem_filter, Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hm', _⟩, hl⟩
      exact ⟨hp, Nat.dvd_gcd hm' hl, dd⟩
    · rintro ⟨hp, hd', _⟩
      exact ⟨⟨hp, hd'.trans hd, hm.ne'⟩,
        hd'.trans (Nat.gcd_dvd_right m b)⟩
  unfold portion
  rw [primes]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization dd).symm
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
  have nd : ¬p ∣ m / d := fun hr =>
    noCommon m b p prime hr h (dvd.trans (Nat.gcd_dvd_right _ _))
  have hm' : m.factorization p = d.factorization p := by
    calc
      _ = (d * (m/d)).factorization p := congrArg (fun x : ℕ => x.factorization p) he.symm
      _ = _ := by
        rw [Nat.factorization_mul dd rr, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  rw [hm']

private noncomputable def base (n : ℕ) := n.factorial * ∏ k ∈ range n, q k

private lemma base_next (n : ℕ) : base (n+1) = (n+1)*(base n * q n) := by
  rw [base, base, Nat.factorial_succ, Finset.prod_range_succ]
  ac_rfl

/-- All powers of small or previously occurring primes in q(n). -/
noncomputable def joint (n : ℕ) :=
  ∏ p ∈ (q n).primeFactors with p ≤ n ∨ p ∣ ∏ k ∈ range n, q k, p ^ (q n).factorization p

private lemma joint_eq (n : ℕ) : joint n = portion (q n) (base n) := by
  have he : (q n).primeFactors.filter (fun p => p ≤ n ∨ p ∣ ∏ k ∈ range n, q k) =
      (q n).primeFactors.filter (fun p => p ∣ base n) := by
    refine Finset.filter_congr fun p hp => ?_
    have pp := (Nat.mem_primeFactors.mp hp).1
    rw [base, pp.dvd_mul, pp.dvd_factorial]
  unfold joint portion
  rw [he]

private def screen (n m B : ℕ) : Bool :=
  let d := Nat.gcd m B
  if n ≤ 1375 then true else
    Nat.ble 2 (m/d) && Nat.beq (Nat.gcd (m/d) d) 1 &&
    (if n ≤ 3815 then (if n = 3815 then Nat.ble m (d^2) else true) else
      Nat.ble ((if n ≤ 4750 then 1 else 288205646058427)*d^2+1) m &&
      (if n = 4896 then Nat.ble m (288205646058428*d^2) else true))

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, B =>
    let m := digit i
    screen i m B && scan k (i+1) ((i+1)*(B*m))

set_option maxRecDepth 120000 in
set_option maxHeartbeats 20000000 in
private theorem checked : scan 10000 1 1 = true := by decide +kernel

private theorem screen_at (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10000) :
    screen n (q n) (base n) = true := by
  suffices aux : ∀ k i : ℕ, 1 ≤ i → i ≤ n → n < i+k →
      scan k i (base i) = true → screen n (q n) (base n) = true by
    have e : base 1 = 1 := by
      rw [base, Finset.prod_range_one, q_eq_subset_count]
      simp [Finset.filter_singleton]
    exact aux 10000 1 le_rfl hn (by omega) (by rw [e]; exact checked)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i hi hle flag h
    have d := q_digit i hi (hle.trans hu)
    rw [scan, ← d, Bool.and_eq_true, ← base_next] at h
    rcases h with ⟨h, h'⟩
    rcases eq_or_lt_of_le hle with he | hl
    · subst i
      exact h
    · exact ih (i+1) (by omega) hl (by omega) h'

private theorem cofactor (n : ℕ) (lo : 1375 < n) (hi : n ≤ 10000) :
    let m := q n
    let d := m.gcd (base n)
    2 ≤ m / d ∧ Nat.gcd (m / d) d = 1 := by
  have c := screen_at n (by omega) hi
  rw [screen, if_neg (not_le.mpr lo), Bool.and_eq_true, Bool.and_eq_true,
    Nat.ble_eq, Nat.beq_eq] at c
  exact c.1

private lemma evaluated (n : ℕ) (lo : 1375 < n) (hi : n ≤ 10000) :
    joint n = (q n).gcd (base n) := by
  obtain ⟨h,hg⟩ := cofactor n lo hi
  have ht := Nat.div_le_self (q n) ((q n).gcd (base n))
  rw [joint_eq, portion_eq _ _ (by omega) hg]

/-- A prime larger than the index, also absent from every earlier count. -/
theorem fresh_large (n : ℕ) (lo : 1375 < n) (hi : n ≤ 10000) :
    ∃ p : ℕ, p.Prime ∧ p ∣ q n ∧ n < p ∧ ∀ k : ℕ, k < n → ¬ p ∣ q k := by
  obtain ⟨h,hg⟩ := cofactor n lo hi
  let d := (q n).gcd (base n)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (show q n / d ≠ 1 from ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) h))
  have hnew := noCommon (q n) (base n) p hp hd hg
  rw [base, hp.dvd_mul, hp.dvd_factorial, not_or] at hnew
  have dm : q n / d ∣ q n := by
    refine ⟨d, ?_⟩
    rw [Nat.mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left (q n) (base n))]
  refine ⟨p, hp, hd.trans dm, lt_of_not_ge hnew.1, ?_⟩
  intro k hk dvd
  exact hnew.2 (dvd.trans (Finset.dvd_prod_of_mem q (Finset.mem_range.mpr hk)))

/-- The original primitive divisor conclusion on the whole finite prefix. -/
theorem primitiveThrough10000 (n : ℕ) (lo : 203 < n) (hi : n ≤ 10000) :
    ∃ p : ℕ, p.Prime ∧ p ∣ q n ∧ ∀ k : ℕ, k < n → ¬ p ∣ q k := by
  by_cases hl : n ≤ 1375
  · exact finite_prefix n lo hl
  obtain ⟨p,hp,hq,_,hf⟩ := fresh_large n (by omega) hi
  exact ⟨p,hp,hq,hf⟩

/-- The combined square bound cannot begin at 3815. -/
theorem obstruction : q 3815 ≤ joint 3815 ^ 2 := by
  have c := screen_at 3815 (by decide) (by decide)
  rw [screen, if_neg (by decide : ¬3815 ≤ 1375), Bool.and_eq_true,
    if_pos (by decide : 3815 ≤ 3815), if_pos rfl, Nat.ble_eq] at c
  rw [evaluated _ (by decide) (by decide)]
  exact c.2

theorem joint_bound (n : ℕ) (lo : 3815 < n) (hi : n ≤ 10000) :
    (if n ≤ 4750 then 1 else 288205646058427) * joint n ^ 2 < q n ∧
    (n = 4896 → q n ≤ 288205646058428 * joint n ^ 2) := by
  have c := screen_at n (by omega) hi
  rw [screen, if_neg (by omega : ¬ n ≤ 1375), Bool.and_eq_true,
      if_neg (not_le.mpr lo)] at c
  have pair := c.2
  rw [Bool.and_eq_true, Nat.ble_eq] at pair
  rw [evaluated n (by omega) hi]
  refine ⟨pair.1, fun he => ?_⟩
  have he' := pair.2
  rw [if_pos he, Nat.ble_eq] at he'
  exact he'

/-- Best integer coefficient for the union of the two prime sets. -/
theorem sharp : IsGreatest {c : ℕ | ∀ n : ℕ, 4750 < n → n ≤ 10000 →
    c * joint n ^ 2 < q n} 288205646058427 := by
  constructor
  · intro n lo hi
    simpa only [if_neg (not_le.mpr lo)] using (joint_bound n (by omega) hi).1
  · intro c hc
    by_contra! h
    have h1 := hc 4896 (by decide) (by decide)
    have h2 := (joint_bound 4896 (by decide) (by decide)).2 rfl
    exact (not_le_of_gt h1) (h2.trans (Nat.mul_le_mul_right _ h))

/-- The two estimates in the first reduction, on an extended interval. -/
theorem both (n : ℕ) (lo : 3815 < n) (hi : n ≤ 10000) :
    (∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p) ^ 2 < q n ∧
    (∏ p ∈ (q n).primeFactors with n < p ∧ p ∣ ∏ k ∈ range n, q k,
      p ^ (q n).factorization p) ^ 2 < q n := by
  have hy : joint n ^ 2 < q n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by split <;> decide :
      0 < if n ≤ 4750 then 1 else 288205646058427)) (joint_bound n lo hi).1
  have pos : 0 < joint n := by
    unfold joint
    refine prod_pos fun p hp => pow_pos ?_ _
    exact (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos
  have mono : ∀ s : Finset ℕ, s ⊆ (q n).primeFactors.filter
        (fun p => p ≤ n ∨ p ∣ ∏ k ∈ range n, q k) →
      (∏ p ∈ s, p ^ (q n).factorization p) ^ 2 < q n := by
    intro s hs
    exact lt_of_le_of_lt (Nat.pow_le_pow_left
      (Nat.le_of_dvd pos (prod_dvd_prod_of_subset _ _ _ hs)) _) hy
  constructor
  · apply mono
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h, Or.inl h'⟩
  · apply mono
    intro p hp
    obtain ⟨h,_,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h, Or.inr h'⟩

end JointPartitionBound

theorem OMA.solution : OMA.R_oeis_a242180_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact (JointPartitionBound.both n (by omega) (by omega)).1
