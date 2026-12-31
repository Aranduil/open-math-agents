import OMAReductions.R_oeis_a242180_R1_H1_R1_H2_R1

/-!
# Smooth parts of distinct partition counts

The exponential weight estimate below bounds the total number of subsets
of sum at most 72², giving a carry-free 216-bit counter. We extract the part
supported on primes up to the current index by two gcd tests. A parallel check
uses the product of all earlier counts to certify a new prime.

We use the subset count and prefix through 1375 from the imported R1.
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113511
The packed partition computation extends my A234615 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407869
-- Credit: @Genbox, @Bondyboy2001 and @Jwolf52
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/850fa185fce3cf1701e8082355e1313e8d7600fd/proofs/oeis-a234615.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000009.R3.lean
-/

namespace PartitionWindow
open OMA.S_oeis_a242180 OMA.R_oeis_a242180_R1 Finset

private def radix : ℕ := 2^216

private def packed : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let s := packed k
    (s + (s <<< (216*(k+1)))) &&& (2^(216*5001)-1)

private def digit (i : ℕ) := (packed 5000 >>> (216*i)) % radix

private noncomputable def weight : ℝ := Real.exp (-(1/72))

private lemma geoBound (k : ℕ) :
    (∑ i ∈ Icc 1 k, weight^i) + 72*weight^k ≤ 72 := by
  have w : 73*weight ≤ 72 := by
    rw [weight,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/72)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left w (pow_nonneg (show 0 ≤ weight from (Real.exp_pos _).le) k)
    change weight^k * (73*weight) ≤ weight^k * 72 at h
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    linarith

private lemma expBound : Real.exp 144 < (2:ℝ)^216 := by
  have h : Real.exp 2 < (2:ℝ)^3 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  calc
    _ = Real.exp 2 ^ 72 := by rw [← Real.exp_nat_mul]; norm_num
    _ < ((2:ℝ)^3)^72 := pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide)
    _ = _ := by rw [← pow_mul]

-- This is a bound on all relevant subsets together.
theorem smallSubsets (k : ℕ) :
    ((Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 5184)).card < 2^216 := by
  let S := (Icc 1 k).powerset.filter (fun s : Finset ℕ => (∑ i ∈ s, i) ≤ 5184)
  have pos : 0 < weight := Real.exp_pos _
  have h : (S.card : ℝ)*Real.exp (-72) ≤ Real.exp 72 := by
    calc
      _ = ∑ _s ∈ S, Real.exp (-72) := by simp
      _ ≤ ∑ s ∈ S, ∏ i ∈ s, weight^i := by
        refine Finset.sum_le_sum fun s hs => ?_
        have lim : (∑ i ∈ s, i) ≤ 5184 := (mem_filter.mp hs).2
        have l : (((∑ i ∈ s, i) : ℕ) : ℝ) ≤ 5184 := by exact_mod_cast lim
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
      _ ≤ Real.exp 72 := by
        rw [← Real.exp_sum, Real.exp_le_exp]
        linarith [geoBound k, pow_nonneg pos.le k]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add,
    show (72:ℝ) + 72 = 144 by norm_num] at h
  have h' := h.trans_lt expBound
  change S.card < 2^216
  exact_mod_cast h'

private theorem readCoeff {α : Type} (s : Finset α) (w : α → ℕ)
    {b n : ℕ} (hb : 1 < b) (hs : (s.filter (fun x => w x ≤ 5184)).card < b)
    (hn : 0 < n) (hu : n ≤ 5184) :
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
      _ ≤ ∑ x ∈ s, if w x ≤ 5184 then b ^ (n-1) else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        unfold lo
        by_cases hx : w x < n
        · rw [if_pos hx,if_pos (by omega : w x ≤ 5184)]
          exact Nat.pow_le_pow_right bp (by omega)
        · rw [if_neg hx]; exact Nat.zero_le _
      _ = (s.filter (fun x => w x ≤ 5184)).card * b^(n-1) := by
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
    packed k = (∏ i ∈ Icc 1 k, (1 + radix^i)) % radix^5001 := by
  induction k with
  | zero =>
    rw [packed, Finset.Icc_eq_empty_of_lt (by decide), Finset.prod_empty]
    decide +kernel
  | succ k ih =>
    have shift (i : ℕ) : (2:ℕ)^(216*i) = radix^i := pow_mul _ _ _
    have mask (i m : ℕ) : (m &&& (2^(216*i)-1)) = m % radix^i := by
      rw [Nat.and_two_pow_sub_one_eq_mod, shift]
    rw [packed, mask, Nat.shiftLeft_eq, ih, shift (k+1), Finset.prod_Icc_succ_top (by omega)]
    rw [show ∀ x y : ℕ, x + x*y = x*(1+y) from fun x y => by ring]
    exact Nat.mod_mul_mod _ _ _

private theorem digitMod (v b m n : ℕ) (hl : n < m) :
    (v % b^m) / b^n % b = v / b^n % b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [← Nat.pow_succ]
  exact Nat.pow_dvd_pow _ hl

private theorem q_digit (n : ℕ) (hn : 0 < n) (hl : n ≤ 5000) :
    q n = digit n := by
  rw [q_eq_subset_count n, powerset_sum_bounded n 5000 hl, digit, Nat.shiftRight_eq_div_pow,
    show (2:ℕ)^(216*n) = radix^n from pow_mul _ _ _, packedForm,
    digitMod _ radix _ _ (show n < 5001 by omega), Finset.prod_one_add]
  have e (t : Finset ℕ) : (∏ i ∈ t, radix^i) = radix^(∑ i ∈ t, i) :=
    Finset.prod_pow_eq_pow_sum t (fun i => i) radix
  simp_rw [e]
  exact (readCoeff _ (fun s => ∑ i ∈ s, i) (show 1 < radix by decide)
    (smallSubsets 5000) hn (by omega)).symm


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

noncomputable def smooth (m b : ℕ) :=
  ∏ p ∈ m.primeFactors with p ≤ b, p ^ m.factorization p

private theorem smooth_eq (m b : ℕ) (hm : 0 < m)
    (h : Nat.gcd (m / m.gcd b.factorial) (m.gcd b.factorial) = 1) :
    smooth m b = m.gcd b.factorial := by
  let d := m.gcd b.factorial
  have hd : d ∣ m := Nat.gcd_dvd_left _ _
  have he : d * (m / d) = m := Nat.mul_div_cancel' hd
  have dd : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hm).ne'
  have rr : m / d ≠ 0 := by
    intro e
    rw [e, mul_zero] at he
    exact hm.ne he
  have primes : m.primeFactors.filter (· ≤ b) = d.primeFactors := by
    ext p
    rw [mem_filter, Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hm', _⟩, hl⟩
      exact ⟨hp, Nat.dvd_gcd hm' (hp.dvd_factorial.mpr hl), dd⟩
    · rintro ⟨hp, hd', _⟩
      exact ⟨⟨hp, hd'.trans hd, hm.ne'⟩,
        hp.dvd_factorial.mp (hd'.trans (Nat.gcd_dvd_right m b.factorial))⟩
  unfold smooth
  rw [primes]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization dd).symm
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
  have nd : ¬p ∣ m / d := fun hr =>
    noCommon m b.factorial p prime hr h (dvd.trans (Nat.gcd_dvd_right _ _))
  have hm' : m.factorization p = d.factorization p := by
    calc
      _ = (d * (m/d)).factorization p := congrArg (fun x : ℕ => x.factorization p) he.symm
      _ = _ := by
        rw [Nat.factorization_mul dd rr, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  rw [hm']

private def screen (n m P F : ℕ) : Bool :=
  let g := Nat.gcd m P
  let d := Nat.gcd m F
  (if n ≤ 1375 then true else
    Nat.ble 2 (m/g) && Nat.beq (Nat.gcd (m/g) g) 1) &&
  (if n ≤ 2375 then true else
    Nat.ble 1 m && Nat.beq (Nat.gcd (m/d) d) 1 &&
    Nat.ble (29979*d^2+1) m &&
    (if n = 3815 then Nat.ble m (29980*d^2) else true))

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, i, P, F =>
    let m := digit i
    screen i m P F && scan k (i+1) (P*m) ((i+1)*F)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked : scan 5000 1 1 1 = true := by decide +kernel

private def earlier (f : ℕ → ℕ) (n : ℕ) := ∏ k ∈ range n, f k

private theorem screen_at (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 5000) :
    screen n (q n) (earlier q n) n.factorial = true := by
  suffices aux : ∀ k i : ℕ, 1 ≤ i → i ≤ n → n < i+k →
      scan k i (earlier q i) i.factorial = true → screen n (q n) (earlier q n) n.factorial = true by
    have e : earlier q 1 = 1 := by
      rw [earlier, Finset.prod_range_one, q_eq_subset_count]
      simp [Finset.filter_singleton]
    exact aux 5000 1 le_rfl hn (by omega) (by rw [e]; exact checked)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i hi hle flag h
    have d := q_digit i hi (hle.trans hu)
    rw [scan, ← d, Bool.and_eq_true] at h
    rcases h with ⟨h, h'⟩
    rcases eq_or_lt_of_le hle with he | hl
    · subst i
      exact h
    · apply ih (i+1) (by omega) hl (by omega)
      simpa only [earlier, Finset.prod_range_succ, Nat.factorial_succ] using h'

/-- A direct finite extension of the primitive-prime assertion itself. -/
theorem primitiveThrough5000 (n : ℕ) (lo : 203 < n) (hi : n ≤ 5000) :
    ∃ p : ℕ, p.Prime ∧ p ∣ q n ∧ ∀ k : ℕ, k < n → ¬ p ∣ q k := by
  by_cases hl : n ≤ 1375
  · exact finite_prefix n lo hl
  have c := screen_at n (by omega) hi
  rw [screen, Bool.and_eq_true, if_neg hl, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at c
  let P := earlier q n
  have big : 2 ≤ q n / (q n).gcd P := c.1.1
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show q n / (q n).gcd P ≠ 1 by omega)
  have dm : q n / (q n).gcd P ∣ q n := by
    refine ⟨(q n).gcd P, ?_⟩
    rw [Nat.mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left (q n) P)]
  refine ⟨p, hp, hd.trans dm, ?_⟩
  intro k hk dvd
  exact noCommon (q n) P p hp hd c.1.2
    (dvd.trans (Finset.dvd_prod_of_mem q (Finset.mem_range.mpr hk)))

/-- The integer factor 29979 is best possible even on the shorter
interval ending at 4750. The obstruction to 29980 is the index 3815. -/
theorem sharp (n : ℕ) (lo : 2375 < n) (hi : n ≤ 5000) :
    29979 * (smooth (q n) n)^2 < q n ∧
    (n = 3815 → q n ≤ 29980 * (smooth (q n) n)^2) := by
  have c := screen_at n (by omega) hi
  rw [screen, Bool.and_eq_true] at c
  have h := c.2
  rw [if_neg (not_le.mpr lo), Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨hp, hg⟩, hb⟩, he⟩ := h
  rw [smooth_eq (q n) n hp hg]
  refine ⟨hb, ?_⟩
  intro e
  rw [if_pos e] at he
  exact Nat.ble_eq.mp he

end PartitionWindow

open OMA.S_oeis_a242180 PartitionWindow

theorem OMA.solution : OMA.R_oeis_a242180_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi
  have h := (sharp n lo (by omega)).1
  change (smooth (q n) n)^2 < q n
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 29979)) h
