import OMAReductions.R_mo_303516_R1_H1_R1
import Mathlib

-- Reduction mo-303516.R1.H1.R1.H3.R1
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/303516

namespace OMA.R_mo_303516_R1_H1_R1_H3_R1
open Finset Real

/-- First term of Legendre's formula, summed in logarithmic form. -/
lemma floor_sum (n : ℕ) :
    ∑ p ∈ n.primesLE, (↑(n / p) : ℝ) * log p ≤ n * log n := by
  have hfac := (Nat.factorial_pos n).ne'
  have incl : n.primesLE ⊆ n.factorial.primeFactors := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos le,hfac⟩
  have ex (p : ℕ) (hp : p ∈ n.primesLE) : n/p ≤ n.factorial.factorization p := by
    have pr := (Nat.mem_primesLE.mp hp).2
    rw [Nat.factorization_factorial pr (by omega : Nat.log p n < Nat.log p n + 2)]
    simpa using (sum_le_sum_of_subset (f:=fun i : ℕ => n / p^i)
      (show {1} ⊆ Ico 1 (Nat.log p n + 2) by simp))
  have cmp : (∏ p ∈ n.primesLE, p^(n/p)) ≤ n^n := by
    calc
      _ ≤ ∏ p ∈ n.primesLE, p ^ n.factorial.factorization p := by
        apply prod_le_prod (by intros; omega)
        intro p hp
        exact Nat.pow_le_pow_right (Nat.mem_primesLE.mp hp).2.pos (ex p hp)
      _ ≤ ∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p := by
        apply prod_le_prod_of_subset_of_one_le incl (by intros; omega)
        intro p hp _
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      _ = n.factorial := (Nat.prod_primeFactors_pow_factorization hfac).symm
      _ ≤ n ^ n := Nat.factorial_le_pow n
  have pos (p : ℕ) (h : p ∈ n.primesLE) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
  have h := Real.log_le_log (prod_pos (fun p hp => pow_pos (pos p hp) (n/p)))
    (show (∏ p ∈ n.primesLE, (p:ℝ)^(n/p)) ≤ (n:ℝ)^n by exact_mod_cast cmp)
  rw [log_prod (fun p hp => (pow_pos (pos p hp) (n/p)).ne')] at h
  simpa only [Real.log_pow] using h

lemma weight (n : ℕ) (hn : 0<n) :
    ∑ p ∈ n.primesLE, log p / p ≤ log n + log 4 := by
  have aux := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (n:ℝ) by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at aux
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ n.primesLE, ((↑(n/p):ℝ)*log p + log p) := by
      apply sum_le_sum
      intro p hp
      have pr := (Nat.mem_primesLE.mp hp).2
      have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
      have dv : (n:ℝ) ≤ ((n/p:ℕ)+1 : ℝ)*p := by
        exact_mod_cast (show n ≤ (n/p+1)*p by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n pr.pos
          rw [Nat.add_mul, one_mul, Nat.mul_comm (n/p)]; omega)
      rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ)<p)]
      nlinarith only [mul_le_mul_of_nonneg_right dv (log_nonneg pp.le)]
    _ ≤ _ := by rw [sum_add_distrib]; linarith [floor_sum n]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma start_weight :
    (49:ℝ)/8 * log 2 ≤ ∑ p ∈ Nat.primesLE 256, log p / p := by
  have num : (2:ℕ)^25088 ≤ ∏ p ∈ Nat.primesLE 256, p^(4096/p) := by decide +kernel
  have pos (p : ℕ) (hp : p ∈ Nat.primesLE 256) : (1:ℝ) < p := by
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have h := Real.log_le_log (by positivity : (0:ℝ)<2^25088)
    (show (2:ℝ)^25088 ≤ ∏ p ∈ Nat.primesLE 256, (p:ℝ)^(4096/p) by exact_mod_cast num)
  rw [Real.log_pow, Real.log_prod (fun p hp =>
    (pow_pos (lt_trans zero_lt_one (pos p hp)) (4096/p)).ne')] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<4096 by norm_num)
  rw [mul_sum]
  have e : (4096:ℝ)*(49/8*log 2) = ↑(25088:ℕ)*log 2 := by norm_num; ring
  rw [e]
  refine h.trans (sum_le_sum fun p hp => ?_)
  have hi := pos p hp
  have d : (↑(4096/p:ℕ):ℝ)*p ≤ 4096 := by exact_mod_cast Nat.div_mul_le_self 4096 p
  rw [Real.log_pow, ← mul_div_assoc, le_div_iff₀ (by linarith : (0:ℝ)<p)]
  nlinarith only [mul_le_mul_of_nonneg_right d (log_nonneg hi.le)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma start_product :
    ∑ p ∈ Nat.primesLE 256, log ((p:ℝ)/(p-1)) ≤ log 10 := by
  have num : (∏ p ∈ Nat.primesLE 256, p) ≤ 10 * ∏ p ∈ Nat.primesLE 256, (p-1) :=
    by decide +kernel
  have lt (p : ℕ) (hp : p ∈ Nat.primesLE 256) : 0 < (p:ℝ)-1 :=
    sub_pos.mpr (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
  have pos (p : ℕ) (hp : p ∈ Nat.primesLE 256) : 0 < (p:ℝ)/(p-1) :=
    div_pos (by linarith [lt p hp]) (lt p hp)
  rw [← log_prod (fun p hp => (pos p hp).ne')]
  apply log_le_log (prod_pos pos)
  rw [prod_div_distrib, div_le_iff₀ (prod_pos lt)]
  have eq : (∏ p ∈ Nat.primesLE 256, ((p:ℝ)-1)) =
      ↑(∏ p ∈ Nat.primesLE 256, (p-1)) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.mem_primesLE.mp hp).2.one_lt.le, Nat.cast_one]
  rw [eq, ← Nat.cast_prod]
  exact_mod_cast num

lemma step_log {x y a u : ℝ} (hx : 0<x) (hy : x ≤ y) (ha : a ≤ x) :
    log (3*x) + a/x + u/y ≤ log (3*y) + (a+u)/y := by
  have py := hx.trans_le hy
  rw [log_mul (by norm_num : (3:ℝ) ≠ 0) hx.ne',log_mul (by norm_num : (3:ℝ) ≠ 0) py.ne']
  have logcmp := log_le_sub_one_of_pos (div_pos hx py)
  rw [log_div hx.ne' py.ne'] at logcmp
  have inc : a/x - a/y ≤ 1 - x/y := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hy)]
  rw [add_div]
  linarith

lemma start_log :
    log 10 ≤ log (3*log 256) - 1 +
      ((49:ℝ)/8*log 2-log 4) / log 256 - 1/256 := by
  have h := Real.log_two_gt_d9
  have h256 : log 256 = 8 * log 2 := by
    rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]; norm_num
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have hq : ((49:ℝ)/8*log 2-log 4) / log 256 = 33/64 := by
    rw [h4,h256]
    apply (div_eq_iff (by linarith : 8*log 2 ≠ 0)).mpr
    ring
  rw [hq]
  have y : 0 < log 256 := by linarith
  have r := log_le_sub_one_of_pos (show 0 < (10:ℝ)*3/(2*(3*log 256)) by positivity)
  have f : (10:ℝ)*3/(2*(3*log 256)) ≤ 91/100 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(3*log 256))]
    linarith
  rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by positivity)] at r
  linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]

lemma next_mass (n : ℕ) (hn : 256 ≤ n) :
    ∃ u : ℝ,
    (∑ p ∈ (n+1).primesLE, log p / p) = (∑ p ∈ n.primesLE, log p / p) + u ∧
    (∑ p ∈ (n+1).primesLE, log ((p:ℝ)/(p-1))) ≤
    (∑ p ∈ n.primesLE, log ((p:ℝ)/(p-1))) + u / log (n+1:ℝ) +
      (1/(n:ℝ)-1/(n+1:ℝ)) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  rw [Nat.primesLE_succ]
  split
  · have out : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    rw [sum_insert out, sum_insert out, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    refine ⟨log (n+1:ℝ)/(n+1:ℝ), add_comm _ _, ?_⟩
    have lg : 0 < log (n+1:ℝ) := log_pos (by linarith)
    have e : log (n+1:ℝ)/(n+1:ℝ)/log (n+1:ℝ) = 1/(n+1:ℝ) := by field_simp
    have ne : (n:ℝ) ≠ 0 := by linarith
    have pp : (0:ℝ) < n := by linarith
    have est := log_le_sub_one_of_pos (show 0 < (n+1:ℝ)/n by positivity)
    rw [add_div, div_self ne] at est ⊢
    rw [e]
    linarith
  · refine ⟨0,by ring,?_⟩
    have h : (1:ℝ)/(n+1) ≤ 1/n := one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [zero_div]
    linarith

/-- Abel summation with the unused part of the factorial bound
retained at each successive integer. -/
lemma mertens_aux (n : ℕ) (hn : 256 ≤ n) :
    (∑ p ∈ n.primesLE, log ((p:ℝ)/(p-1))) ≤ log (3*log n) - 1 +
      ((∑ p ∈ n.primesLE, log p / p) - log 4) / log n - 1/n := by
  induction n, hn using Nat.le_induction with
  | base =>
    push_cast
    refine start_product.trans (start_log.trans ?_)
    have h := div_le_div_of_nonneg_right (sub_le_sub start_weight (le_refl (log 4)))
      (log_nonneg (show (1:ℝ) ≤ 256 by norm_num))
    linarith
  | succ n hn ih =>
    obtain ⟨u,e,s⟩ := next_mass n hn
    have one : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have h := step_log (log_pos one) (log_le_log (by linarith : (0:ℝ)<n)
      (by linarith : (n:ℝ) ≤ n+1))
      (sub_le_iff_le_add.mpr (weight n (by omega))) (u:=u)
    rw [e,Nat.cast_add,Nat.cast_one,add_sub_right_comm _ u (log 4)]
    linarith

lemma mertens (n : ℕ) (hn : 256 ≤ n) :
    (∑ p ∈ n.primesLE, log ((p:ℝ)/(p-1))) ≤ log (3*log n) := by
  have one : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have aux : ((∑ p ∈ n.primesLE, log p / p) - log 4) / log n ≤ 1 :=
    (div_le_one (log_pos one)).mpr (sub_le_iff_le_add.mpr (weight n (by omega)))
  linarith [mertens_aux n hn, show 0 ≤ 1/(n:ℝ) by positivity]

lemma compare_logs {m n : ℕ} (hm : 0 < m) (odd : Odd m) (hn : 2 ≤ n) :
    log (2*(m:ℝ)/m.totient) ≤
      (∑ p ∈ n.primesLE, log ((p:ℝ)/(p-1))) +
      ((m.primeFactors.card:ℝ)+1-n.primesLE.card)*log (((n:ℝ)+1)/n) := by
  let S := insert 2 m.primeFactors
  have out : 2 ∉ m.primeFactors := fun h => odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have ispr (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases mem_insert.mp hp with rfl|h
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors h
  have pos (p : ℕ) (hp : p ∈ m.primeFactors) : (1:ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have phi := Nat.totient_mul_prod_primeFactors m
  have lat : (m.totient:ℝ) * ∏ p ∈ m.primeFactors, (p:ℝ) =
      (m:ℝ) * ∏ p ∈ m.primeFactors, ((p:ℝ)-1) := by
    have eq : (∏ p ∈ m.primeFactors, ((p:ℝ)-1)) = ↑(∏ p ∈ m.primeFactors, (p-1)) := by
      rw [Nat.cast_prod]
      apply prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le,Nat.cast_one]
    rw [eq, ← Nat.cast_prod]
    exact_mod_cast phi
  have pp : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have eq : (∑ p ∈ S, log ((p:ℝ)/(p-1))) = log (2*(m:ℝ)/m.totient) := by
    rw [← log_prod]
    · rw [prod_insert out,prod_div_distrib]
      have hd := prod_pos (s:=m.primeFactors) (f:=fun p : ℕ => (p:ℝ)-1)
        (fun p hp => sub_pos.mpr (pos p hp))
      congr 1
      norm_num
      field_simp
      linarith
    · intro p hp
      have gt : (1:ℝ)<p := by exact_mod_cast (ispr p hp).one_lt
      exact div_ne_zero (by linarith) (by linarith)
  let f (p : ℕ) := log ((p:ℝ)/(p-1))
  let c := log (((n:ℝ)+1)/n)
  have nn : (1:ℝ)<n := by exact_mod_cast (show 1 < n by omega)
  have pn : (0:ℝ)<n := by linarith
  have sub : ∑ p ∈ S, (f p - c) ≤ ∑ p ∈ n.primesLE, (f p - c) := by
    calc
      _ ≤ ∑ p ∈ S ∩ n.primesLE, (f p - c) := by
        apply neg_le_neg_iff.mp
        rw [← sum_neg_distrib,← sum_neg_distrib]
        apply sum_le_sum_of_subset_of_nonneg inter_subset_left
        intro p hp hout
        have gt : (n:ℝ)+1 ≤ p := by
          have : ¬p≤n := fun h => hout (mem_inter.mpr ⟨hp,Nat.mem_primesLE.mpr ⟨h,ispr p hp⟩⟩)
          exact_mod_cast Nat.succ_le_of_lt (not_le.mp this)
        have hi : (1:ℝ) < p := by linarith
        apply neg_nonneg.mpr
        apply sub_nonpos.mpr
        apply log_le_log (div_pos (by linarith) (by linarith))
        rw [div_le_div_iff₀ (by linarith) pn]
        nlinarith
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg inter_subset_right
        intro p hp _
        have le : (p:ℝ) ≤ n := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
        have hi : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
        apply sub_nonneg.mpr
        apply log_le_log (by positivity)
        rw [div_le_div_iff₀ pn (by linarith)]
        nlinarith
  have card : S.card = m.primeFactors.card+1 := card_insert_of_notMem out
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one] at sub
  unfold f c at sub
  linarith

lemma at_least_21 {m : ℕ} (hm : 0 < m) (odd : Odd m) (big : 4*m.totient ≤ m) :
    21 ≤ m.primeFactors.card := by
  by_contra! sm
  have c : (Nat.primesLE 73).card = 21 := by decide +kernel
  have h := compare_logs hm odd (by decide : 2 ≤ 73)
  rw [c] at h
  have hsmall : (m.primeFactors.card:ℝ)+1 - ↑(21:ℕ) ≤ 0 := by
    have : (m.primeFactors.card:ℝ) ≤ 20 := by exact_mod_cast (show m.primeFactors.card ≤ 20 by omega)
    push_cast
    linarith
  have hh := mul_nonpos_of_nonpos_of_nonneg hsmall (log_nonneg
    (show 1 ≤ (((73:ℕ):ℝ) + 1)/73 by norm_num))
  have mul : (∏ p ∈ Nat.primesLE 73, p) < 8 * ∏ p ∈ Nat.primesLE 73, (p-1) :=
    by decide +kernel
  have top : (∑ p ∈ Nat.primesLE 73, log ((p:ℝ)/(p-1))) < log 8 := by
    have lt (p : ℕ) (hp : p ∈ Nat.primesLE 73) : 0 < (p:ℝ)-1 :=
      sub_pos.mpr (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
    have pos (p : ℕ) (hp : p ∈ Nat.primesLE 73) : 0 < (p:ℝ)/(p-1) :=
      div_pos (by linarith [lt p hp]) (lt p hp)
    rw [← log_prod (fun p hp => (pos p hp).ne')]
    apply log_lt_log (prod_pos pos)
    rw [prod_div_distrib, div_lt_iff₀ (prod_pos lt)]
    have eq : (∏ p ∈ Nat.primesLE 73, ((p:ℝ)-1)) =
        ↑(∏ p ∈ Nat.primesLE 73, (p-1)) := by
      rw [Nat.cast_prod]
      apply prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.mem_primesLE.mp hp).2.one_lt.le, Nat.cast_one]
    rw [eq, ← Nat.cast_prod]
    exact_mod_cast mul
  have pos : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have bot : log 8 ≤ log (2*(m:ℝ)/m.totient) := by
    apply log_le_log (by norm_num)
    rw [le_div_iff₀ pos]
    linarith [show 4*(m.totient:ℝ) ≤ m by exact_mod_cast big]
  push_cast at h hh
  linarith

/-- An explicit logarithmic estimate using only the number of
distinct prime factors, even when those primes are very large. -/
theorem ratio_bound {m : ℕ} (hm : 0 < m) (odd : Odd m) (many : 16 ≤ m.primeFactors.card) :
    5*(m:ℝ) ≤ 8*m.totient*log (16*(m.primeFactors.card:ℝ)) := by
  let n := 16*m.primeFactors.card
  have hn : 256 ≤ n := by unfold n; omega
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have pn : (0:ℝ) < n := by linarith
  have card : (1:ℝ) ≤ n.primesLE.card := by
    exact_mod_cast (show 1 ≤ n.primesLE.card from card_pos.mpr
      ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩)
  have hi : (1:ℝ) ≤ ((n:ℝ)+1)/n := by rw [le_div_iff₀ pn]; linarith
  have tail : ((m.primeFactors.card:ℝ)+1-n.primesLE.card)*log (((n:ℝ)+1)/n) ≤ 1/16 := by
    have e : (n:ℝ) = 16*(m.primeFactors.card:ℝ) := by unfold n; push_cast; rfl
    calc
      _ ≤ (m.primeFactors.card:ℝ)*log (((n:ℝ)+1)/n) :=
        mul_le_mul_of_nonneg_right (by linarith) (log_nonneg hi)
      _ ≤ (m.primeFactors.card:ℝ)*((((n:ℝ)+1)/n)-1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by linarith)) (by positivity)
      _ ≤ _ := by
        rw [add_div,div_self pn.ne']
        field_simp
        linarith
  have phi : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have lp := log_pos hn'
  have pos : (0:ℝ) < 2*m/m.totient := by positivity
  have y : (0:ℝ) < 3*log n := by positivity
  have z := log_le_sub_one_of_pos (div_pos y pos)
  rw [log_div y.ne' pos.ne'] at z
  have small : 15/16 ≤ (3*log n)/(2*m/m.totient) := by
    linarith [mertens n hn,compare_logs hm odd (by omega : 2 ≤ n)]
  rw [le_div_iff₀ pos] at small
  have main : 5*(m:ℝ) ≤ 8*m.totient*log n := by
    field_simp at small
    linarith
  simpa [n] using main

-- Credit: @Topgrace
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-303516.R1.H1.R1.H2.lean (via LTS Wiki)
lemma two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

/-- A prime in a shifted integer lifts to a positive witness.
The multiplier g need not be coprime to the shift or to p. -/
lemma lift_shift {g a b d p : ℕ} (hg : 0 < g) (dv : d ∣ b)
    (hp : p.Prime) (ds : p ∣ a+b/d) (lt : a < (p-1)*(b/d)) :
    ∃ n : ℕ, 0 < n ∧ g*a+n ∣ g*b*n.totient := by
  let c := b/d
  let n := g*((p-1)*c-a)
  have np : 0 < n := mul_pos hg (Nat.sub_pos_of_lt lt)
  have aux : (p-1)*c-a = p*c-(a+c) := by
    rw [Nat.sub_mul,one_mul]
    omega
  have pn : p ∣ n :=
    dvd_mul_of_dvd_right (by rw [aux]; exact Nat.dvd_sub (dvd_mul_right p c) ds) g
  have dn := Nat.totient_dvd_of_dvd pn
  rw [Nat.totient_prime hp] at dn
  refine ⟨n,np,?_⟩
  have sum : g*a+n = g*((p-1)*c) := by
    unfold n
    rw [← Nat.mul_add,Nat.add_sub_of_le lt.le]
  rw [sum,mul_assoc g b,mul_comm b]
  exact Nat.mul_dvd_mul_left g (Nat.mul_dvd_mul dn (Nat.div_dvd_of_dvd dv))

/-- The finite band, in the form suited to the existing shifted-prime sieve. -/
def H1 : Prop := ∀ a b : ℕ, a.Coprime b → Odd a → 2^21 ∣ b →
    4*b ≤ a → a < 16*b →
    ∃ d p : ℕ, 0 < d ∧ d ∣ b ∧ p.Prime ∧ p ∣ a+b/d ∧ a < (p-1)*(b/d)

/-- Above the band the available powers of two grow exponentially
with a/b. The statement involves no totient function. -/
def H2 : Prop := ∀ a b w : ℕ, a.Coprime b → Odd a → 0 < b → 21 ≤ w →
    2^w ∣ b → 16*b ≤ a → 5*(a:ℝ) ≤ 8*b*log (16*(w:ℝ)) →
    ∃ d p : ℕ, 0 < d ∧ d ∣ b ∧ p.Prime ∧ p ∣ a+b/d ∧ a < (p-1)*(b/d)

open private OMA.R_mo_303516_R1.prime_witness from OMAReductions.R_mo_303516_R1

theorem main : H1 → H2 → OMA.R_mo_303516_R1_H1_R1.H3 := by
  intro small large m hm odd _ big _ _ _ test
  have pm : 0 < m := by omega
  have pf := Nat.totient_pos.mpr pm
  let g := m.gcd m.totient
  let a := m/g
  let b := m.totient/g
  let w := m.primeFactors.card
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ pm
  have gd : g ∣ m := Nat.gcd_dvd_left _ _
  have gf : g ∣ m.totient := Nat.gcd_dvd_right _ _
  have ma : g*a = m := Nat.mul_div_cancel' gd
  have fb : g*b = m.totient := Nat.mul_div_cancel' gf
  have pb : 0 < b := Nat.pos_of_mul_pos_left (fb.symm ▸ pf : 0 < g*b)
  have cp : a.Coprime b := Nat.coprime_div_gcd_div_gcd pg
  have oa : Odd a := odd.of_dvd_nat (Nat.div_dvd_of_dvd gd)
  have count : 21 ≤ w := at_least_21 pm odd big
  have dv : 2^w ∣ b := by
    apply ((Nat.coprime_two_left.mpr (odd.of_dvd_nat gd)).pow_left w).dvd_of_dvd_mul_left
    rw [fb]
    exact two_power odd le_rfl
  have lo : 4*b ≤ a := by
    apply le_of_mul_le_mul_left _ pg
    rw [mul_left_comm,ma,fb]
    exact big
  have found : ∃ d p : ℕ, 0 < d ∧ d ∣ b ∧ p.Prime ∧ p ∣ a+b/d ∧ a < (p-1)*(b/d) := by
    by_cases band : a < 16*b
    · exact small a b cp oa ((pow_dvd_pow 2 count).trans dv) lo band
    apply large a b w cp oa pb count dv (by omega)
    have h : 5*(m:ℝ) ≤ 8*m.totient*log (16*(w:ℝ)) :=
      ratio_bound pm odd (show 16 ≤ w by omega)
    have ma' : (m:ℝ) = (g:ℝ)*a := by exact_mod_cast ma.symm
    have fb' : (m.totient:ℝ) = (g:ℝ)*b := by exact_mod_cast fb.symm
    rw [ma',fb'] at h
    apply le_of_mul_le_mul_left _ (show 0 < (g:ℝ) by positivity)
    linarith
  obtain ⟨d,p,_,db,pr,ds,lt⟩ := found
  obtain ⟨n,pos,good⟩ := lift_shift pg db pr ds lt
  rw [ma,fb] at good
  refine ⟨n,pos,?_,good⟩
  intro hn
  have e := (OMA.R_mo_303516_R1.prime_witness hn).mp good
  exact test (m+n) e (by omega) (by simpa using hn)

end OMA.R_mo_303516_R1_H1_R1_H3_R1
