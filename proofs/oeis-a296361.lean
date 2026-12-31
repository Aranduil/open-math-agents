import OMAStatements.S_oeis_a296361

-- The rational Newton basis also handles the divisor sum before natural division.
open OMA.S_oeis_a296361 PowerSeries Finset

namespace A296361

-- B x j is the polynomial binomial (x+j choose j).
def B (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => B x j * (x+j+1) / (j+1)

lemma bin (n j : ℕ) : ((n+j).choose j : ℚ) = B n j := by
  induction j with
  | zero => simp [B]
  | succ j ih =>
    rw [B,← ih,Nat.add_succ,eq_div_iff (by positivity)]
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (n+j) j)
    push_cast at h
    exact h.symm.trans (mul_comm _ _)

def flag (d n : ℕ) := if d ∣ n then 1 else 0

def raw (i k : ℕ) :=
  ∑ d ∈ (Nat.gcd i k).divisors, d.totient * ((i+k)/d).choose (i/d)

-- Sum over divisors of i, keeping the dependence on n only in a polynomial
-- and the divisibility test. The highest binomial factor cancels i+k.
lemma splitU (i k : ℕ) (hi : 0 < i) : (raw i k : ℚ)/(i+k) =
    ∑ d ∈ range (i+1), if d ∣ i then
      (flag d k : ℚ) * d.totient * B (k/d) (i/d-1) / i else 0 := by
  rw [← sum_filter,Nat.filter_dvd_eq_divisors hi.ne']
  have t : (Nat.gcd i k).divisors = i.divisors.filter (· ∣ k) := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,(Nat.gcd_pos_of_pos_left k hi).ne',hi.ne']
  simp only [raw,Nat.cast_sum,Nat.cast_mul]
  rw [t,div_eq_mul_inv,sum_mul,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : d ∣ k
  · have u := (Nat.mem_divisors.mp hd).1
    have hd' := Nat.pos_of_dvd_of_pos u hi
    obtain ⟨m,rfl⟩ := u
    obtain ⟨l,rfl⟩ := h
    cases m with
    | zero => simp at hi
    | succ m =>
      rw [if_pos (dvd_mul_right _ _),flag,if_pos (dvd_mul_right _ _),← mul_add,
        Nat.mul_div_cancel_left _ hd',Nat.mul_div_cancel_left _ hd',Nat.add_comm _ l,
        bin,B,Nat.succ_sub_one]
      push_cast
      field_simp
      ring
  · simp [flag,h]

def weight (n : ℕ) : ℕ → ℕ
  | 2 => 120*(2*n+1)
  | 3 => 60*(3*n^2+3*n+2)
  | 4 => 5*(2*n+3)*(2*n+2)*(2*n+1)+30*(n+1)+60*flag 2 n
  | 5 => (n+1)*(n+2)*(n+3)*(n+4)+96*flag 5 n
  | _ => 120

-- Reducing n modulo 120 preserves the polynomial and both flags modulo 120.
lemma integral (i n : ℕ) (hi : i ≤ 6) : 120 ∣ weight n i := by
  have t : ∀ j : Fin 7, ∀ r : Fin 120, 120 ∣ weight r j := by decide +kernel
  have e := (Nat.mod_modEq n 120).symm
  have f (d : ℕ) (hd : d ∣ 120) : flag d n = flag d (n%120) := by
    simp [flag,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hd]
  apply Nat.modEq_zero_iff_dvd.mp
  refine Nat.ModEq.trans ?_ (Nat.modEq_zero_iff_dvd.mpr (t ⟨i,by omega⟩ ⟨n%120,by omega⟩))
  change weight n i ≡ weight (n%120) i [MOD 120]
  interval_cases i <;> simp only [weight,f 2 (by decide),f 5 (by decide)] <;> gcongr

lemma scaled (i n : ℕ) (hi : i ≤ 6) (hn : 2 ≤ n) :
    120 * U i (n*(6-i)) = weight n i := by
  by_cases hz : i = 0
  · subst i
    simp only [U,Nat.gcd_zero_left,zero_add,Nat.zero_div,Nat.choose_zero_right,
      mul_one,Nat.sum_totient,Nat.div_self (show 0 < n*(6-0) by omega)]
    rfl
  have s : (raw i (n*(6-i)) : ℚ) / (i+↑(n*(6-i))) = ↑(weight n i/120 : ℕ) := by
    rw [splitU _ _ (by omega),Nat.cast_div (integral i n hi) (by norm_num)]
    interval_cases i <;>
      simp [sum_range_succ,B,weight,show Nat.totient 3 = 2 by decide,
        show Nat.totient 4 = 2 by decide,show Nat.totient 5 = 4 by decide,
        show Nat.totient 6 = 2 by decide,flag,
        show 2 ∣ n*4 from dvd_mul_of_dvd_right (by decide) _,show 4 ∣ n*2 ↔ 2 ∣ n by omega] <;> first | contradiction | ring1 | split_ifs <;> ring
  have h : raw i (n*(6-i)) = weight n i / 120 * (i+n*(6-i)) := by
    exact_mod_cast (div_eq_iff (by positivity)).mp s
  change 120 * (raw i (n*(6-i))/(i+n*(6-i))) = _
  rw [h,Nat.mul_div_cancel _ (by omega),Nat.mul_div_cancel' (integral i n hi)]

lemma count (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = ↑(∑ i ∈ range 7, weight n i)/60 := by
  have H : 60 * a n = ∑ i ∈ range 7, weight n i := by
    rw [a,if_neg (by omega),← mul_assoc,show 60*2=120 by decide,mul_sum]
    exact sum_congr rfl fun i hi => scaled i n (by simp at hi; omega) hn
  rw [eq_div_iff (by norm_num),mul_comm]
  exact_mod_cast H

set_option maxHeartbeats 1800000 in
lemma recQ (n : ℕ) (hn : n > 11) : (a n : ℚ) =
    3*(a (n-1):ℚ)-2*a (n-2)-2*a (n-3)+3*a (n-4)-3*a (n-6)+2*a (n-7)+2*a (n-8)-3*a (n-9)+a (n-10) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+12 := ⟨n-12,by omega⟩
  have step (d k : ℕ) (hd : 0 < d) (hk : d ≤ k) : flag d (m+k) = flag d (m+(k-d)) := by
    conv => lhs; rw [show m+k = m+(k-d)+d by omega]
    simp [flag]
  simp (disch := omega) only [Nat.reduceSubDiff,count,sum_range_succ,sum_range_zero,weight]
  simp (disch := decide) only [step,Nat.reduceSub,Nat.add_zero]
  push_cast
  ring

end A296361

open A296361 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296361.main := by
  refine ⟨?_,fun n h => ?_⟩
  · unfold gf
    refine (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_
    ring_nf
    ext n
    by_cases h : n ≤ 11
    · interval_cases n <;>
        simp (disch := decide) [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,
          show a 0 = 0 by rfl,show a 1 = 2 by rfl,count] <;>
        norm_num [sum_range_succ,weight,flag]
    obtain _|n := n
    · omega
    simp (disch := omega) [coeff_succ_mul_X,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,
      if_pos,if_neg]
    have e := recQ (n+1) (by omega)
    simp at e
    linear_combination e
  · exact_mod_cast recQ n h
