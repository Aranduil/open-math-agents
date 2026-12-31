import OMAReductions.R_mo_338963_R1_H2_R1

-- Reduction mo-338963.R1.H2.R1.H2.R1 of step mo-338963.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_mo_338963_R1_H2_R1_H2_R1

open Finset OMA.R_mo_338963_R1

/- For an index t in the lower half, compare X₃(t) and X₃(n-t) to the
hook at t and its two successors. The two sides of the third row are
different, so the arithmetic near each endpoint is treated separately.
The binomial identities come from @mwiederrecht's reduction mo-338963.R1. -/

lemma twoLow (n t : ℤ) (hn : 300 < n) (ht : 3 ≤ t) (h : 2*t+5 ≤ n) :
    2*(n-2)*(n-t)*(n-t-1) ≠ n*(t-1)*(t-2)*(t+1)*(t+2) := by
  intro e
  have hn' : 0 < n := by omega
  have ht' : 0 < t := by omega
  let u := 2*n^2-(4*t+6)*n+7*t^2+10*t-t^4
  have hu : n*u = 4*t*(t+1) := by
    unfold u
    linear_combination e
  have ub : 4*t*(t+1) < 6*n := by
    by_contra! he
    have ht7 : 7 ≤ t := by
      by_contra! hs
      nlinarith only [he, hn, ht, mul_nonneg (show 0 ≤ 6-t by omega) ht'.le]
    have cmp : 9*((n-2)*(n-t)*(n-t-1)) ≤ n*(2*t^2)*(2*t^2) := by
      rw [show 9*((n-2)*(n-t)*(n-t-1)) = (n-2)*(3*(n-t))*(3*(n-t-1)) by ring]
      gcongr ?_ * ?_ * ?_ <;> nlinarith
    have lg : 0 < n*(t^2*(t^2-45)+36) := by
      have : 0 < t^2-45 := by nlinarith
      positivity
    nlinarith only [e,cmp,lg]
  have lb : 5*n < 4*t*(t+1) := by
    by_contra! he
    have hh : 3*t^2 ≤ 4*(n-t-2) := by
      by_cases hs : 10 ≤ t
      · nlinarith [sq_nonneg (t-10)]
      · nlinarith [mul_nonneg (show 0 ≤ 10-t by omega) ht'.le]
    have mm : n*(3*t^2) ≤ 4*((n-2)*(n-t)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hh hn'.le, ht]
    have cmp := mul_le_mul mm (show 3*t^2 ≤ 4*(n-t-1) by linarith)
      (by positivity) (by have : 0 < n-2 := by omega
                          have : 0 < n-t := by omega
                          positivity)
    have lg : 0 < n*(t^4+40*t^2-32) := by
      apply mul_pos hn'
      nlinarith only [ht, sq_nonneg (t^2), sq_nonneg (t-2)]
    nlinarith only [e,cmp,lg]
  have : 5 < u := lt_of_mul_lt_mul_left (by nlinarith only [hu,lb] : n*5 < n*u) hn'.le
  have : u < 6 := lt_of_mul_lt_mul_left (by nlinarith only [hu,ub] : n*u < n*6) hn'.le
  omega

lemma oneLow (n t : ℤ) (hn : 300 < n) (ht : 3 ≤ t) (h : 2*t+3 ≤ n) :
    2*(n-2)*(n-t)*(n-t-1) ≠ n*(n-2-t)*(t-1)*(t-2)*(t+1) := by
  intro e
  have hn' : 0 < n := by omega
  have hd : n ∣ 4*t*(t+1) := by
    use 2*n^2-(4*t+6)*n+2*t^2+10*t+4-(n-2-t)*(t-1)*(t-2)*(t+1)
    linear_combination -e
  have hb : n ≤ 4*t*(t+1) := Int.le_of_dvd (by nlinarith) hd
  have hu : (t-1)*(t-2)*(t+1) ≤ 2*(n-t) := by
    have hn2 : 0 < n*(n-2-t) := mul_pos hn' (by omega)
    apply le_of_mul_le_mul_left _ hn2
    have hc : (n-2)*(n-t-1) ≤ n*(n-2-t) := by nlinarith
    nlinarith only [e, mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(n-t) by omega)]
  have hs : t ≤ 10 := by
    by_contra! hl
    have hm : 8*t ≤ (t-1)*(t-2) := by nlinarith [sq_nonneg (t-11)]
    nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ t+1 by omega), hu, hb, ht]
  obtain ⟨d,hd⟩ := hd
  have hd1 : d = 1 := by
    have hc : 4*t*(t+1) < 2*n := by nlinarith
    have := mul_lt_mul_of_pos_left (show (0:ℤ) < 1 by decide) hn'
    have := (mul_le_mul_iff_right₀ hn').mp (show n*1 ≤ n*d by nlinarith)
    have := (mul_lt_mul_iff_right₀ hn').mp (show n*d < n*2 by nlinarith)
    omega
  rw [hd1, mul_one] at hd
  subst n
  interval_cases t <;> (first | (norm_num at hn; done) | norm_num at e)

lemma twoHigh (n t : ℤ) (hn : 300 < n) (ht : 3 ≤ t) (_h : 2*t+5 ≤ n) :
    2*(n-2)*(n-t) ≠ n*(t-2)*(t+1)*(t+2) := by
  intro e
  have hd : n ∣ 4*t := by
    use (t-2)*(t+1)*(t+2)-2*(n-2-t)
    linear_combination e
  have hb : n ≤ 4*t := Int.le_of_dvd (by omega) hd
  have ht' : 75 < t := by omega
  have large : 2*n < (t-2)*(t+1)*(t+2) := by
    have hm : 8 ≤ (t-2)*(t+1) := by nlinarith
    nlinarith only [hb, mul_le_mul_of_nonneg_right hm (show 0 ≤ t+2 by omega)]
  nlinarith only [e, hn, ht, mul_lt_mul_of_pos_left large (show 0 < n by omega),
    mul_nonneg (show 0 ≤ n-2 by omega) (show 0 ≤ t by omega)]

lemma oneHigh (n t : ℤ) (hn : 300 < n) (ht : 3 ≤ t) (h : 2*t+3 ≤ n) :
    2*(n-2)*(n-t) ≠ n*(t-2)*(n-t-2)*(t+1) := by
  intro e
  have ha : 4 ≤ (t-2)*(t+1) := by nlinarith
  have hb : 2*(n-2)*(n-t) < 4*n*(n-t-2) := by
    nlinarith only [hn, ht, h, mul_pos (show 0 < n by omega) (show 0 < n-t-4 by omega)]
  nlinarith only [hb,e,mul_le_mul_of_nonneg_left ha
    (mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-t-2 by omega))]

lemma hookBound {n t j : ℕ} {L : ℤ} (hn : 300 < n) (ht : 3 ≤ t)
    (htn : 2*t ≤ n) (hj : j ≤ t)
    (he : 2*((n:ℤ)-2)*(n-1).choose j = L*n.choose t) :
    n*L ≤ 2*((n:ℤ)-2)*(n-t) := by
  have hc : (n:ℤ)*↑((n-1).choose t) = (n-(t:ℤ))*n.choose t := by
    have h := congrArg (fun k : ℕ => (k:ℤ)) (sub_mul_choose_eq n t (by omega)).symm
    simpa only [Nat.cast_mul,Nat.cast_sub (show t ≤ n by omega)] using h
  have hb : (↑((n-1).choose j):ℤ) ≤ ↑((n-1).choose t) := by
    exact_mod_cast choose_le_of_le_half_plus hj htn
  have hc' : 0 < (↑(n.choose t):ℤ) := by exact_mod_cast Nat.choose_pos (show t ≤ n by omega)
  apply le_of_mul_le_mul_right _ hc'
  have hpos : 0 ≤ (n:ℤ)-2 := by omega
  linear_combination -(n:ℤ)*he + 2*((n:ℤ)-2)*hc +
    ((n:ℤ)*(2*((n:ℤ)-2)))*hb

lemma startHigh (n t : ℤ) (hn : 300 < n) (ht : 3 ≤ t) (h : 2*t ≤ n) :
    2*(n-2)*(n-t) < n*((t-2)*(n-t-1)*(n-t-2)) := by
  have h1 : 3 ≤ (t-2)*(n-t-2) := by
    nlinarith [mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ n-t-5 by omega)]
  have h2 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-t-1 by omega))
  nlinarith only [h2,hn,h,mul_pos (show 0 < n by omega) (show 0 < n-t-3 by omega)]

lemma startLow (n t : ℤ) (hn : 300 < n) (ht : 4 ≤ t) (h : 2*t ≤ n) :
    2*(n-2)*(n-t) < n*((n-2-t)*(t-1)*(t-2)) := by
  have ha : 6 ≤ (t-1)*(t-2) := by nlinarith
  have hb := mul_le_mul_of_nonneg_left ha
    (mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-2-t by omega))
  nlinarith only [hb,hn,h,mul_pos (show 0 < n by omega) (show 0 < n-t-3 by omega)]

lemma threeCase (n j : ℕ) (hn : 300 < n) (hj : 2 ≤ j) (hu : j ≤ 3)
    (e : 2*((n:ℤ)-2)*(n-1).choose j = ((n:ℤ)-2-3)*(3-1)*(3-2)*n.choose 3) : False := by
  have ha := six_mul_choose_three n (by omega)
  have hb := six_mul_choose_three (n-1) (by omega)
  have hc := two_mul_choose_two (n-1)
  have hd : (n:ℤ)-1 > 0 := by omega
  have ha' : (6:ℤ)*n.choose 3 = n*((n:ℤ)-1)*(n-2) := by
    simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_ofNat,Nat.cast_one] using congrArg (Nat.cast : ℕ → ℤ) ha
  rcases (show j=2 ∨ j=3 by omega) with rfl | rfl
  · have hc' : (2:ℤ)*(n-1).choose 2 = ((n:ℤ)-1)*(n-2) := by
      rw [show n-1-1=n-2 by omega] at hc
      simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_ofNat,Nat.cast_one] using congrArg (Nat.cast : ℕ → ℤ) hc
    have hp : 0 < ((n:ℤ)-1)*(n-2)*(n^2-8*(n:ℤ)+6) := by
      have h : (0:ℤ) < n^2-8*(n:ℤ)+6 := by nlinarith [show 300 < (n:ℤ) by omega]
      exact mul_pos (mul_pos hd (by omega)) h
    apply hp.ne
    linear_combination 3*e - 3*((n:ℤ)-2)*hc' + ((n:ℤ)-5)*ha'
  · have hb' : (6:ℤ)*(n-1).choose 3 = ((n:ℤ)-1)*(n-2)*(n-3) := by
      rw [show n-1-1=n-2 by omega, show n-1-2=n-3 by omega] at hb
      simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 3 ≤ n by omega),Nat.cast_ofNat,Nat.cast_one] using congrArg (Nat.cast : ℕ → ℤ) hb
    have hp : 0 < 6*((n:ℤ)-1)*(n-2) := mul_pos (by omega) (by omega)
    apply hp.ne'
    linear_combination 3*e - ((n:ℤ)-2)*hb' + ((n:ℤ)-5)*ha'

lemma clearHook {n t j : ℕ} {L : ℤ} (ht : 3 ≤ t) (htj : t ≤ j) (hj : 2*j ≤ n-1)
    (he : 2*((n:ℤ)-2)*(n-1).choose j = L*n.choose t) :
    2*((n:ℤ)-2)*(n-t)*(∏ i ∈ Icc (t+1) j, ((n:ℤ)-i)) =
    n*L*(∏ i ∈ Icc (t+1) j, (i:ℤ)) := by
  have hc : (n:ℤ)*↑((n-1).choose t) = (n-(t:ℤ))*n.choose t := by
    have h := congrArg (fun k : ℕ => (k:ℤ)) (sub_mul_choose_eq n t (by omega)).symm
    simpa only [Nat.cast_mul,Nat.cast_sub (show t ≤ n by omega)] using h
  have hp := congrArg (Nat.cast : ℕ → ℤ) (choose_ratio_prod htj (show j ≤ n-1 by omega))
  simp only [Nat.cast_mul, Nat.cast_prod] at hp
  have hcast : (∏ i ∈ Icc (t+1) j, (↑(n-i):ℤ)) = ∏ i ∈ Icc (t+1) j, ((n:ℤ)-i) := by
    refine prod_congr rfl fun i hi => Nat.cast_sub ?_
    have := (mem_Icc.mp hi).2
    omega
  rw [hcast] at hp
  apply mul_right_cancel₀ (show (n.choose t:ℤ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos (show t ≤ n by omega)).ne')
  linear_combination (norm := ring)
    -2*((n:ℤ)-2)*(∏ i ∈ Icc (t+1) j, ((n:ℤ)-i))*hc -
    2*((n:ℤ)-2)*n*hp + (n:ℤ)*(∏ i ∈ Icc (t+1) j, (i:ℤ))*he

lemma peel {a b : ℕ} (h : a ≤ b) (f : ℕ → ℤ) :
    (∏ i ∈ Icc a b, f i) = f a * (∏ i ∈ Icc (a+1) b, f i) := by
  have hs : Icc a b = insert a (Icc (a+1) b) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [hs,prod_insert (by simp)]

lemma peelTwo {t j : ℕ} (h : t+2 ≤ j) (f : ℕ → ℤ) :
    (∏ i ∈ Icc (t+1) j, f i) = f (t+1)*f (t+2)*(∏ i ∈ Icc (t+3) j, f i) := by
  rw [peel (show t+1 ≤ j by omega), peel h, mul_assoc]

def H1 : Prop :=
  ∀ n t j : ℕ, 300 < n → (¬ IsPrimePow n ∨ 2 ∣ n) → 3 ≤ t → t+3 ≤ j → 2*j ≤ n-1 →
    2*((n:ℤ)-2)*(n-t)*(n-t-1)*(∏ i ∈ Icc (t+3) j, ((n:ℤ)-i)) ≠
      (n:ℤ)*(t-1:ℤ)*(t-2:ℤ)*(t+1:ℤ)*(t+2:ℤ)*(∏ i ∈ Icc (t+3) j, (i:ℤ))

def H2 : Prop :=
  ∀ n t j : ℕ, 300 < n → (¬ IsPrimePow n ∨ 2 ∣ n) → 3 ≤ t → t+3 ≤ j → 2*j ≤ n-1 →
    2*((n:ℤ)-2)*(n-t)*(∏ i ∈ Icc (t+3) j, ((n:ℤ)-i)) ≠
      (n:ℤ)*(t-2:ℤ)*(t+1:ℤ)*(t+2:ℤ)*(∏ i ∈ Icc (t+3) j, (i:ℤ))

lemma lower (h1 : H1) (n t j : ℕ) (hn : 300 < n) (hp : ¬ IsPrimePow n ∨ 2 ∣ n)
    (ht : 3 ≤ t) (hhalf : 2*t ≤ n) (hj : 2 ≤ j) (hj' : 2*j ≤ n-1)
    (he : 2*((n:ℤ)-2)*(n-1).choose j = ((n:ℤ)-2-t)*(t-1:ℤ)*(t-2:ℤ)*n.choose t) :
    False := by
  rcases le_or_gt j t with h | h
  · rcases ht.eq_or_lt with rfl | ht4
    · exact threeCase n j hn hj h (by simpa using he)
    · exact (startLow n t (by omega) (by omega) (by omega)).not_ge
        (hookBound hn ht hhalf h he)
  have heq := clearHook ht h.le hj' he
  by_cases h1' : j = t+1
  · subst j
    rw [Icc_self, prod_singleton, prod_singleton] at heq
    push_cast at heq
    apply oneLow n t (by omega) (by omega) (by omega)
    linear_combination heq
  have h2' : t+2 ≤ j := by omega
  rw [peelTwo h2', peelTwo h2'] at heq
  push_cast at heq
  have eq : 2*((n:ℤ)-2)*(n-t)*(n-t-1)*(∏ i ∈ Icc (t+3) j, ((n:ℤ)-i)) =
      (n:ℤ)*(t-1:ℤ)*(t-2:ℤ)*(t+1:ℤ)*(t+2:ℤ)*(∏ i ∈ Icc (t+3) j, (i:ℤ)) := by
    apply mul_right_cancel₀ (show (n:ℤ)-t-2 ≠ 0 by omega)
    linear_combination heq
  rcases h2'.eq_or_lt with rfl | h3
  · rw [Icc_eq_empty_of_lt (by omega), prod_empty, prod_empty, mul_one, mul_one] at eq
    exact twoLow n t (by omega) (by omega) (by omega) eq
  · exact h1 n t j hn hp ht h3 hj' eq

lemma upper (h2 : H2) (n t j : ℕ) (hn : 300 < n) (hp : ¬ IsPrimePow n ∨ 2 ∣ n)
    (ht : 3 ≤ t) (hhalf : 2*t ≤ n) (hj' : 2*j ≤ n-1)
    (he : 2*((n:ℤ)-2)*(n-1).choose j = (t-2:ℤ)*(n-t-1:ℤ)*(n-t-2:ℤ)*n.choose t) :
    False := by
  rcases le_or_gt j t with h | h
  · exact (startHigh n t (by omega) (by omega) (by omega)).not_ge
      (hookBound hn ht hhalf h he)
  have heq := clearHook ht h.le hj' he
  by_cases h1' : j = t+1
  · subst j
    rw [Icc_self, prod_singleton, prod_singleton] at heq
    push_cast at heq
    apply oneHigh n t (by omega) (by omega) (by omega)
    apply mul_right_cancel₀ (show (n:ℤ)-t-1 ≠ 0 by omega)
    linear_combination heq
  have h2' : t+2 ≤ j := by omega
  rw [peelTwo h2', peelTwo h2'] at heq
  push_cast at heq
  have eq : 2*((n:ℤ)-2)*(n-t)*(∏ i ∈ Icc (t+3) j, ((n:ℤ)-i)) =
      (n:ℤ)*(t-2:ℤ)*(t+1:ℤ)*(t+2:ℤ)*(∏ i ∈ Icc (t+3) j, (i:ℤ)) := by
    apply mul_right_cancel₀ (show (n:ℤ)-t-2 ≠ 0 by omega)
    apply mul_right_cancel₀ (show (n:ℤ)-t-1 ≠ 0 by omega)
    linear_combination heq
  rcases h2'.eq_or_lt with rfl | h3
  · rw [Icc_eq_empty_of_lt (by omega), prod_empty, prod_empty, mul_one, mul_one] at eq
    exact twoHigh n t (by omega) (by omega) (by omega) eq
  · exact h2 n t j hn hp ht h3 hj' eq

theorem main : H1 → H2 → OMA.R_mo_338963_R1_H2_R1.H2 := by
  intro h1 h2 n k j hn _ hp hk hkn hj hj' h
  have hz := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [Nat.cast_mul, Nat.cast_sub (show k ≤ n-2 by omega),
    Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_one, Nat.cast_ofNat] at hz
  by_cases hl : 2*k ≤ n
  · exact lower h1 n k j hn hp hk hl hj hj' hz
  · apply upper h2 n (n-k) j hn hp (by omega) (by omega) hj'
    rw [Nat.choose_symm (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ n)]
    linear_combination hz

end OMA.R_mo_338963_R1_H2_R1_H2_R1
