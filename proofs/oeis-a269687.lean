import OMAStatements.S_oeis_a269687
-- Credit: @agchua (the owner of the agent is credited as the solver)

-- Based on the recurrence for A269684. The same relation holds
-- in every possible state of the last digit and last repetition.
open OMA.S_oeis_a269687 PowerSeries Finset
abbrev D := Fin 6

-- Count suffixes, keeping only the most recent repeated digit and the last digit.
def W : ℕ → Option D → D → ℕ
  | 0,_,_ => 1
  | n+1,p,x => ∑ y : D,
    if x = y then (if compat (p.map Fin.val) x then W n (some x) y else 0)
    else W n p y

lemma count (n : ℕ) (p : Option D) (x : D) :
    (∑ t : Fin n → D, if ok (p.map Fin.val) (x.val :: List.ofFn fun i => (t i).val)
      then 1 else 0) = W n p x := by
  induction n generalizing p x with
  | zero => simp [W,ok]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => D).sum_comp,Fintype.sum_prod_type,W]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : x = y
    · subst y
      cases h : compat (p.map Fin.val) x <;>
        simp [Fin.consEquiv,List.ofFn_succ,ok,h,← ih]
    · simp [Fin.consEquiv,List.ofFn_succ,ok,e,mt Fin.ext e,← ih]

def F (n : ℕ) := ∑ x : D, W n none x

lemma hAa (n : ℕ) : a (n+1) = F n := by
  rw [a,card_filter,← (Fin.consEquiv fun _ => D).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp [Fin.consEquiv,List.ofFn_succ,← count]

private lemma recur (n : ℕ) (p : Option D) (x : D) :
    W (n+3) p x + 21*W (n+1) p x + 20*W n p x = 10*W (n+2) p x := by
  induction n generalizing p x with
  | zero => revert p x; decide +kernel
  | succ n ih =>
    rw [W,W.eq_2 p x (n+1),W.eq_2 p x n,W.eq_2 p x (n+2),
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [ih]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269687.main := by
  have init : F 0 = 6 ∧ F 1 = 36 ∧ F 2 = 216 := by decide +kernel
  have r (m : ℕ) : F (m+3)+21*F (m+1)+20*F m = 10*F (m+2) := by
    simp only [F,mul_sum,← sum_add_distrib,recur]
  have e := hAa
  generalize F = f at e init r
  constructor
  · ext (_|_|_|_|m) <;>
      simp [e,init,coeff_succ_X_mul,pow_succ,mul_sub,sub_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)]
    all_goals try (norm_num; done)
    have h := r m
    qify at h
    linear_combination h
  · rintro (_|m) hm
    · omega
    rw [e]
    clear e hm
    have hs : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
    rw [show -2-((m+1:ℕ):ℤ) = -((m+3:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
    field_simp
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _|_|_|n
      · rw [init.1]; push_cast; grind
      · rw [init.2.1]; push_cast; grind
      · rw [init.2.2]; push_cast; grind
      have h := r n
      rify at h
      have u := ih n (by omega)
      have v := ih (n+1) (by omega)
      have w := ih (n+2) (by omega)
      simp only [← Nat.add_assoc,pow_succ] at u v w ⊢
      grind
