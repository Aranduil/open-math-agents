import OMAStatements.S_oeis_a269465


-- A version of the state recurrence from A269684. The initial check
-- tests the recurrence at every possible last repetition and letter.
open OMA.S_oeis_a269465 PowerSeries Finset
abbrev D := Fin 7

def W : ℕ → Option D → D → ℕ
  | 0,_,_ => 1
  | n+1,p,x => ∑ y : D,
    if y=x then (if (decide (p ≠ some x)) then W n (some y) y else 0) else W n p y

lemma count (n : ℕ) (p : Option D) (x : D) :
    (∑ t : Fin n → D, if ok p x (List.ofFn t) then 1 else 0) = W n p x := by
  induction n generalizing p x with
  | zero => simp [W,ok]
  | succ n ih =>
    rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,W]
    refine sum_congr rfl fun y _ => ?_
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,ok]
    by_cases h : y=x
    · subst y
      cases e : (decide (p ≠ some x)) <;> simp [e,← ih]
    · simp [h,← ih]

def F (n : ℕ) := ∑ x : D, W n none x

lemma hAa (n : ℕ) : a (n+1) = F n := by
  rw [a,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  simp [F,Fin.consEquiv,List.ofFn_succ,valid,← count]

lemma recur (n : ℕ) (p : Option D) (x : D) :
    W (n+3) p x+18*W (n+1) p x+72*W n p x = 11*W (n+2) p x := by
  induction n generalizing p x with
  | zero => revert p x; decide +kernel
  | succ n ih =>
    simp only [add_right_comm n 1,W.eq_2 p x,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> first | apply ih | simp

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269465.main := by
  have init : F 0 = 7 ∧ F 1 = 49 ∧ F 2 = 336 := by decide +kernel
  have r (m : ℕ) : F (m+3)+18*F (m+1)+72*F m = 11*F (m+2) := by
    simp only [F,mul_sum,← sum_add_distrib,recur]
  have e := hAa
  generalize F = f at e init r
  constructor
  · ring_nf
    ext (_|_|_|_|m) <;>
      simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,coeff_X_pow_mul',coeff_succ_X_mul,coeff_X_pow,coeff_X,coeff_mk] <;>
      simp [e,init] <;> try norm_num
    have := r m
    omega
  · rintro (_|m) hm
    · omega
    rw [e]
    clear e hm
    have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
    rw [show -4-((m+1:ℕ):ℤ) = -((m+5:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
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

