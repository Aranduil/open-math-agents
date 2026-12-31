import OMAStatements.S_oeis_a207107

open OMA.S_oeis_a207107 Finset PowerSeries

private abbrev R := Fin 4 → Fin 2
private instance (u) : Decidable (LineOK u) := by unfold LineOK;infer_instance
private instance (u v w) : Decidable (TriOK u v w) := by unfold TriOK;infer_instance
private instance {n} (x : Fin n → R) : Decidable (Good x) := by unfold Good;infer_instance

private def pre {n} (r : R) (x : Fin n → R) : Fin (n+1) → R := Fin.cons r x

private lemma peel {n} (p q r : R) (x : Fin n → R) :
    Good (pre p (pre q (pre r x))) ↔
      (LineOK p ∧ TriOK p q r) ∧ Good (pre q (pre r x)) := by
  simp [Good,Fin.forall_fin_succ (n:=n+2),pre]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a,c 0 (Fin.succ 0) rfl rfl⟩,b,d⟩
  rintro ⟨⟨a,c⟩,b,d⟩
  refine ⟨⟨a,b⟩,?_,d⟩
  rintro _ j rfl h
  rw [show j=(0:Fin (n+1)).succ from Fin.ext h]
  exact c

private def Q (n : ℕ) : R → R → ℤ :=
  n.rec (fun p q => if LineOK p ∧ LineOK q then 1 else 0) fun _ f p q =>
    ∑ r,if LineOK p ∧ TriOK p q r then f q r else 0
private lemma stepQ (n) (p q : R) :
    Q (n+1) p q = ∑ r,if LineOK p ∧ TriOK p q r then Q n q r else 0 := rfl

private lemma ways (n) (p q : R) :
    Q n p q = ∑ x : Fin n → R,if Good (pre p (pre q x)) then 1 else 0 := by
  induction n generalizing p q with
  | zero =>
    have h (x : Fin 0 → R) : Good (pre p (pre q x)) ↔ LineOK p ∧ LineOK q := by
      simp [Good,Fin.forall_fin_succ,pre]
    simp [h,Q]
  | succ n ih =>
    rw [stepQ,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ x : Fin n → R,if Good (pre p (pre q (pre r x))) then 1 else 0
    simp only [peel,ih,ite_and,ite_sum_zero]

private lemma total (n : ℕ) : (a (n+2):ℤ) = ∑ p,∑ q,Q n p q := by
  rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum,
    ← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
  simp only [ways,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

private lemma recQ (n) (p q : R) : Q (n+5) p q =
    5*Q (n+4) p q-10*Q (n+3) p q+10*Q (n+2) p q-5*Q (n+1) p q+Q n p q := by
  induction n generalizing p q with
  | zero => revert p q;decide +kernel
  | succ n ih =>
    have t (i) : Q i.succ p q = ∑ r,if LineOK p ∧ TriOK p q r then Q i q r else 0 := rfl
    simp only [Nat.succ_add,t,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split
    · exact ih q r
    simp

private lemma vals : a 1=9 ∧ a 2=81 ∧ a 3=271 ∧ a 4=643 ∧ a 5=1271 ∧ a 6=2239 := by
  have u (k r : ℕ) : a (k+2)=r ↔ (∑ p,∑ q,Q k p q) = (r:ℤ) := by rw [← total];simp
  constructor
  · rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype]
    decide +kernel
  rw [u 0,u 1,u 2,u 3,u 4]
  decide +kernel

private lemma recurrence (n) (h : 6 ≤ n) : (a n:ℤ) =
    5*a (n-1)-10*a (n-2)+10*a (n-3)-5*a (n-4)+a (n-5) := by
  by_cases w : n=6
  · norm_num [w,vals]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [total (k+5),total (k+4),total (k+3),total (k+2),total (k+1),total k]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => recQ k p q

theorem OMA.solution : type_of% @OMA.S_oeis_a207107.main := by
  have e (k) (hk : 6 ≤ k) := congrArg (Int.cast (R:=ℚ)) (recurrence k hk)
  push_cast at e
  refine ⟨recurrence,?_,?_⟩
  · rw [G,PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext n
    by_cases h : n ≤ 5
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
    have v := e (k+6) (by omega)
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.reduceSubDiff] at v ⊢
    linear_combination v
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    by_cases t : n ≤ 5
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
    rw [e _ (by omega)]
    simp (disch:=omega) only [Nat.reduceSubDiff,ih]
    push_cast
    ring
