import OMAStatements.S_oeis_a208284

open OMA.S_oeis_a208284 Finset PowerSeries

private abbrev R := Fin 5 → Fin 2
private instance (p : R) : Decidable (LineOK p) := by unfold LineOK;infer_instance
private instance (p q r : R) : Decidable (TriOK p q r) := by unfold TriOK;infer_instance
private instance {n} (w : Fin n → R) : Decidable (Good w) := by unfold Good;infer_instance

private def rows := univ.filter LineOK
private def moves (p q : R) := rows.filter (TriOK p q)
private def Q : ℕ → R → R → ℤ
  | 0,_,_ => 1
  | n+1,p,q => ∑ r ∈ moves p q,Q n q r

-- A pair of successive rows contains all the information needed to continue.
private def A (n : ℕ) (p q : R) := if LineOK p ∧ LineOK q then Q n p q else 0
private def pre {n : ℕ} (r : R) (f : Fin n → R) : Fin (n+1) → R := Fin.cons r f
private lemma ways (n : ℕ) (p q : R) :
    A n p q = ∑ x : Fin n → R, if Good (pre p (pre q x)) then 1 else 0 := by
  induction n generalizing p q with
  | zero => simp [A,Q,Good,Fin.forall_fin_succ,pre]
  | succ n ih =>
    have h (r : R) (x : Fin n → R) :
        Good (pre p (pre q (pre r x))) ↔
          (LineOK p ∧ TriOK p q r) ∧ Good (pre q (pre r x)) := by
      simp only [Good,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,pre,Fin.cons_zero,
        Fin.cons_succ,Nat.add_right_cancel_iff,Nat.add_one_ne_zero,false_implies,true_and]
      grind
    have e : A (n+1) p q = ∑ r, if LineOK p ∧ TriOK p q r then A n q r else 0 := by
      rw [A,Q,moves,rows,sum_filter,sum_filter,ite_sum_zero]
      refine sum_congr rfl fun r _ => ?_
      unfold A
      split_ifs <;> tauto
    rw [e,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ x : Fin n → R, if Good (pre p (pre q (pre r x))) then 1 else 0
    simp_rw [h r,ih,ite_sum_zero,ite_and]

private def T (n : ℕ) : ℤ := ∑ p ∈ rows,∑ q ∈ rows,Q n p q
private lemma total (n : ℕ) : (a (n+2):ℤ) = T n := by
  rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum,
    ← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,T,rows,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,sum_filter,ite_sum_zero]
  refine sum_congr rfl fun q _ => ?_
  rw [← ite_and,← A,ways]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

private instance (priority:=high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s,P x) := Finset.decidableDforallFinset

set_option maxHeartbeats 6000000 in
private lemma recQ (k : ℕ) (p q : R) (hp : p ∈ rows) (hq : q ∈ rows) :
    Q (k+6) p q = 6*Q (k+5) p q - 15*Q (k+4) p q + 20*Q (k+3) p q -
      15*Q (k+2) p q + 6*Q (k+1) p q - Q k p q := by
  induction k generalizing p q with
  | zero => revert q;revert p;decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ p q=∑ r ∈ moves p q,Q i q r := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun r hr => ih q r hq (mem_filter.mp hr).1

private lemma recT (k : ℕ) : T (k+6) = 6*T (k+5) - 15*T (k+4) + 20*T (k+3) -
    15*T (k+2) + 6*T (k+1) - T k := by
  simp only [T,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => recQ k p q hp hq

set_option maxHeartbeats 6000000 in
private lemma vals : a 1=16 ∧ a 2=256 ∧ a 3=1260 ∧ a 4=3984 ∧ a 5=9900 ∧ a 6=21096 ∧ a 7=40376 := by
  constructor
  · rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype];decide +kernel
  have h : T 0=256 ∧ T 1=1260 ∧ T 2=3984 ∧ T 3=9900 ∧ T 4=21096 ∧ T 5=40376 := by decide +kernel
  simp only [← total] at h
  exact_mod_cast h

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208284.main := by
  have e (n : ℕ) (h : 7 ≤ n) : (a n:ℤ) = 6*a (n-1)-15*a (n-2)+20*a (n-3)-
      15*a (n-4)+6*a (n-5)-a (n-6) := by
    by_cases t : n=7
    · rw [t];norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    have z := recT k
    simp only [← total] at z
    simpa [Nat.add_sub_assoc] using z
  have r (k : ℕ) := congrArg (Int.cast (R:=ℚ)) (e (k+7) (by omega))
  push_cast at r
  refine ⟨e,?_,?_⟩
  · let F : PowerSeries ℚ := mk fun n => if n=0 then 0 else ↑(a n)
    have t : F * (1-X)^6 = 4*X*(2-X)*(2+21*X+6*X^2-4*X^3) := by
      dsimp [F]
      ring_nf
      ext n
      by_cases s : n ≤ 6
      · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
      obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
      simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
      linear_combination r k
    rw [G,← t,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp),mul_one]
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases s : n ≤ 6
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
    rw [r k,ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),
      ih (k+3) (by omega) (by omega),ih (k+4) (by omega) (by omega),
      ih (k+5) (by omega) (by omega),ih (k+6) (by omega) (by omega)]
    push_cast
    ring
