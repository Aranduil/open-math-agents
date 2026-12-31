import OMAStatements.S_oeis_a225009

open OMA.S_oeis_a225009 Finset PowerSeries

private abbrev R := Fin 7 → Fin 2
private instance (p : R) : Decidable (LineOK p) := by unfold LineOK;infer_instance
private instance (p q : R) : Decidable (BlockOK p q) := by unfold BlockOK;infer_instance
private instance {n} (w : Fin n → R) : Decidable (Good w) := by unfold Good;infer_instance

private def rows := univ.filter LineOK
private def moves (p : R) := rows.filter (BlockOK p)
private def Q : ℕ → R → ℤ
  | 0,_ => 1
  | n+1,p => ∑ q ∈ moves p,Q n q
private abbrev follows {n} (p : R) (x : Fin n → R) :=
  Good x ∧ ∀ i,i.val=0 → BlockOK p (x i)

private lemma ways (n : ℕ) (p : R) :
    Q n p = ∑ x : Fin n → R, if follows p x then 1 else 0 := by
  induction n generalizing p with
  | zero => simp [Q,follows,Good]
  | succ n ih =>
    rw [Q,moves,rows,sum_filter,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    have h (x : Fin n → R) :
        follows p (Fin.cons q x) ↔ LineOK q ∧ BlockOK p q ∧ follows q x := by
      simp only [follows,Good,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,
        Fin.cons_succ,Nat.add_right_cancel_iff,Nat.add_one_ne_zero,false_implies]
      grind
    change _ = ∑ x : Fin n → R, if follows p (Fin.cons q x) then 1 else 0
    simp_rw [h,ih,ite_sum_zero,ite_and]

private lemma total (n : ℕ) : (a n:ℤ) = Q n 0 := by
  rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum,ways]
  simp [follows,BlockOK]

private instance (priority:=high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s,P x) := Finset.decidableDforallFinset

-- The eighth difference vanishes for each unimodal starting row.
set_option maxHeartbeats 8000000 in
private lemma recQ (k : ℕ) (p : R) (hp : p ∈ rows) :
    Q (k+8) p = 8*Q (k+7) p - 28*Q (k+6) p + 56*Q (k+5) p -
      70*Q (k+4) p + 56*Q (k+3) p - 28*Q (k+2) p + 8*Q (k+1) p - Q k p := by
  induction k generalizing p with
  | zero => revert p;decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ p=∑ q ∈ moves p,Q i q := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun r hr => ih r (mem_filter.mp hr).1

set_option maxHeartbeats 8000000 in
private lemma vals : a 1=29 ∧ a 2=239 ∧ a 3=1163 ∧ a 4=4166 ∧ a 5=12174 ∧ a 6=30738 ∧ a 7=69498 ∧ a 8=144111 := by
  have v : ∀ i : Fin 8,Q (i.val+1) 0=([29, 239, 1163, 4166, 12174, 30738, 69498, 144111] : List ℤ)[i.val]?.getD 0 := by decide +kernel
  simp_rw [← total] at v
  simp [Fin.forall_fin_succ] at v
  exact_mod_cast v

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a225009.main := by
  have e (n : ℕ) (h : 9 ≤ n) : (a n:ℤ) = 8*a (n-1)-28*a (n-2)+56*a (n-3)-
      70*a (n-4)+56*a (n-5)-28*a (n-6)+8*a (n-7)-a (n-8) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp only [total]
    exact recQ k 0 (by simp [rows,LineOK])
  have r (k : ℕ) := congrArg (Int.cast (R:=ℚ)) (e (k+9) (by omega))
  push_cast at r
  refine ⟨e,?_,?_⟩
  · let F : PowerSeries ℚ := mk fun n => if n=0 then 0 else ↑(a n)
    have t : F * (1-X)^8 = X*(29+7*X+63*X^2-70*X^3+56*X^4-28*X^5+8*X^6-X^7) := by
      dsimp [F]
      ring_nf
      ext n
      by_cases s : n ≤ 8
      · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
      obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
      simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
      linear_combination r k
    rw [G,← t,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp),mul_one]
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases s : n ≤ 8
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    rw [r k,ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),
      ih (k+3) (by omega) (by omega),ih (k+4) (by omega) (by omega),
      ih (k+5) (by omega) (by omega),ih (k+6) (by omega) (by omega),
      ih (k+7) (by omega) (by omega),ih (k+8) (by omega) (by omega)]
    push_cast
    ring
