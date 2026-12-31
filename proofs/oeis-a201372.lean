import OMAStatements.S_oeis_a201372

open OMA.S_oeis_a201372 Finset PowerSeries

-- Remember the last strict comparison between adjacent columns.
-- Zero means they have agreed so far. The first difference must
-- be increasing and the last decreasing.
private abbrev B := Fin 2
private abbrev R := Fin 5 → B
private abbrev S := Fin 4 → Fin 3
private abbrev nxt (t : Fin 3) (a b : B) : Fin 3 :=
  if a = b then t else if a < b then 1 else 2
private abbrev P {n : ℕ} (t : Fin 3) (u v : Fin n → B) :=
  (t = 0 → lexLE u v) ∧
  (u = v ∧ t ≠ 1 ∨ ∃ i, (∀ j, i < j → u j = v j) ∧ v i < u i)

private lemma start {n : ℕ} (u v : Fin n → B) :
    P 0 u v ↔ lexLE u v ∧ lexLE (bwd v) (bwd u) := by
  have e : bwd v = bwd u ↔ u = v := by
    simp only [funext_iff,bwd]
    rw [Fin.rev_surjective.forall]
    simp only [Fin.rev_rev,eq_comm]
  have z : lexLE (bwd v) (bwd u) ↔ u = v ∨
      ∃ i, (∀ j, i < j → u j = v j) ∧ v i < u i := by
    rw [lexLE,e,Fin.rev_surjective.exists]
    refine or_congr Iff.rfl (exists_congr fun i => ?_)
    rw [Fin.rev_surjective.forall]
    simp only [bwd,Fin.rev_rev,Fin.rev_lt_rev,eq_comm]
  simp [P,z]

private lemma advance {n : ℕ} (t : Fin 3) (a b : B) (u v : Fin n → B) :
    P t (Fin.cons a u) (Fin.cons b v) ↔
      (t = 0 → a ≤ b) ∧ P (nxt t a b) u v := by
  simp [P,nxt,lexLE,Fin.exists_fin_succ,Fin.forall_fin_succ,funext_iff]
  rcases lt_trichotomy a b with h|h|h
  · simp [h,h.ne,h.le,h.not_gt]
  · simp [h]
  simp [h,h.ne',h.not_gt,h.not_ge]

private abbrev adj (r s : R) := lexLE r s ∧ lexLE (bwd s) (bwd r)
private abbrev ok (t : S) (r : R) := ∀ j, t j = 0 → r j.castSucc ≤ r j.succ
private def upd (t : S) (r : R) : S := fun j => nxt (t j) (r j.castSucc) (r j.succ)
private abbrev pre {n : ℕ} (r : R) (x : Fin n → R) : Fin (n+1) → R := Fin.cons r x
private abbrev chain {n : ℕ} (x : Fin n → R) :=
  ∀ i i' : Fin n,i.val+1=i'.val → adj (x i) (x i')
private abbrev goodT {n : ℕ} (t : S) (x : Fin n → R) :=
  chain x ∧
    ∀ j, P (t j) (fun i => x i j.castSucc) (fun i => x i j.succ)

private lemma spec {n : ℕ} (x : Fin n → R) : good x ↔ goodT 0 x := by
  simp only [good,goodT,Pi.zero_apply,start,chain,adj]
  refine and_congr_right fun _ => ⟨fun h j => h _ _ rfl,?_⟩
  intro h i j e
  obtain ⟨k,rfl,rfl⟩ : ∃ k : Fin 4,i=k.castSucc ∧ j=k.succ :=
    ⟨⟨i.val,by omega⟩,rfl,Fin.ext e.symm⟩
  exact h k

private lemma cols {n : ℕ} (t : S) (r : R) (x : Fin n → R) :
    (∀ j, P (t j) (fun i => pre r x i j.castSucc) (fun i => pre r x i j.succ)) ↔
      ok t r ∧ ∀ j, P (upd t r j) (fun i => x i j.castSucc) (fun i => x i j.succ) := by
  have e (j : Fin 5) : (fun i => pre r x i j) = Fin.cons (r j) (fun i => x i j) := by
    funext i
    cases i using Fin.cases <;> simp [pre]
  simp only [e,advance,forall_and,ok,upd]

private lemma peel {n : ℕ} (t : S) (r s : R) (x : Fin n → R) :
    goodT t (pre r (pre s x)) ↔ ok t r ∧ adj r s ∧ goodT (upd t r) (pre s x) := by
  have h : chain (pre r (pre s x)) ↔ adj r s ∧ chain (pre s x) := by
    simp [chain,pre,Fin.forall_fin_succ]
  rw [goodT,cols,goodT,h]
  tauto

-- Evaluate the four trits before recursing so identical states share work.
private def trit (t : Fin 3) (f : Fin 3 → ℤ) := if t=0 then f 0 else if t=1 then f 1 else f 2
private lemma trit_eq (t : Fin 3) (f : Fin 3 → ℤ) : trit t f = f t := by fin_cases t <;> rfl
private def runS (t : S) (f : S → ℤ) :=
  trit (t 0) fun a => trit (t 1) fun b => trit (t 2) fun c => trit (t 3) fun d => f ![a,b,c,d]
private lemma runS_eq (t : S) (f : S → ℤ) : runS t f = f t := by
  simp only [runS,trit_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

private def rows (r : R) := univ.filter (adj r)
private def Q : ℕ → S → R → ℤ
  | 0,t,r => if ok t r ∧ ∀ j,upd t r j ≠ 1 then 1 else 0
  | n+1,t,r => if ok t r then runS (upd t r) fun u => ∑ s ∈ rows r,Q n u s else 0

private lemma ways (n : ℕ) (t : S) (r : R) :
    Q n t r = ∑ x : Fin n → R, if goodT t (pre r x) then 1 else 0 := by
  induction n generalizing t r with
  | zero =>
    have h (x : Fin 0 → R) : goodT t (pre r x) ↔ ok t r ∧ ∀ j,upd t r j ≠ 1 := by
      rw [goodT,cols]
      simp [chain,P,lexLE,funext_iff]
    simp [Q,h]
  | succ n ih =>
    rw [Q,runS_eq,rows,sum_filter,ite_sum_zero,← (Fin.consEquiv (fun _ => R)).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    change _ = ∑ x : Fin n → R, if goodT t (pre r (pre s x)) then 1 else 0
    simp only [ih,peel,ite_and,ite_sum_zero]

private def T (n : ℕ) : ℤ := ∑ r,Q n 0 r
private lemma total (n : ℕ) : (a (n+1) : ℤ) = T n := by
  rw [a,card_filter,Nat.cast_sum,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,T]
  simp only [ways,spec,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

set_option maxHeartbeats 18000000 in
private lemma recQ (k : ℕ) (t : S) (r : R) :
    Q (k+7) t r = 7*Q (k+6) t r - 21*Q (k+5) t r + 35*Q (k+4) t r - 35*Q (k+3) t r + 21*Q (k+2) t r - 7*Q (k+1) t r + Q k t r := by
  induction k generalizing t r with
  | zero => revert t r;decide +kernel
  | succ k ih =>
    by_cases h : ok t r
    · have step (i : ℕ) : Q i.succ t r = ∑ s ∈ rows r,Q i (upd t r) s := by
        rw [Q,if_pos h,runS_eq]
      simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun s _ => ih _ _
    have step (i : ℕ) : Q i.succ t r = 0 := by rw [Q,if_neg h]
    simp only [Nat.succ_add,step,mul_zero,sub_zero,add_zero]

private lemma recT (k : ℕ) : T (k+7) = 7*T (k+6) - 21*T (k+5) + 35*T (k+4) - 35*T (k+3) + 21*T (k+2) - 7*T (k+1) + T k := by
  simp only [T,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun r _ => recQ k _ _

set_option maxHeartbeats 18000000 in
private lemma vals : T 0=2 ∧ T 1=6 ∧ T 2=22 ∧ T 3=80 ∧ T 4=268 ∧ T 5=786 ∧ T 6=2016 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201372.main := by
  constructor
  · have t (n : ℕ) : (a (n+1) : ℚ) = (T n : ℚ) := by rw [← total];simp
    ring_nf
    ext n
    by_cases h : n ≤ 7
    · interval_cases n <;> simp [t,vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    simp (disch := omega) [t,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have r := congrArg (Int.cast (R:=ℚ)) (recT k)
    push_cast at r
    linear_combination r
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
  simp (disch := omega) only [total,Nat.add_sub_assoc]
  exact recT k
