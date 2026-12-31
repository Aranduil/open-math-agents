import OMAStatements.S_oeis_a208403

open OMA.S_oeis_a208403 Finset PowerSeries

private abbrev R := Fin 3 → Fin 4
private def cnt (u v : R) (j : Fin 3) : ℕ :=
  (if ∃ k, k.val+1=j.val ∧ v k=v j then 1 else 0) +
  (if u j=v j then 1 else 0) +
  (if ∃ k, k.val=j.val+1 ∧ u k=v j then 1 else 0)
private def fits (u v : R) := ∀ j,cnt u v j ≤ 2
private instance : DecidableRel fits := fun u v => by unfold fits cnt;infer_instance
private abbrev chain {n} (x : Fin n → R) := ∀ i j, i.val+1=j.val → fits (x i) (x j)

private lemma bridge {n} (x : Fin n → R) : NbrCond x ↔ chain x := by
  have e (u i : Fin n) (h : u.val+1=i.val) (j) : eqNbrs x i j = cnt (x u) (x i) j := by
    have r (k : Fin n) : k.val+1=i.val ↔ k=u := by omega
    have f (p : Fin 3 → Fin n → Prop) : (∃ k l, k=u ∧ p l k) ↔ (∃ l,p l u) := by
      rw [exists_comm]
      simp
    simp only [eqNbrs,cnt,r,exists_eq_left,f]
  constructor
  · intro p i j h l
    rw [← e i j h];exact p j l
  intro p i j
  by_cases t : i.val=0
  · simp [eqNbrs,t];split <;> decide
  let u : Fin n := ⟨i.val-1,by omega⟩
  have h : u.val+1=i.val := by dsimp [u];omega
  rw [e u i h]
  exact p u i h j

-- m is the number of colors already seen. They form the interval [0,m).
private abbrev Cnt := Fin 5
private abbrev ok (m : Cnt) (p : R) := ∀ j,∀ u < p j,
  u.val < m.val ∨ ∃ k,k < j ∧ p k=u
private def more (m : Cnt) (p : R) :=
  max m (max (p 0).succ (max (p 1).succ (p 2).succ))
private abbrev orderFrom {n} (m : Cnt) (x : Fin n → R) := ∀ i j,∀ u < x i j,
  u.val < m.val ∨ ∃ i' j',(i' < i ∨ (i'=i ∧ j' < j)) ∧ x i' j'=u

private lemma known : ∀ (m : Cnt) (p : R),ok m p → ∀ u : Fin 4,
    u.val < (more m p).val ↔ u.val < m.val ∨ ∃ j,p j=u := by decide +kernel

private lemma introRow {n} (m : Cnt) (p : R) (x : Fin n → R) :
    orderFrom m (Fin.cons p x) ↔ ok m p ∧ orderFrom (more m p) x := by
  unfold orderFrom
  rw [Fin.forall_fin_succ]
  have h0 (i : Fin n) : 0 < i.succ := Nat.zero_lt_succ _
  simp [Fin.exists_fin_succ (n:=n),h0]
  intro h
  simp only [known m p h,or_assoc]

private def lookupC (m : Cnt) (f : Cnt → ℕ) := match m.val with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | _ => f 4

@[simp] private lemma lookup_ok (m : Cnt) (f : Cnt → ℕ) : lookupC m f=f m := by
  fin_cases m <;> rfl

private def Q : ℕ → Cnt → R → ℕ
  | 0,m,p => if ok m p then 1 else 0
  | n+1,m,p => if ok m p then ∑ q ∈ univ.filter (fits p),lookupC (more m p) (fun i => Q n i q) else 0

private lemma ways (n : ℕ) (m : Cnt) (p : R) : Q n m p =
    ∑ x : Fin n → R, if chain (Fin.cons p x) ∧ orderFrom m (Fin.cons p x) then 1 else 0 := by
  induction n generalizing p m with
  | zero => simp [Q,chain,orderFrom]
  | succ n ih =>
    simp only [Q,lookup_ok]
    rw [sum_filter,ite_sum_zero,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    have h (x : Fin n → R) :
        chain (Fin.cons p (Fin.cons q x)) ↔ fits p q ∧ chain (Fin.cons q x) := by
      simp only [chain,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,
        Fin.cons_succ,Nat.add_right_cancel_iff,Nat.add_one_ne_zero,false_implies,true_and]
      grind
    change _ = ∑ x : Fin n → R, if chain (Fin.cons p (Fin.cons q x)) ∧
      orderFrom m (Fin.cons p (Fin.cons q x)) then 1 else 0
    rw [ih,ite_sum_zero,ite_sum_zero]
    refine sum_congr rfl fun x _ => ?_
    simp only [h,introRow m p,← ite_and]
    exact if_congr (by tauto) rfl rfl

private def T (n : ℕ) := ∑ p,Q n 0 p
private lemma total (n : ℕ) : a (n+1) = T n := by
  rw [a,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,T]
  refine sum_congr rfl fun p _ => ?_
  rw [ways]
  refine sum_congr rfl fun x _ => ?_
  simp only [bridge,orderFrom,Fin.val_zero,Nat.not_lt_zero,false_or,RowMajorNew]
  rfl

private instance (priority:=high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s,P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 9000000 in
private lemma recQ (n : ℕ) (m : Cnt) (p : R) (hp : p ∈ univ) :
    Q (n+3) m p + 441*Q (n+1) m p = 70*Q (n+2) m p := by
  induction n generalizing m p with
  | zero =>
    revert m p
    decide +kernel
  | succ n ih =>
    have r (i) : Q i.succ m p = if ok m p then
        ∑ q ∈ univ.filter (fits p),Q i (more m p) q else 0 := by simp only [Q,lookup_ok]
    simp only [Nat.succ_add,r]
    split
    · simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun q _ => ih _ _ (mem_univ _)
    simp

private lemma recA (n : ℕ) : a (n+4) + 441*a (n+2) = 70*a (n+3) := by
  simp only [total,T,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p h => recQ n _ _ h

private lemma vals : a 1=5 ∧ a 2=182 ∧ a 3=10682 := by
  rw [total 0,total 1,total 2]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208403.main := by
  have e (k : ℕ) := congrArg (Nat.cast (R:=ℚ)) (recA k)
  push_cast at e
  constructor
  · ring_nf
    ext n
    by_cases s : n ≤ 3
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    linear_combination e k
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 3
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have r := e k
    rw [ih (k+2) (by omega) (by omega),ih (k+3) (by omega) (by omega)] at r
    simp only [show k+2-1=k+1 by omega,show k+3-1=k+2 by omega,show k+4-1=k+3 by omega,pow_add] at r ⊢
    linear_combination r
