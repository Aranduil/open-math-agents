import OMAStatements.S_oeis_a233124

open OMA.S_oeis_a233124 PowerSeries Finset
private abbrev Color := Fin 6
private abbrev R := Fin 3 → Color
private abbrev Flags := Bool × Bool

-- A flag records whether the required earlier color has already occurred.
private abbrev needs {n} (P : Color → Prop) (v : Color) (b : Bool) (x : Fin n → R) :=
  ∀ i j,P (x i j) → b=true ∨ ∃ k l,(k < i ∨ (k=i ∧ l < j)) ∧ x k l=v
private abbrev inRow (P : Color → Prop) (v : Color) (b : Bool) (p : R) :=
  ∀ j,P (p j) → b=true ∨ ∃ l,l < j ∧ p l=v
private def mark (v : Color) (b : Bool) (p : R) := b || decide (∃ j,p j=v)

private lemma nextFlag {n} (P : Color → Prop) (v : Color) (b : Bool) (p : R) (x : Fin n → R) :
    needs P v b (Fin.cons p x) ↔ inRow P v b p ∧ needs P v (mark v b p) x := by
  have h0 (i : Fin n) : 0 < i.succ := Nat.zero_lt_succ _
  unfold needs inRow
  rw [Fin.forall_fin_succ]
  simp [Fin.exists_fin_succ (n:=n),h0,mark,or_assoc]

private instance {n} (P : Color → Prop) [DecidablePred P] (v : Color)
    (b : Bool) (x : Fin n → R) : Decidable (needs P v b x) := by
  unfold needs;infer_instance

private abbrev P1 (c : Color) := 2 ≤ c.val ∧ c.val ≤ 4
private abbrev P2 (c : Color) := c.val = 3
private abbrev ok (p : R) := ¬Clash (p 0) (p 1) ∧ ¬Clash (p 1) (p 2)
private abbrev fits (p q : R) := ∀ j, ¬Clash (p j) (q j)
private abbrev can (m : Flags) (p : R) := ok p ∧
  inRow P1 1 m.1 p ∧ inRow P2 2 m.2 p
private abbrev valid {n} (m : Flags) (x : Fin n → R) :=
  needs P1 1 m.1 x ∧ needs P2 2 m.2 x
private def advance (m : Flags) (p : R) : Flags :=
  (mark 1 m.1 p, mark 2 m.2 p)

private abbrev chain {n} (x : Fin n → R) := (∀ i,ok (x i)) ∧
  ∀ i j,j.val=i.val+1 → fits (x i) (x j)

private lemma nextRow {n} (m : Flags) (p q : R) (x : Fin n → R) :
    (chain (Fin.cons p (Fin.cons q x)) ∧ valid m (Fin.cons p (Fin.cons q x))) ↔
    (can m p ∧ fits p q) ∧ (chain (Fin.cons q x) ∧ valid (advance m p) (Fin.cons q x)) := by
  have t : chain (Fin.cons p (Fin.cons q x)) ↔ (ok p ∧ fits p q) ∧ chain (Fin.cons q x) := by
    simp only [chain,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,
      Fin.cons_succ,Nat.add_right_cancel_iff,Nat.zero_ne_add_one,false_implies]
    grind
  rw [t]
  simp only [valid,can,nextFlag,advance]
  tauto

private def atB (b : Bool) (f : Bool → ℕ) := if b then f true else f false
private def atM (m : Flags) (f : Flags → ℕ) := atB m.1 fun a0 => atB m.2 fun a1 => f (a0,a1)
private lemma getM (m : Flags) (f : Flags → ℕ) : atM m f=f m := by
  have e (b : Bool) (g : Bool → ℕ) : atB b g=g b := by cases b <;> rfl
  simp only [atM,e]

private def Q : ℕ → Flags → R → ℕ
  | 0,m,p => if can m p then 1 else 0
  | n+1,m,p => if can m p then ∑ q ∈ univ.filter (fits p), atM (advance m p) (fun a => Q n a q) else 0
private lemma stepQ (n : ℕ) (m : Flags) (p : R) : Q (n+1) m p =
    if can m p then ∑ q ∈ univ.filter (fits p),Q n (advance m p) q else 0 := by
  simp only [Q,getM]

private lemma ways (n : ℕ) (m : Flags) (p : R) : Q n m p =
    ∑ x : Fin n → R, if chain (Fin.cons p x) ∧ valid m (Fin.cons p x) then 1 else 0 := by
  induction n generalizing m p with
  | zero =>
    simp [Q,chain,can,valid,Fin.forall_fin_succ,needs,inRow]
  | succ n ih =>
    rw [stepQ,sum_filter,ite_sum_zero,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    change _ = ∑ x : Fin n → R, if chain (Fin.cons p (Fin.cons q x)) ∧
      valid m (Fin.cons p (Fin.cons q x)) then 1 else 0
    rw [ih,ite_sum_zero,ite_sum_zero]
    simp only [nextRow]
    simp only [ite_and]

private def T (n : ℕ) := ∑ p ∈ univ.filter (fun p : R => p 0=0),Q n (false,false) p
private lemma total (n : ℕ) : a (n+1)=T n := by
  rw [a,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,T,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [ways,ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  change (if Valid (Fin.cons p x) then 1 else 0) = _
  simp only [← ite_and]
  apply if_congr _ rfl rfl
  have t (i : Fin (n+1)) : i.val=0 ↔ i=0 := Fin.val_eq_zero_iff
  have e (v : Fin (n+1) → R) : NoClash v ↔ chain v := by
    simp [NoClash,chain,ok,fits,Fin.forall_fin_succ (n:=2),Fin.forall_fin_succ (n:=1),Fin.forall_fin_succ (n:=0),eq_comm]
  simp [Valid,e,t,OrderOK,Before,valid,needs,P1,P2,forall_and,and_imp]
  tauto

private instance (priority:=high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s,P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 30000000 in
private lemma recQ (n : ℕ) (m : Flags) (p : R) (hp : p ∈ univ) :
    Q (n+3) m p + 448*Q (n+1) m p = 48*Q (n+2) m p + 1024*Q n m p := by
  induction n generalizing m p with
  | zero =>
    revert m p
    decide +kernel
  | succ n ih =>
    have r (i) : Q i.succ m p = if can m p then
        ∑ q ∈ univ.filter (fits p),Q i (advance m p) q else 0 := stepQ _ _ _
    simp only [Nat.succ_add,r]
    split
    · simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun q _ => ih _ _ (mem_univ _)
    simp

private lemma recA (n : ℕ) : a (n+4) + 448*a (n+2) = 48*a (n+3) + 1024*a (n+1) := by
  simp only [total,T,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ => recQ n _ _ (mem_univ _)

private lemma vals : a 1=3 ∧ a 2=80 ∧ a 3=2688 := by
  rw [total 0,total 1,total 2]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233124.main := by
  constructor
  · rw [mul_comm]
    ring_nf
    ext n
    simp only [map_sub,map_add,← map_ofNat C,coeff_mul_C,coeff_X_pow,coeff_X,
      coeff_mul_X_pow',coeff_mk]
    by_cases s : n ≤ 3
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have e := congrArg (Nat.cast (R:=ℤ)) (recA k)
    push_cast at e
    simp (disch:=omega) [Nat.add_sub_assoc]
    linear_combination e
  have sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have cube : Real.sqrt 17 ^ 3 = 17*Real.sqrt 17 := by rw [pow_succ,sq]
  have fourth : Real.sqrt 17 ^ 4 = 289 := by rw [show 4=2*2 by rfl,pow_mul,sq];norm_num
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 3
    · interval_cases n <;> norm_num [vals] <;> field_simp <;> ring_nf <;> simp only [cube] <;> ring
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have r := congrArg (Nat.cast (R:=ℝ)) (recA k)
    push_cast at r
    rw [ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),ih (k+3) (by omega) (by omega)] at r
    simp only [zpow_add₀ (by norm_num : (8:ℝ) ≠ 0),zpow_natCast,zpow_neg_one,pow_add] at r ⊢
    rw [eq_sub_of_add_eq r]
    field_simp
    ring_nf
    have fifth : Real.sqrt 17 ^ 5 = 289*Real.sqrt 17 := by rw [pow_succ,fourth]
    simp only [sq,cube,fourth,fifth]
    ring
