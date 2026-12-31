import OMAStatements.S_oeis_a239530

open OMA.S_oeis_a239530 PowerSeries Finset
private abbrev R := Fin 2 → Fin 3
private abbrev ok (p : R) := p 0≠p 1
private abbrev near {n} (x : Fin n → R) (i : Fin n) (j : Fin 2) :=
  ∃ k,(k.val+1=i.val ∨ i.val+1=k.val) ∧ x k j=x i j
private abbrev path {n} (p : R) (x : Fin n → R) :=
  (∀ i,ok (x i)) ∧ ∀ i j,(i.val=0 ∧ p j=x i j) ∨ near x i j

private lemma condIff {n} (x : Fin n → R) :
    Cond x ↔ (∀ i,ok (x i)) ∧ ∀ i j,near x i j := by
  simp [Cond,Fin.forall_fin_succ,ok,near]
  grind

private lemma first {n} (x : Fin (n+1) → R) (h : ok (x 0)) :
    RowMajorNew x ↔ x 0 0=0 ∧ x 0 1=1 := by
  have z0 : (0 : Fin (n+1)).val=0 := rfl
  have c : x 0 0 ≠ x 0 1 := h
  constructor
  · intro z
    have a : x 0 0=0 := by
      by_contra r
      obtain ⟨i,j,t,_⟩ := z 0 0 0 (Fin.pos_of_ne_zero r)
      simp at t
    refine ⟨a,?_⟩
    by_contra b
    obtain ⟨i,j,t,g⟩ := z 0 1 1 (by omega)
    rw [show i=0 by omega,show j=0 by omega,a] at g
    contradiction
  rintro ⟨a,b⟩ i j v t
  rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
  · exact ⟨0,0,by by_contra e;rw [show i=0 by omega,show j=0 by omega,a] at t;omega,a⟩
  refine ⟨0,1,?_,b⟩
  by_contra e
  rw [show i=0 by omega] at t
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega

-- The first row is 01, so a fictitious preceding row 10 supplies no match.
private lemma init {n} (x : Fin (n+1) → R) :
    Cond x ∧ RowMajorNew x ↔ x 0= ![0,1] ∧ path ![1,0] x := by
  have e : x 0= ![0,1] ↔ x 0 0=0 ∧ x 0 1=1 := by
    simp [funext_iff,Fin.forall_fin_succ]
  rw [condIff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨e.mpr ((first x (a 0)).mp c),a,fun i j => Or.inr (b i j)⟩
  rintro ⟨u,a,b⟩
  refine ⟨⟨a,?_⟩,(first x (a 0)).mpr (e.mp u)⟩
  intro i j
  rcases b i j with ⟨h,d⟩|g
  · rw [show i=0 from Fin.ext h,u] at d
    fin_cases j <;> contradiction
  exact g

private abbrev fits (p q r : R) := ok q ∧ ∀ j,p j=q j ∨ q j=r j
private lemma step {n} (p q r : R) (x : Fin n → R) :
    path p (Fin.cons q (Fin.cons r x)) ↔ fits p q r ∧ path q (Fin.cons r x) := by
  simp only [path,near,fits,Fin.forall_fin_succ (n:=n+1),Fin.exists_fin_succ (n:=n+1),
    Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,Nat.add_right_cancel_iff]
  have h (j : Fin 2) : (∃ k : Fin (n+1),0=k.val ∧ (Fin.cons r x : Fin (n+1) → R) k j=q j) ↔ q j=r j := by
    simp [Fin.val_eq_zero_iff,eq_comm]
  simp only [Nat.add_one_ne_zero,false_and,false_or,or_false,
    true_and,h]
  grind

private def Q : ℕ → R → R → ℕ
  | 0,p,q => if ok q ∧ p=q then 1 else 0
  | n+1,p,q => ∑ r ∈ univ.filter (fits p q),Q n q r
private lemma ways (n : ℕ) (p q : R) : Q n p q =
    ∑ x : Fin n → R,if path p (Fin.cons q x) then 1 else 0 := by
  induction n generalizing p q with
  | zero => simp [Q,path,near,funext_iff]
  | succ n ih =>
    rw [Q,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [ih,ite_sum_zero]
    refine sum_congr rfl fun x _ => ?_
    rw [← ite_and]
    exact if_congr (step p q r x).symm rfl rfl

private lemma total (n : ℕ) : a n=Q n ![1,0] ![0,1] := by
  rw [a,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,sum_eq_single ![0,1],ways]
  · refine sum_congr rfl fun x _ => ?_
    exact if_congr ((init (Fin.cons ![0,1] x)).trans (and_iff_right rfl)) rfl rfl
  · intro p _ h
    exact sum_eq_zero fun x _ => if_neg (fun t => h ((init (Fin.cons p x)).mp t).1)
  simp

private instance (priority:=high) (s : Finset R) (F : R → Prop) [DecidablePred F] :
    Decidable (∀ p ∈ s,F p) := Finset.decidableDforallFinset

private lemma recQ (n : ℕ) (p q : R) (hp : p ∈ univ) (hq : q ∈ univ) :
    Q (n+3) p q + 3*Q n p q=2*Q (n+2) p q + 4*Q (n+1) p q := by
  induction n generalizing p q with
  | zero => revert p q;decide +kernel
  | succ n ih =>
    have e (i : ℕ) : Q i.succ p q=∑ r ∈ univ.filter (fits p q),Q i q r := by rw [Q]
    simp only [Nat.succ_add,e,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun r _ => ih _ _ hq (mem_univ _)

private lemma vals : a 0=0 ∧ a 1=1 ∧ a 2=1 := by simp only [total]; decide +kernel
private lemma recA (n : ℕ) : a (n+3)+3*a n = 2*a (n+2)+4*a (n+1) := by
  simp only [total]
  exact recQ n _ _ (mem_univ _) (mem_univ _)

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239530.main := by
  constructor
  · ring_nf
    ext n
    by_cases s : n ≤ 2
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow']; norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    split
    next t =>
      have z : (a k:ℚ)=0 := by rw [t,vals.1];rfl
      linarith only [e,z]
    linear_combination e
  intro n hn
  rw [zpow_neg,zpow_natCast]
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 3
    · interval_cases n <;> norm_num [vals,show a 3=6 by rw [total]; decide +kernel] <;>
        ring_nf <;> simp only [s,show Real.sqrt 5^4=25 by linear_combination (Real.sqrt 5^2+5)*s] <;> ring
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have e := congrArg (Nat.cast (R:=ℝ)) (recA (k+1))
    push_cast at e
    rw [ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),
      ih (k+3) (by omega) (by omega)] at e
    have r (x : ℝ) (u : x^2=4-2*x) :
        x^(k+4)=4*x^(k+3)+16*x^(k+2)-24*x^(k+1) := by
      simp only [pow_add]
      linear_combination x^k*x*(x-6)*u
    rw [r (-1+Real.sqrt 5) (by linear_combination s),r (-1-Real.sqrt 5) (by linear_combination s)]
    simp only [pow_add] at e ⊢
    linear_combination e
