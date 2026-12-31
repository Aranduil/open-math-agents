import OMAStatements.S_oeis_a223228

open OMA.S_oeis_a223228 Finset PowerSeries

private abbrev V := Fin 12
private abbrev R := Fin 3 → V
private def N (b : V) := univ.filter (adj b)
private abbrev row (p : R) := p 0 ∈ N (p 1) ∧ p 2 ∈ N (p 1)
private abbrev fits (p q : R) := p 0 ∈ N (q 1) ∧ p 2 ∈ N (q 1) ∧
  q 0 ∈ N (p 1) ∧ q 2 ∈ N (p 1)
private abbrev legal {n} (x : Fin n → R) :=
  (∀ i,row (x i)) ∧ ∀ i j,j.val=i.val+1 → fits (x i) (x j)
private abbrev starts (b : V) (L U : Finset V) (p : R) := p 1=b ∧ p 0 ∈ L ∧ p 2 ∈ U
private def paths (n : ℕ) (b : V) (L U : Finset V) :=
  ∑ x : Fin (n+1) → R,if legal x ∧ starts b L U (x 0) then 1 else 0

private lemma total (n : ℕ) : a (n+1)=∑ b,paths n b {0} univ := by
  have sym (x y : V) : adj x y ↔ adj y x := or_comm
  have u (p : R) : (∀ j k,k.val=j.val+1 → adj (p j) (p k)) ↔ row p := by
    simp [Fin.forall_fin_succ,row,N,sym (p 0) (p 1)]
  have v (p q : R) : (∀ j k,k.val=j.val+1 → adj (p j) (q k) ∧ adj (p k) (q j)) ↔ fits p q := by
    simp [Fin.forall_fin_succ,fits,N,sym (p 0) (q 1),sym (p 2) (q 1)]
    simp only [and_comm,and_left_comm,and_assoc]
  rw [a,card_filter]
  unfold paths
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun b (x : Fin (n+1) → R) =>
    if legal x ∧ starts b {0} univ (x 0) then 1 else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x 0 1)]
  · have e (i : Fin (n+1)) : i.val=0 ↔ i=0 := Fin.val_eq_zero_iff
    simp only [e,forall_eq,u,v,starts,mem_singleton,mem_univ,and_true,true_and,legal]
    exact if_congr and_comm rfl rfl
  · intro b _ h
    simp [starts,Ne.symm h]
  simp

private lemma rows (b : V) (L U : Finset V) :
    (∑ p : R,if starts b L U p then 1 else 0)= #L*#U := by
  let E : V × V × V ≃ R :=
    ⟨fun p => ![p.2.1,p.1,p.2.2],fun p => (p 1,p 0,p 2),fun _ => rfl,
      fun p => by funext i;fin_cases i <;> rfl⟩
  rw [← E.sum_comp,Fintype.sum_prod_type]
  change (∑ d : V,∑ p : V × V,if d=b ∧ p.1 ∈ L ∧ p.2 ∈ U then 1 else 0) = _
  simp only [Fintype.sum_prod_type,ite_and,← ite_sum_zero]
  simp

private lemma single (b : V) (L U : Finset V) :
    paths 0 b L U = #(L ∩ N b)*#(U ∩ N b) := by
  rw [paths,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,← rows b]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique]
  change (if legal (Fin.cons p _) ∧ starts b L U p then 1 else 0) = _
  simp only [legal,row,starts,mem_inter]
  apply if_congr _ rfl rfl
  simp [Fin.forall_fin_succ]
  grind

-- Given consecutive middle vertices, the left and right choices are independent.
private lemma step (n : ℕ) (b : V) (L U : Finset V) : paths (n+1) b L U =
    ∑ d,#(L ∩ N b ∩ N d)*#(U ∩ N b ∩ N d)*paths n d (N b) (N b) := by
  rw [paths,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [paths,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x 0 1)]
  · rw [← rows b,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    have h : legal (Fin.cons p x) ↔ row p ∧ fits p (x 0) ∧ legal x := by
      simp only [legal,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
        Nat.add_right_cancel_iff,Nat.zero_ne_add_one,false_implies,true_and]
      grind
    change (if legal (Fin.cons p x) ∧ starts b L U p then 1 else 0) = _
    simp only [h,ite_mul,zero_mul,one_mul,← ite_and]
    apply if_congr _ rfl rfl
    simp only [row,fits,starts,mem_inter]
    grind
  · intro d _ h; simp [starts,Ne.symm h]
  simp

private def H : ℕ → V → V → ℕ
  | 0,c,b => #(N c ∩ N b)*#(N c ∩ N b)
  | n+1,c,b => ∑ d,#(N c ∩ N b ∩ N d)*#(N c ∩ N b ∩ N d)*H n b d
private lemma count (n : ℕ) (c b : V) : paths n b (N c) (N c)=H n c b := by
  induction n generalizing b c with
  | zero => exact single _ _ _
  | succ n ih => simp only [step,ih,H]

private def T (n : ℕ) :=
  ∑ b : V,∑ d : V,#(({0} : Finset V) ∩ N b ∩ N d)*#(univ ∩ N b ∩ N d)*H n b d
private lemma reduce (n : ℕ) : a (n+2)=T n := by
  rw [total]
  simp only [step,count,T]

set_option maxHeartbeats 6000000 in
private lemma recH (n : ℕ) (c b : V) :
    H (n+2) c b + 90*H n c b = 35*H (n+1) c b := by
  induction n generalizing b c with
  | zero => revert c b;decide +kernel
  | succ n ih =>
    have e (i : ℕ) : H i.succ c b =
        ∑ d,#(N c ∩ N b ∩ N d)*#(N c ∩ N b ∩ N d)*H i b d := by rw [H]
    simp only [Nat.succ_add,e,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_left_comm 90,mul_left_comm 35,← mul_add,ih]

private lemma vals : a 1=25 ∧ a 2=785 ∧ a 3=25225 := by
  rw [total 0,reduce 0,reduce 1]
  simp only [single]
  decide +kernel

private lemma recA (n : ℕ) : a (n+3)+90*a (n+1)=35*a (n+2) := by
  cases n with
  | zero => norm_num [vals]
  | succ n =>
    simp only [Nat.succ_add,reduce,T,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
    rw [mul_left_comm 90,mul_left_comm 35,← mul_add,recH]

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223228.main := by
  constructor
  · ring_nf
    ext n
    by_cases s : n ≤ 2
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'];norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  intro n hn
  rw [Real.rpow_sub (by norm_num),Real.rpow_neg_one,Real.rpow_natCast]
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 865)
  have z : Real.sqrt 865 ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> norm_num [vals] <;> field_simp <;> ring_nf

      simp only [show Real.sqrt 865 ^ 3 = 865*Real.sqrt 865 by linear_combination Real.sqrt 865*s]
      ring
    obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
    have e := congrArg (Nat.cast (R:=ℝ)) (recA k)
    push_cast at e
    rw [ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega)] at e
    have r (x : ℝ) (u : x^2=70*x-360) : x^(k+3)=70*x^(k+2)-360*x^(k+1) := by
      simp only [pow_add]
      linear_combination x^k*x*u
    rw [r (35-Real.sqrt 865) (by linear_combination s),r (35+Real.sqrt 865) (by linear_combination s)]
    simp only [pow_add] at e ⊢
    linear_combination e
