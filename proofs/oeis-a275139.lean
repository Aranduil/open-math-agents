import OMAStatements.S_oeis_a275139

open OMA.S_oeis_a275139 PowerSeries Finset

private abbrev R := Fin 5 → Fin 3
private abbrev P := Fin 3 → Fin 3
private def front (r : R) : P := fun i => r ⟨i.val,by omega⟩
private def ok (r : R) := ∀ j : Fin 4,r ⟨j.val,by omega⟩ ≠ r ⟨j.val+1,by omega⟩
private def fits (p : P) (r : R) := ∀ j : Fin 3,p j ≠ r ⟨j.val+2,by omega⟩
private instance (r) : Decidable (ok r) := by unfold ok;infer_instance
private instance (p r) : Decidable (fits p r) := by unfold fits;infer_instance
private abbrev chain {n} (x : Fin n → R) := (∀ i,ok (x i)) ∧
  ∀ i k,k.val=i.val+1 ∨ k.val=i.val+2 → fits (front (x i)) (x k)

private lemma bridge {n} (x : Fin n → R) : Cond offs x ↔ chain x := by
  have e (i k : Fin n) (j l : Fin 5) :
      ((i : ℤ)-k,(j : ℤ)-l) ∈ offs ↔ (k=i ∧ l.val=j.val+1) ∨
        ((k.val=i.val+1 ∨ k.val=i.val+2) ∧ l.val=j.val+2) := by
    simp [offs];omega
  constructor
  · intro h
    exact ⟨fun i j => h _ _ _ _ ((e _ _ _ _).mpr (.inl ⟨rfl,rfl⟩)),
      fun i k z j => h _ _ _ _ ((e _ _ _ _).mpr (.inr ⟨z,rfl⟩))⟩
  rintro ⟨h,v⟩ k i l j t
  rcases (e _ _ _ _).mp t with ⟨rfl,a⟩|⟨z,a⟩
  · rw [show l=⟨j.val+1,by omega⟩ from Fin.ext a]
    exact h _ ⟨j.val,by omega⟩
  rw [show l=⟨j.val+2,by omega⟩ from Fin.ext a]
  exact v i k z ⟨j.val,by omega⟩

private lemma first {n} (x : Fin (n+1) → R) (h : ok (x 0)) :
    RowMajorNew x ↔ x 0 0=0 ∧ x 0 1=1 := by
  have z0 : (0 : Fin (n+1)).val=0 := rfl
  have c : x 0 0 ≠ x 0 1 := h 0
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

-- The next two rows see only the first three entries of a previous row.
private abbrev path {n} (p q : P) (x : Fin n → R) := chain x ∧
  ∀ i,(i.val=0 → fits p (x i)) ∧ (i.val=0 ∨ i.val=1 → fits q (x i))
private lemma dropFirst {n} (r : R) (x : Fin n → R) :
    chain (Fin.cons r x) ↔ ok r ∧ path (front r) (front r) x := by
  simp only [path,chain,Fin.forall_fin_succ (n:=n),Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
  grind
private lemma peel {n} (p q : P) (r : R) (x : Fin n → R) :
    path p q (Fin.cons r x) ↔ (ok r ∧ fits p r ∧ fits q r) ∧ path q (front r) x := by
  simp only [path,dropFirst,Fin.forall_fin_succ (n:=n),Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
  grind

private def rows := univ.filter ok
private def moves (p q : P) := rows.filter fun r => fits p r ∧ fits q r
private def Q : ℕ → P → P → ℕ
  | 0,_,_ => 1
  | n+1,p,q => ∑ r ∈ moves p q,Q n q (front r)

private lemma ways (n : ℕ) (p q : P) :
    Q n p q = ∑ x : Fin n → R, if path p q x then 1 else 0 := by
  induction n generalizing p q with
  | zero => simp [Q,path,chain]
  | succ n ih =>
    rw [Q,moves,rows,sum_filter,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    change _ = ∑ x : Fin n → R, if path p q (Fin.cons r x) then 1 else 0
    simp_rw [peel,ih,ite_sum_zero,ite_and]

private def heads := rows.filter fun r => r 0=0 ∧ r 1=1
private def T (n : ℕ) := ∑ r ∈ heads,Q n (front r) (front r)
private lemma total (n : ℕ) : a (n+1)=T n := by
  rw [a,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,
    T,heads,rows,sum_filter,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [ways,ite_sum_zero,ite_sum_zero]
  refine sum_congr rfl fun x _ => ?_
  change (if Cond offs (Fin.cons r x) ∧ RowMajorNew (Fin.cons r x) then 1 else 0) = _
  simp only [bridge,dropFirst,← ite_and]
  by_cases h : ok r
  · have e := first (Fin.cons r x) (by simpa using h)
    simp only [e,Fin.cons_zero]
    exact if_congr (by tauto) rfl rfl
  simp [h]

private def prefixes := rows.image front
private instance (priority:=high) (s : Finset P) (F : P → Prop) [DecidablePred F] :
    Decidable (∀ p ∈ s,F p) := Finset.decidableDforallFinset

set_option maxHeartbeats 9000000 in
private lemma recQ (n : ℕ) (p q : P) (hp : p ∈ prefixes) (hq : q ∈ prefixes) :
    Q (n+4) p q = 3*Q (n+3) p q+5*Q (n+2) p q+Q (n+1) p q := by
  induction n generalizing p q with
  | zero => revert p q;decide +kernel
  | succ n ih =>
    have step (i : ℕ) : Q i.succ p q = ∑ r ∈ moves p q,Q i q (front r) := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun r g => ih q (front r) hq (mem_image_of_mem _ (mem_filter.mp g).1)

private lemma recA (k : ℕ) : a (k+5) = 3*a (k+4)+5*a (k+3)+a (k+2) := by
  simp only [total,T,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r h => ?_
  have m : front r ∈ prefixes := mem_image_of_mem _ (mem_filter.mp h).1
  exact recQ k _ _ m m

private lemma vals : a 1=8 ∧ a 2=144 ∧ a 3=528 ∧ a 4=2320 := by
  rw [total 0,total 1,total 2,total 3]
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275139.main := by
  constructor
  · ring_nf
    ext n
    by_cases s : n ≤ 4
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  intro n h
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have z : Real.sqrt 5 ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases t : n ≤ 4
    · interval_cases n <;> norm_num [vals] <;> field_simp <;> ring_nf <;>
        simp only [show Real.sqrt 5 ^ 3 = 5*Real.sqrt 5 by linear_combination Real.sqrt 5*s] <;> ring
    obtain ⟨k,rfl⟩ : ∃ k,n=k+5 := ⟨n-5,by omega⟩
    have e := congrArg (Nat.cast (R:=ℝ)) (recA k)
    push_cast at e
    rw [ih (k+2) (by omega) (by omega),ih (k+3) (by omega) (by omega),
      ih (k+4) (by omega) (by omega)] at e
    have r (x : ℝ) (u : x^2=4*x+1) :
        x^(k+5)=3*x^(k+4)+5*x^(k+3)+x^(k+2) := by
      simp only [pow_add]
      linear_combination x^k*x^2*(x+1)*u
    rw [r (2-Real.sqrt 5) (by linear_combination s),r (2+Real.sqrt 5) (by linear_combination s)]
    simp only [pow_add] at e ⊢
    linear_combination e
