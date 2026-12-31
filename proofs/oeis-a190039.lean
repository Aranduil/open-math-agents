import OMAStatements.S_oeis_a190039

open Finset PowerSeries OMA.S_oeis_a190039
private abbrev L := Fin 8

private abbrev allowed (p q r d : L) := d=p ∨ d=q ∨ d=r ∨
  d.val=p.val+q.val ∨ d.val=p.val+r.val ∨ d.val=q.val+r.val
private abbrev startV (p q r : L) := r=p ∨ r=q ∨ r.val=p.val+q.val
private abbrev tripleV {n} (p q r : L) (x : Fin n → L) : Fin (n+3) → L :=
  Fin.cons p (Fin.cons q (Fin.cons r x))
private abbrev restV {n} (x : Fin (n+3) → L) := Monotone x ∧
  (x (Fin.last (n+2))).val=7 ∧ ∀ i,3 ≤ i.val → okAt x i

private lemma shiftV {n} (p : L) (x : Fin n → L) (i : Fin n) (hi : 3 ≤ i.val) :
    okAt (Fin.cons p x) i.succ ↔ okAt x i := by
  simp [okAt,Fin.exists_fin_succ (n:=n),show ¬ i.val ≤ 2 by omega,Nat.add_assoc,← and_assoc]

private lemma monoV {n} (p : L) (x : Fin (n+1) → L) :
    Monotone (Fin.cons p x) ↔ p ≤ x 0 ∧ Monotone x := by
  simp [Monotone,Fin.forall_fin_succ (n:=n+1)]
  intro h
  exact ⟨fun t => t 0,fun t i => t.trans (h _ _ (Fin.zero_le _))⟩

private instance {n} (x : Fin (n+3) → L) : Decidable (restV x) := by
  unfold restV okAt Monotone
  infer_instance

private lemma firstV {n} (p q r : L) (x : Fin n → L) :
    good (tripleV p q r x) ↔ startV p q r ∧ restV (tripleV p q r x) := by
  let y := tripleV p q r x
  let idx := (0 : Fin (n+1)).succ.succ
  have e : okAt y idx ↔ startV p q r := by
    simp only [okAt,idx,y,tripleV,startV,Fin.exists_fin_succ (n:=n+1),
      Fin.exists_fin_succ (n:=n+2),Fin.cons_zero,Fin.cons_succ,
      Fin.succ_lt_succ_iff,Fin.val_succ,Fin.val_zero]
    simp only [Fin.lt_def,ne_eq,Fin.ext_iff,Fin.val_succ,Fin.val_zero]
    simp
    omega
  unfold good restV
  change (Monotone y ∧ _ ∧ _) ↔ _
  have u : (∀ i : Fin (n+3),2 ≤ i.val → okAt y i) ↔
      startV p q r ∧ ∀ i,3 ≤ i.val → okAt y i := by
    refine ⟨fun h => ⟨e.mp (h idx le_rfl),fun i hi => h i (by omega)⟩,?_⟩
    rintro ⟨a,b⟩ i hi
    by_cases h : i=idx
    · exact h ▸ e.mpr a
    exact b i (by have v : i.val≠idx.val := fun e => h (Fin.ext e); change i.val≠2 at v;omega)
  unfold y at u
  rw [u]
  tauto

set_option maxHeartbeats 800000 in
private lemma nextV {n} (p q r d : L) (x : Fin n → L) :
    restV (tripleV p q r (Fin.cons d x)) ↔
      (p ≤ q ∧ allowed p q r d) ∧ restV (tripleV q r d x) := by
  let y := tripleV q r d x
  let idx := (0 : Fin (n+1)).succ.succ.succ
  have e : okAt (Fin.cons p y) idx ↔ allowed p q r d := by
    simp only [okAt,idx,y,tripleV,allowed,Fin.exists_fin_succ (n:=n+1),
      Fin.exists_fin_succ (n:=n+2),Fin.exists_fin_succ (n:=n+3),Fin.cons_zero,Fin.cons_succ,
      Fin.succ_lt_succ_iff,Fin.val_succ,Fin.val_zero]
    simp only [Fin.lt_def,ne_eq,Fin.ext_iff,Fin.val_succ,Fin.val_zero]
    simp
    omega
  have u : (∀ i : Fin (n+4),3 ≤ i.val → okAt (Fin.cons p y) i) ↔
      allowed p q r d ∧ ∀ i,3 ≤ i.val → okAt y i := by
    refine ⟨fun h => ⟨e.mp (h idx le_rfl),fun i hi => (shiftV p y i hi).mp (h i.succ (by rw [Fin.val_succ];omega))⟩,?_⟩
    rintro ⟨a,b⟩ i hi
    by_cases h : i=idx
    · exact h ▸ e.mpr a
    have ht : 3 < i.val := by have v : i.val≠idx.val := fun e => h (Fin.ext e); change i.val≠3 at v;omega
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i≠0 by intro t; rw [t,Fin.val_zero] at ht;omega)
    rw [Fin.val_succ] at ht
    exact (shiftV p y j (by omega)).mpr (b j (by omega))
  change restV (Fin.cons p y) ↔ _ ∧ restV y
  rw [restV,monoV,u,← Fin.succ_last,Fin.cons_succ,restV,show y 0=q by rfl]
  tauto

private def W : ℕ → L → L → L → ℕ
  | 0,p,q,r => if p ≤ q ∧ q ≤ r ∧ r.val=7 then 1 else 0
  | n+1,p,q,r => ∑ d,if p ≤ q ∧ allowed p q r d then W n q r d else 0
private def T (n : ℕ) := ∑ p,∑ q,∑ r,if startV p q r then W n p q r else 0

private lemma peelV (k) (f : (Fin (k+1) → L) → ℕ) :
    ∑ x,f x = ∑ p,∑ y,f (Fin.cons p y) := by
  rw [← (Fin.consEquiv (fun _ => L)).sum_comp,Fintype.sum_prod_type]
  rfl

private lemma ways (n : ℕ) (p q r : L) :
    W n p q r=∑ x : Fin n → L,if restV (tripleV p q r x) then 1 else 0 := by
  induction n generalizing p q r with
  | zero =>
    rw [W,Fintype.sum_unique]
    apply if_congr _ rfl rfl
    simp only [restV,tripleV,monoV,← Fin.succ_last,Fin.cons_succ]
    have e (x : Fin 1 → L) : Monotone x := by intro i j _;rw [Subsingleton.elim i j]
    simp [e,show (Fin.last 0)=(0:Fin 1) by rfl]
    tauto
  | succ n ih =>
    rw [W,peelV]
    refine sum_congr rfl fun d _ => ?_
    simp only [ih,ite_sum_zero,nextV,ite_and]

private lemma total (n : ℕ) : a (n+1)=T n := by
  rw [a,card_filter,T]
  simp only [peelV (n+2),peelV (n+1),peelV n,ways,ite_sum_zero]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun x _ => ?_
  rw [← ite_and]
  exact if_congr (firstV p q r x) rfl rfl

private lemma recW (n : ℕ) (p q r : L) :
    W (n+8) p q r + W (n+6) p q r = 2 * W (n+7) p q r := by
  induction n generalizing p q r with
  | zero =>
    revert p q r
    decide +kernel
  | succ n ih =>
    simp only [Nat.succ_add]
    rw [W,W,W,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    split
    · exact ih _ _ _
    simp

private lemma recA (n : ℕ) : a (n+9) + a (n+7) = 2*a (n+8) := by
  rw [total,total,total]
  simp only [T,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  split
  · exact recW n p q r
  simp

private lemma vals : a 1=11 ∧ a 2=17 ∧ a 3=22 ∧ a 4=31 ∧ a 5=43 ∧ a 6=60 ∧ a 7=80 ∧ a 8=100 := by
  simp only [total]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a190039.main := by
  have e (n) (h : 7 < n) : (a n:ℤ) = 2*a (n-1)-a (n-2) := by
    by_cases t : n=8
    · norm_num [t,vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    have v := congrArg (Nat.cast (R:=ℤ)) (recA k)
    push_cast at v
    simp [Nat.add_sub_assoc]
    linear_combination v
  refine ⟨?_,e⟩
  ring_nf
  ext n
  simp only [map_sub,map_add,← map_ofNat C,coeff_mul_C,coeff_X_pow,coeff_X,coeff_mul_X_pow',coeff_mk]
  by_cases h : n ≤ 7
  · interval_cases n <;> norm_num [vals]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
  have v := congrArg (Int.cast (R:=ℚ)) (e (k+8) (by omega))
  simp [Nat.add_sub_assoc] at v
  simp (disch:=omega) [Nat.add_sub_assoc]
  linear_combination v
