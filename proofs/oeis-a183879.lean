import OMAStatements.S_oeis_a183879

open OMA.S_oeis_a183879 Finset PowerSeries

private abbrev V := Fin 5
private abbrev Counts := V → ℕ
private def hist {n} (w : Fin n → V) (x : V) := #{j | w j=x}

-- Remove the specified position before asking for two distinct witnesses.
private def pairOK (c : Counts) (v x : V) :=
  let d (u : V) := c u - if u=v then 1 else 0
  0 < d x ∧ 0 < d (v-x) ∧ (x=v-x → 1 < d x)
private def accepts (c : Counts) := ∀ v, 0 < c v → ∃ x, pairOK c v x
private instance (c : Counts) : Decidable (accepts c) := by
  unfold accepts pairOK;infer_instance

private lemma good_iff {n} (w : Fin n → V) : Valid w ↔ accepts (hist w) := by
  have e (i : Fin n) (x : V) : #{j | w j=x ∧ j ≠ i} =
      hist w x - if x=w i then 1 else 0 := by
    have r : ({j | w j=x ∧ j ≠ i} : Finset _) = ({j | w j=x} : Finset _).erase i := by ext;simp [and_comm]
    rw [r,hist]
    split
    · rename_i h;rw [card_erase_of_mem (by simp [h])]
    next h => rw [erase_eq_of_notMem (by simp [Ne.symm h]),Nat.sub_zero]
  have t (i : Fin n) :
      (∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j + w k = w i) ↔ ∃ x,pairOK (hist w) (w i) x := by
    simp only [pairOK,← e,card_pos,one_lt_card,Finset.Nonempty,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,k,a,b,d,f⟩
      have h : w k=w i-w j := eq_sub_of_add_eq' f
      exact ⟨w j,⟨j,rfl,a⟩,⟨k,h,b⟩,fun g => ⟨j,⟨rfl,a⟩,k,⟨h.trans g.symm,b⟩,d⟩⟩
    rintro ⟨x,⟨j,rfl,a⟩,⟨k,h,b⟩,p⟩
    by_cases z : w j=w i-w j
    · obtain ⟨u,⟨s,l⟩,v,⟨r,m⟩,d⟩ := p z
      exact ⟨u,v,l,m,d,by rw [s,r];nth_rw 2 [z];abel⟩
    exact ⟨j,k,a,b,by rintro rfl;contradiction,by rw [h];abel⟩
  rw [accepts]
  have pos (v : V) : 0 < hist w v ↔ ∃ i,w i=v := by simp [hist,card_pos,Finset.Nonempty]
  simp only [pos,forall_exists_index,forall_apply_eq_imp_iff]
  exact forall_congr' t

private def cap (x : V) := if x=0 then 3 else 2

private abbrev State := V → Fin 4
private def pack (f : Counts) : State := fun i => ⟨min (cap i) (f i),by unfold cap;split <;> omega⟩
private def number (q : State) : Counts := fun i => (q i).val
private def addV (f : Counts) (x : V) := fun i => f i + if x=i then 1 else 0
private def nextS (q : State) (x : V) := pack (addV (number q) x)

private lemma capped (f : Counts) :
    accepts f ↔ accepts (fun i => min (cap i) (f i)) := by
  have u (v x : V) (h : x=v-x) (b : x=v) : x=0 := by
    subst v
    simpa using h
  have t (v x : V) : pairOK f v x ↔ pairOK (fun i => min (cap i) (f i)) v x := by
    have p (y : V) : 0 < min (cap y) (f y) - (if y=v then 1 else 0) ↔
        0 < f y - (if y=v then 1 else 0) := by unfold cap;split_ifs <;> omega
    simp only [pairOK,p]
    apply and_congr_right;intro _
    apply and_congr_right;intro _
    apply forall_congr';intro e
    by_cases a : x=v
    · simp only [a,show v=0 from a ▸ u v x e a,cap,if_true]
      omega
    simp only [if_neg a,cap]
    split <;> omega
  unfold accepts
  simp only [t]
  have p (v : V) : 0 < min (cap v) (f v) ↔ 0 < f v := by unfold cap;split <;> omega
  simp only [p]

private lemma same (f : Counts) : accepts (number (pack f)) ↔ accepts f := (capped f).symm

private def states : Finset State := {q : State | ∀ i,(q i).val ≤ cap i}
private lemma packed (f : Counts) : pack f ∈ states := by simp [states,pack]

-- Branch on each digit so repeated subproblems share a canonical state.
private def get4 (i : Fin 4) (f : Fin 4 → ℤ) :=
  match i.val with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | _ => f 3

private def atS (f : State → ℤ) (q : State) :=
  get4 (q 0) fun x0 => get4 (q 1) fun x1 => get4 (q 2) fun x2 => get4 (q 3) fun x3 => get4 (q 4) fun x4 => f ![x0,x1,x2,x3,x4]

private def Q (n : ℕ) : State → ℤ := n.rec (motive:=fun _ => State → ℤ)
  (fun q => if accepts (number q) then 1 else 0)
  (fun _ f q => ∑ v,atS f (nextS q v))

private lemma stepQ (n : ℕ) (q : State) : Q (n+1) q=∑ v,Q n (nextS q v) := by
  have e (i : Fin 4) (f : Fin 4 → ℤ) : get4 i f=f i := by fin_cases i <;> rfl
  have p (s : State) : ![s 0,s 1,s 2,s 3,s 4]=s := by funext i;fin_cases i <;> rfl
  change (∑ v,atS (Q n) (nextS q v))=_
  simp only [atS,e,p]

private lemma ways (n : ℕ) (f : Counts) : Q n (pack f) =
    ∑ w : Fin n → V, if accepts (f+hist w) then (1:ℤ) else 0 := by
  induction n generalizing f with
  | zero =>
    change (if accepts (number (pack f)) then (1:ℤ) else 0)=_
    have e (w : Fin 0 → V) : hist w=0 := by funext i;simp [hist]
    simp [e,same]
  | succ n ih =>
    rw [stepQ,← (Fin.consEquiv (fun _ => V)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    have t : nextS (pack f) v=pack (addV f v) := by
      funext i
      apply Fin.ext
      simp only [nextS,number,pack,addV]
      omega
    rw [t,ih]
    refine sum_congr rfl fun w _ => ?_
    have e : addV f v+hist w=f+hist (Fin.cons v w) := by
      funext i
      simp only [hist,card_filter,addV,Fin.sum_univ_succ,add_assoc,Pi.add_apply,Fin.cons_zero,Fin.cons_succ]
    rw [e];rfl

private lemma countQ (n : ℕ) : (a n:ℤ)=Q (n+2) (pack 0) := by
  rw [ways,a,card_filter]
  push_cast
  simp [good_iff]

private instance (priority:=high) (s : Finset State) (P : State → Prop) [DecidablePred P] :
    Decidable (∀ q ∈ s,P q) := Finset.decidableDforallFinset

set_option maxHeartbeats 12000000 in
private lemma recQ (n : ℕ) (q : State) (p : q ∈ states) :
    Q (n+12) q = 15*Q (n+11) q - 92*Q (n+10) q + 306*Q (n+9) q - 609*Q (n+8) q + 747*Q (n+7) q - 554*Q (n+6) q + 228*Q (n+5) q - 40*Q (n+4) q := by
  induction n generalizing q with
  | zero =>
    revert q
    decide +kernel
  | succ n ih =>
    have r (j : ℕ) : Q j.succ q=∑ v,Q j (nextS q v) := stepQ _ _
    simp only [Nat.succ_add,r,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun v _ => ih _ (packed _)

private lemma recA (n : ℕ) (h : 9 < n) :
    (a n:ℤ) = 15*a (n-1) - 92*a (n-2) + 306*a (n-3) - 609*a (n-4) + 747*a (n-5) - 554*a (n-6) + 228*a (n-7) - 40*a (n-8) := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+10 := ⟨n-10,by omega⟩
  simp only [countQ]
  exact recQ j _ (packed _)

set_option maxHeartbeats 8000000 in
private lemma vals : a 1=1 ∧ a 2=25 ∧ a 3=821 ∧ a 4=8361 ∧ a 5=57625 ∧ a 6=336617 ∧ a 7=1817149 ∧ a 8=9433849 ∧ a 9=48036737 := by
  have v : ∀ i : Fin 9,Q (i.val+1+2) (pack 0)=([1, 25, 821, 8361, 57625, 336617, 1817149, 9433849, 48036737] : List ℤ)[i.val]?.getD 0 := by decide +kernel
  simp_rw [← countQ] at v
  simp [Fin.forall_fin_succ] at v
  exact_mod_cast v

set_option maxHeartbeats 3500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183879.main := by
  refine ⟨vals.1,?_,recA,?_⟩
  · intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases sm : n ≤ 9
      · interval_cases n <;> norm_num [vals]
      obtain ⟨j,rfl⟩ : ∃ j,n=j+10 := ⟨n-10,by omega⟩
      rw [recA _ (by omega)]
      simp (disch:=omega) only [Nat.add_sub_assoc,Nat.reduceSub]
      rw [ih (j+2) (by omega) (by omega),
        ih (j+3) (by omega) (by omega),
        ih (j+4) (by omega) (by omega),
        ih (j+5) (by omega) (by omega),
        ih (j+6) (by omega) (by omega),
        ih (j+7) (by omega) (by omega),
        ih (j+8) (by omega) (by omega),
        ih (j+9) (by omega) (by omega)]
      push_cast
      simp only [pow_add]
      ring
  have x (n : ℕ) : coeff n (gf*X) = if 1 ≤ n then coeff (n-1) gf else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' gf 1 n
  ring_nf
  ext n
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_X,coeff_X_pow,x,coeff_mul_X_pow']
  simp only [gf,coeff_mk]
  by_cases sm : n ≤ 9
  · interval_cases n <;> norm_num [vals]
  obtain ⟨j,rfl⟩ : ∃ j,n=j+10 := ⟨n-10,by omega⟩
  have v := recA (j+10) (by omega)
  simp (disch:=omega) [Nat.add_sub_assoc] at v ⊢
  linarith
