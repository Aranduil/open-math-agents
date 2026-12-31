import OMAStatements.S_oeis_a183906

open OMA.S_oeis_a183906 Finset PowerSeries

private abbrev V := Fin 4
private abbrev Counts := V → ℕ
private def hist {n} (w : Fin n → V) (x : V) := #{j | w j=x}
private def cap (x : V) := if x=0 then 3 else 2

-- Remove the specified position before asking for two distinct witnesses.
private def pairOK (c : Counts) (v x : V) :=
  let d (u : V) := c u - if u=v then 1 else 0
  0 < d x ∧ 0 < d (v-x) ∧ (x=v-x → 1 < d x)
private def accepts (c : Counts) := ∀ v, 0 < c v → ∃ x, pairOK c v x
private instance (c : Counts) : Decidable (accepts c) := by
  unfold accepts pairOK;infer_instance

private lemma good_iff {n} (w : Fin n → V) : Good w ↔ Monotone w ∧ accepts (hist w) := by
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
  refine and_congr_right fun _ => ?_
  rw [accepts]
  have pos (v : V) : 0 < hist w v ↔ ∃ i,w i=v := by simp [hist,card_pos,Finset.Nonempty]
  simp only [pos,forall_exists_index,forall_apply_eq_imp_iff]
  exact forall_congr' fun i => (show _ ↔ ∃ j k,j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ w j+w k=w i by
    simp only [Fin.ext_iff,Fin.val_add]).trans (t i)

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

private instance (n : ℕ) : DecidablePred (@Good n) := fun w => by
  unfold Good Monotone;infer_instance

-- A sorted tuple is uniquely specified by its multiplicities.
private lemma diagram {n} (w : Fin n → V) (v : V) :
    hist w v=(List.ofFn w : Multiset V).count v := by
  rw [← Fin.univ_val_map,Multiset.count_map]
  simp only [hist,Finset.card,filter_val,eq_comm]

private def num (n : ℕ) := #{w : Fin n → V | Good w}
private lemma count_eq (n : ℕ) : (num n : ℤ) =
    ∑ f ∈ finsuppAntidiag (univ : Finset V) n, if accepts f then (1:ℤ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  unfold num
  apply card_bij (fun w _ => Finsupp.equivFunOnFinite.symm (hist w))
  · intro w h
    have g := (good_iff w).mp (mem_filter.mp h).2
    simp only [mem_filter,mem_finsuppAntidiag,subset_univ,and_true,
      Finsupp.coe_equivFunOnFinite_symm]
    refine ⟨?_,g.2⟩
    exact (card_eq_sum_card_fiberwise (f:=w) (s:=univ) (t:=univ) (by simp)).symm.trans (by simp)
  · intro w h y k e
    have m : hist w=hist y := Finsupp.equivFunOnFinite.symm.injective e
    have r : (List.ofFn w : Multiset V)=List.ofFn y := by
      apply Multiset.ext.mpr
      intro v
      rw [← diagram,← diagram,m]
    have p (x : Fin n → V) (u : Good x) : (List.ofFn x).Pairwise (· ≤ ·) :=
      List.sortedLE_iff_pairwise.mp ((good_iff x).mp u).1.sortedLE_ofFn
    exact List.ofFn_injective ((Multiset.coe_eq_coe.mp r).eq_of_pairwise'
      (p w (mem_filter.mp h).2) (p y (mem_filter.mp k).2))
  intro f h
  simp only [mem_filter,mem_finsuppAntidiag,subset_univ,and_true] at h
  have g : (⇑f) ∈ piAntidiag univ n := mem_piAntidiag.mpr ⟨h.1,fun i _ => mem_univ i⟩
  rw [← map_sym_eq_piAntidiag] at g
  obtain ⟨⟨s,a⟩,_,d⟩ := mem_map.mp g
  let l := s.sort (· ≤ ·)
  have b : l.length=n := by rw [show l=s.sort (· ≤ ·) from rfl,Multiset.length_sort];exact a
  let w : Fin n → V := fun i => l.get (i.cast b.symm)
  have e : List.ofFn w=l := by rw [show List.ofFn w=List.ofFn l.get from (List.ofFn_congr b l.get).symm,List.ofFn_get]
  have m : hist w=⇑f := by
    funext v
    rw [diagram,e,show (l : Multiset V)=s from Multiset.sort_eq _ _]
    exact congrFun d v
  have u : Monotone w := by
    rw [← List.sortedLE_ofFn_iff,e,List.sortedLE_iff_pairwise]
    exact Multiset.pairwise_sort _ _
  refine ⟨w,mem_filter.mpr ⟨mem_univ _,(good_iff w).mpr ⟨u,m.symm ▸ h.2⟩⟩,?_⟩
  exact DFunLike.coe_injective m

private abbrev B := (i : V) → Fin (cap i+1)
private def cut (i : V) (n : ℕ) : Fin (cap i+1) := ⟨min (cap i) n,by omega⟩
private def data (s : B) : Counts := fun i => (s i).val
private def states : Finset B := univ.filter fun s => accepts (data s)
private noncomputable def part (s : B) (i : V) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if cut i n=s i then 1 else 0
private noncomputable def F : PowerSeries ℤ := PowerSeries.mk fun n => num n

private lemma generate : F=∑ s ∈ states, ∏ i,part s i := by
  ext n
  rw [F,coeff_mk,count_eq,map_sum]
  simp only [coeff_prod,part,coeff_mk]
  rw [sum_comm (s:=states)]
  refine sum_congr rfl fun f _ => ?_
  let z : B := fun i => cut i (f i)
  have e : accepts f ↔ z ∈ states := by rw [states,mem_filter,and_iff_right (mem_univ _)];exact capped f
  have t (s : B) : (∏ i, if cut i (f i)=s i then (1:ℤ) else 0) = if z=s then 1 else 0 := by
    split
    · next h => apply prod_eq_one;intro i _;exact if_pos (congrFun h i)
    next h =>
      obtain ⟨i,u⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (if_neg u)
  simp only [t,sum_ite_eq,e]

-- Each coordinate contributes a single monomial or a geometric tail.
private def rest (s : B) (i : V) : ℕ := if data s i=cap i then 0 else 1
private def size (s : B) := ∑ i,data s i
private def left (s : B) := ∑ i,rest s i

private lemma individual (s : B) (i : V) :
    part s i * (1-X) = (1-X)^rest s i * X^data s i := by
  have := (s i).isLt
  unfold rest data
  split <;> ext n <;> cases n <;>
    simp only [part,pow_zero,pow_one,one_mul,mul_sub,mul_one,sub_mul,
      map_sub,coeff_succ_mul_X,coeff_zero_mul_X,coeff_zero_X_mul,coeff_succ_X_mul,
      coeff_mk,coeff_X_pow,Fin.ext_iff,cut] <;>
    split_ifs <;> omega

private lemma coeffBin (n k : ℕ) : coeff n ((1-X : PowerSeries ℤ)^k)=(-1)^n*k.choose n := by
  induction k generalizing n with
  | zero => cases n <;> simp [coeff_one]
  | succ k ih =>
    rw [pow_succ,mul_sub,mul_one,map_sub,ih]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_mul_X,ih,Nat.choose,pow_succ]
      push_cast
      ring

private def value (n : ℕ) : ℤ :=
  ∑ s ∈ states, if size s ≤ n then (-1:ℤ)^(n-size s)*(left s).choose (n-size s) else 0

private lemma coeffEval (n : ℕ) : coeff n (F*(1-X)^4) = value n := by
  rw [generate,sum_mul,map_sum,value]
  refine sum_congr rfl fun s _ => ?_
  have h : ((∏ i,part s i)*(1-X)^4)=(1-X)^left s*X^size s := by
    have u : (1-X : PowerSeries ℤ)^4 = ∏ _ : V, (1-X) := by simp [V]
    rw [u,← prod_mul_distrib]
    simp only [individual,prod_mul_distrib,left,size,prod_pow_eq_pow_sum]
  rw [h,coeff_mul_X_pow',coeffBin]

private lemma large (n : ℕ) (h : 9 < n) : value n=0 := by
  apply sum_eq_zero
  intro s _
  have l : size s+left s ≤ 9 := by
    rw [size,left,← sum_add_distrib,show 9=∑ i,cap i by decide +kernel]
    refine sum_le_sum fun i _ => ?_
    have := (s i).isLt
    unfold rest data
    split <;> omega
  rw [if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega)]
  simp

set_option maxHeartbeats 10000000 in
private lemma checkValues :
    ∀ i : Fin 8, value (i.val+2)-(-1:ℤ)^(i.val+2)*Nat.choose 4 (i.val+2)
      = [0,2,-3,9,-8,-1,2][i.val]?.getD 0 := by decide +kernel

private lemma shift : F = 1 + PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*X^2 := by
  ext n
  rw [F,coeff_mk,map_add,coeff_one,coeff_mul_X_pow']
  match n with
  | 0 | 1 => decide +kernel
  | n+2 =>
    simp only [Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false,if_false,
      Nat.le_add_left,if_true,Nat.add_sub_cancel,coeff_mk,zero_add]
    have h : (num (n+2) : ℤ)=a n := by
      rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype]
      rfl
    rw [← h]
    split
    · subst n;decide +kernel
    rfl

private lemma result (n : ℕ) :
    coeff n (PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*(1-X)^4) =
      if n ≤ 7 then [0,2,-3,9,-8,-1,2][n]?.getD 0 else 0 := by
  have e := coeffEval (n+2)
  rw [shift,add_mul,one_mul,mul_right_comm _ (X^2),map_add,coeffBin,coeff_mul_X_pow] at e
  rw [eq_sub_of_add_eq' e]
  split
  · next h => exact checkValues ⟨n,by omega⟩
  rw [large _ (by omega),Nat.choose_eq_zero_of_lt (by omega)]
  simp

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183906.main := by
  constructor
  · ext n
    rw [result]
    ring_nf
    simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_X,coeff_X_pow]
    split
    · interval_cases n <;> decide +kernel
    split_ifs <;> omega
  intro n h
  have v : coeff n (PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*(1-X)^4)=0 := by
    rw [result]
    split
    · interval_cases n;rfl
    rfl
  ring_nf at v
  obtain ⟨k,rfl⟩ : ∃ k,n=k+7 := ⟨n-7,by omega⟩
  have x : coeff (k+7) (PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*X)=(a (k+6):ℤ) := by
    rw [show k+7=Nat.succ (k+6) by rfl,coeff_succ_mul_X,coeff_mk,if_neg (by omega)]
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,x,coeff_mul_X_pow',coeff_mk] at v
  simp (disch := omega) [Nat.add_sub_assoc] at v ⊢
  linarith
