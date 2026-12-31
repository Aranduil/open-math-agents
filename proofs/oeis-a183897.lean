import OMAStatements.S_oeis_a183897

open OMA.S_oeis_a183897 Finset PowerSeries

private abbrev V := Fin 3
private abbrev Counts := V → ℕ
private def hist {n} (w : Fin n → V) (x : V) := #{j | w j=x}
private def cap (_ : V) := 4
private def lose (f : Counts) (v : V) : Counts := fun u => f u - if u=v then 1 else 0
private def triple (c : Counts) (v : V) :=
  ∃ x y z : V, (x.val+y.val+z.val)%3=v.val ∧
    0 < c x ∧ 0 < lose c x y ∧ 0 < lose (lose c x) y z
private def accepts (c : Counts) := ∀ v, 0 < c v → triple (lose c v) v
private instance (c : Counts) : Decidable (accepts c) := by
  unfold accepts triple;infer_instance

-- Choosing a position removes exactly one copy of its value.
private lemma good_iff {n} (w : Fin n → V) : Good w ↔ Monotone w ∧ accepts (hist w) := by
  let c (s : Finset (Fin n)) (x : V) := #{j ∈ s | w j=x}
  have dec (s : Finset (Fin n)) (i : Fin n) (h : i ∈ s) : lose (c s) (w i)=c (s.erase i) := by
    funext x
    simp only [c,lose,filter_erase]
    split
    · next e => rw [card_erase_of_mem (by simp [h,e])]
    next e => rw [erase_eq_of_notMem (by simp [Ne.symm e]),Nat.sub_zero]
  have pick (s : Finset (Fin n)) (x) : 0 < c s x ↔ ∃ j ∈ s,w j=x := by
    simp [c,card_pos,Finset.Nonempty]
  have e (i : Fin n) : triple (lose (hist w) (w i)) (w i) ↔
      ∃ j k l, j≠i ∧ k≠i ∧ l≠i ∧ j≠k ∧ j≠l ∧ k≠l ∧
        ((w j).val+(w k).val+(w l).val)%3=(w i).val := by
    change triple (lose (c univ) (w i)) _ ↔ _
    rw [dec _ _ (mem_univ _)]
    constructor
    · rintro ⟨x,y,z,r,a,b,d⟩
      obtain ⟨j,hj,rfl⟩ := (pick _ _).1 a
      rw [dec _ _ hj] at b d
      obtain ⟨k,hk,rfl⟩ := (pick _ _).1 b
      rw [dec _ _ hk] at d
      obtain ⟨l,hl,rfl⟩ := (pick _ _).1 d
      simp only [mem_erase] at hj hk hl
      exact ⟨j,k,l,hj.1,hk.2.1,hl.2.2.1,hk.1.symm,hl.2.1.symm,hl.1.symm,r⟩
    rintro ⟨j,k,l,a,b,d,u,v,t,r⟩
    have hj : j ∈ univ.erase i := by simp [a]
    have hk : k ∈ (univ.erase i).erase j := by simp [b,u.symm]
    refine ⟨w j,w k,w l,r,(pick _ _).2 ⟨j,hj,rfl⟩,?_⟩
    rw [dec _ _ hj,dec _ _ hk]
    exact ⟨(pick _ _).2 ⟨k,hk,rfl⟩,(pick _ _).2 ⟨l,by simp [d,v.symm,t.symm],rfl⟩⟩
  have p (v : V) : 0 < hist w v ↔ ∃ i,w i=v := by simp [hist,card_pos,Finset.Nonempty]
  simp only [Good,accepts,p,forall_exists_index,forall_apply_eq_imp_iff,e]

private lemma capped (f : Counts) :
    accepts f ↔ accepts (fun i => min (cap i) (f i)) := by
  have t (v : V) : triple (lose f v) v ↔ triple (lose (fun i => min (cap i) (f i)) v) v := by
    unfold triple
    refine exists_congr fun x => exists_congr fun y => exists_congr fun z => and_congr_right fun _ => ?_
    simp only [lose,cap]
    refine and_congr ?_ (and_congr ?_ ?_) <;> split_ifs <;> omega
  unfold accepts
  simp only [t]
  simp [cap]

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

private lemma coeffEval (n : ℕ) : coeff n (F*(1-X)^3) = value n := by
  rw [generate,sum_mul,map_sum,value]
  refine sum_congr rfl fun s _ => ?_
  have h : ((∏ i,part s i)*(1-X)^3)=(1-X)^left s*X^size s := by
    have u : (1-X : PowerSeries ℤ)^3 = ∏ _ : V, (1-X) := by simp [V]
    rw [u,← prod_mul_distrib]
    simp only [individual,prod_mul_distrib,left,size,prod_pow_eq_pow_sum]
  rw [h,coeff_mul_X_pow',coeffBin]

private lemma large (n : ℕ) (h : 12 < n) : value n=0 := by
  apply sum_eq_zero
  intro s _
  have l : size s+left s ≤ 12 := by
    rw [size,left,← sum_add_distrib,show 12=∑ i,cap i by decide +kernel]
    refine sum_le_sum fun i _ => ?_
    have := (s i).isLt
    unfold rest data
    split <;> omega
  rw [if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega)]
  simp

set_option maxHeartbeats 10000000 in
private lemma checkValues :
    ∀ i : Fin 10, value (i.val+3)-(-1:ℤ)^(i.val+3)*Nat.choose 3 (i.val+3)
      = [0,1,4,-1,-6,3][i.val]?.getD 0 := by decide +kernel

private lemma shift : F = 1 + PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*X^3 := by
  ext n
  rw [F,coeff_mk,map_add,coeff_one,coeff_mul_X_pow']
  match n with
  | 0 | 1 | 2 => decide +kernel
  | n+3 =>
    simp only [Nat.add_eq_zero_iff,OfNat.ofNat_ne_zero,and_false,if_false,
      Nat.le_add_left,if_true,Nat.add_sub_cancel,coeff_mk,zero_add]
    have h : (num (n+3) : ℤ)=a n := by
      rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype]
      rfl
    rw [← h]
    split
    · subst n;decide +kernel
    rfl

private lemma result (n : ℕ) :
    coeff n (PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*(1-X)^3) =
      if n ≤ 9 then [0,1,4,-1,-6,3][n]?.getD 0 else 0 := by
  have e := coeffEval (n+3)
  rw [shift,add_mul,one_mul,mul_right_comm _ (X^3),map_add,coeffBin,coeff_mul_X_pow] at e
  rw [eq_sub_of_add_eq' e]
  split
  · next h => exact checkValues ⟨n,by omega⟩
  rw [large _ (by omega),Nat.choose_eq_zero_of_lt (by omega)]
  simp

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183897.main := by
  constructor
  · ext n
    rw [result]
    ring_nf
    simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_X,coeff_X_pow]
    split
    · interval_cases n <;> decide +kernel
    split_ifs <;> omega
  intro n h
  have v : coeff n (PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*(1-X)^3)=0 := by
    rw [result]
    split
    · interval_cases n <;> rfl
    rfl
  ring_nf at v
  obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
  have x : coeff (k+6) (PowerSeries.mk (fun n => if n=0 then (0:ℤ) else (a n:ℤ))*X)=(a (k+5):ℤ) := by
    rw [show k+6=Nat.succ (k+5) by rfl,coeff_succ_mul_X,coeff_mk,if_neg (by omega)]
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,x,coeff_mul_X_pow',coeff_mk] at v
  simp (disch := omega) [Nat.add_sub_assoc] at v ⊢
  linarith
