import OMAStatements.S_oeis_a200434

open OMA.S_oeis_a200434 PowerSeries Finset

private abbrev V := Fin 7 → ℤ
private noncomputable abbrev D (n : ℕ) := Icc (-(n:ℤ)) n
private abbrev test (w : V) := (∑ i,w i)=0 ∧
  (∀ i : Fin 6, w i.castSucc + w i.succ ≠ 0) ∧
  ∀ i : Fin 5, w i.castSucc.castSucc + w i.succ.castSucc + w i.succ.succ ≠ 0
private noncomputable def A (n : ℕ) := (Fintype.piFinset fun _ : Fin 7 => D n).filter test
private lemma cardA (n : ℕ) : a n = #(A n) := by
  rw [a,← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [A,test,Set.mem_ofPred_eq,mem_coe,mem_filter,Fintype.mem_piFinset,D,mem_Icc]
  simp [Fin.forall_iff,show ∀ i : ℕ,i+1<7 ↔ i<6 by omega,show ∀ i : ℕ,i+1<6 ↔ i<5 by omega]

-- Think of a word as the increments of a closed walk. Splitting
-- each height into quotient and remainder modulo n makes validity
-- depend on the remainders only through their relative order.
private abbrev Q := Fin 7 → Fin 15
private abbrev ok {m : ℕ} (q : Q) (x : Fin 7 → Fin (m+1)) :=
  let le (i j : Fin 7) := (q i).val < (q j).val+1 ∨
    (q i).val = (q j).val+1 ∧ x i ≤ x j
  let eq (i j : Fin 7) := q i = q j ∧ x i = x j
  (q 0).val = 7 ∧ x 0 = 0 ∧
    (∀ i : Fin 7,le i (i+1) ∧ le (i+1) i) ∧
    (∀ i : Fin 6,¬eq (i.castSucc+2) i.castSucc) ∧
    ∀ i : Fin 5,¬eq (i.castSucc.castSucc+3) i.castSucc.castSucc

private def b (q : Q) (m : ℕ) := #{x : Fin 7 → Fin (m+1) | ok q x}
private def ranks (q : Q) (j : ℕ) := #{x : Fin 7 → Fin (j+1) | ok q x ∧ Function.Surjective x}

-- The image always contains zero. Rank the remaining elements
-- consecutively, in order, starting at one.
private lemma byImage (q : Q) (m : ℕ) (s : Finset (Fin (m+1))) (hs : 0 ∉ s) :
    #{x ∈ {x : Fin 7 → Fin (m+1) | ok q x} | (univ.image x).erase 0 = s} = ranks q #s := by
  let e := (insert 0 s).orderIsoOfFin (card_insert_of_notMem hs)
  let f : Fin (#s+1) → Fin (m+1) := fun i => e i
  have hf : StrictMono f := fun _ _ h => e.strictMono h
  have h0 : f 0 = 0 := by
    obtain ⟨i,hi⟩ := e.surjective ⟨0,mem_insert_self _ _⟩
    apply le_antisymm _ (Fin.zero_le _)
    exact (hf.monotone (Fin.zero_le i)).trans (by simp [f,hi])
  have preserve (x : Fin 7 → Fin (#s+1)) : ok q (f ∘ x) ↔ ok q x := by
    simp only [ok,Function.comp_apply,hf.le_iff_le,← h0,hf.injective.eq_iff]
  have image (x : Fin 7 → Fin (m+1)) (h : ok q x) :
      (univ.image x).erase 0 = s ↔ univ.image x = insert 0 s := by
    constructor
    · intro a
      rw [← a,insert_erase (show 0 ∈ univ.image x from mem_image.mpr ⟨0,mem_univ _,h.2.1⟩)]
    intro a
    rw [a,erase_insert hs]
  symm
  refine card_bij (fun x _ => f ∘ x) ?_ (fun x _ y _ h => funext fun i =>
    hf.injective (congrFun h i)) ?_
  · intro x hx
    simp only [mem_filter,mem_univ,true_and,preserve] at hx ⊢
    refine ⟨hx.1,(image _ ((preserve _).mpr hx.1)).mpr ?_⟩
    ext y
    simp only [mem_image,mem_univ,true_and]
    refine ⟨by rintro ⟨i,rfl⟩; exact (e (x i)).property, fun h => ?_⟩
    obtain ⟨i,hi⟩ := hx.2 (e.symm ⟨y,h⟩)
    exact ⟨i,by simp [f,hi]⟩
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx
  have a := (image _ hx.1).mp hx.2
  let g (i) : ↥(insert 0 s) := ⟨x i, a ▸ mem_image_of_mem x (mem_univ i)⟩
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨i,_,h⟩ := mem_image.mp (a.symm ▸ y.property : y.val ∈ univ.image x)
    exact ⟨i,Subtype.ext h⟩
  have h : f ∘ (e.symm ∘ g) = x := by ext i; simp [f,g]
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,(preserve _).mp (h.symm ▸ hx.1),e.symm.surjective.comp sur⟩,h⟩

private lemma decomp (q : Q) (m : ℕ) : b q m = ∑ j ∈ range 7, m.choose j * ranks q j := by
  let T : Finset (Finset (Fin (m+1))) := {s | 0 ∉ s ∧ #s < 7}
  have h : ∀ s ∈ T,#s ∈ range 7 := fun s hs => mem_range.mpr (mem_filter.mp hs).2.2
  rw [b,card_eq_sum_card_fiberwise (t:=T) (f:=fun x => (univ.image x).erase 0)]
  · refine (sum_congr rfl fun s hs => byImage q m s (mem_filter.mp hs).2.1).trans ?_
    rw [← sum_fiberwise_of_maps_to h (fun s => ranks q #s)]
    refine sum_congr rfl fun j hj => ?_
    have e : {s ∈ T | #s = j} = powersetCard j (univ.erase 0) := by
      ext s
      simp [T,Finset.subset_iff]
      grind
    rw [sum_congr rfl (g:=fun _ => ranks q j) (fun s hs => congrArg (ranks q) (mem_filter.mp hs).2),
      sum_const,smul_eq_mul,e,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rfl
  intro x hx
  have h0 : 0 ∈ univ.image x := mem_image.mpr ⟨0,mem_univ _,(mem_filter.mp hx).2.2.1⟩
  refine mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,?_⟩
  rw [card_erase_of_mem h0]
  have hle : #(univ.image x) ≤ 7 := card_image_le.trans (by simp)
  omega

open fwdDiff Function
private lemma vanish (q : Q) (u : ℕ) : Δ_[1] ^[7] (fun n => (b q n:ℤ)) u=0 := by
  have eq : (fun n => (b q n:ℤ))=∑ j ∈ range 7,
      (ranks q j:ℤ) • (fun n => (n.choose j:ℤ)) := by
    funext n
    rw [decomp,Nat.cast_sum,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eq,fwdDiff_iter_finsetSum,Finset.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hj)
  rw [fwdDiff_iter_const_smul,show 7=k+1+j by omega,iterate_add_apply,
    show Δ_[1] ^[j] (fun n => (n.choose j:ℤ))=(fun _ => 1) by
      simpa using fwdDiff_iter_choose 0 j,iterate_succ_apply,fwdDiff_const]
  simp [fwdDiff_iter_eq_sum_shift]

private lemma cmpH {m : ℕ} (a b : Fin 15) (u v : Fin (m+1)) (d : ℕ) :
    (m+1)*a.val+u.val ≤ (m+1)*b.val+v.val+d*(m+1) ↔
      a.val < b.val+d ∨ a.val = b.val+d ∧ u ≤ v := by
  rw [show (m+1)*b.val+v.val+d*(m+1)=(m+1)*(b.val+d)+v.val by ring]
  rcases lt_trichotomy a.val (b.val+d) with h|h|h
  · have w := Nat.mul_le_mul_left (m+1) h
    rw [Nat.mul_succ] at w
    omega
  · rw [h];omega
  have w := Nat.mul_le_mul_left (m+1) h
  rw [Nat.mul_succ] at w
  omega


private def pref (w : V) : V :=
  ![0,w 0,w 0+w 1,w 0+w 1+w 2,w 0+w 1+w 2+w 3,w 0+w 1+w 2+w 3+w 4,w 0+w 1+w 2+w 3+w 4+w 5]
private def stepV (p : V) : V := fun i => p (i+1)-p i
private abbrev path (n : ℕ) (p : V) :=
  p 0=0 ∧ (∀ i : Fin 7,p i ≤ p (i+1)+n ∧ p (i+1) ≤ p i+n) ∧
    (∀ i : Fin 6,p (i.castSucc+2) ≠ p i.castSucc) ∧
    ∀ i : Fin 5,p (i.castSucc.castSucc+3) ≠ p i.castSucc.castSucc

private lemma back (w : V) (e : ∑ i,w i=0) : stepV (pref w)=w := by
  simp [Fin.sum_univ_succ] at e
  funext i
  fin_cases i <;> simp [stepV,pref]
  linarith! only [e]

private lemma forwardV (p : V) (h : p 0=0) : pref (stepV p)=p := by
  funext i
  fin_cases i <;> simp [pref,stepV,h]

private lemma legal (n : ℕ) (p : V) (h : p 0=0) : stepV p ∈ A n ↔ path n p := by
  have pair (i : Fin 6) : stepV p i.castSucc + stepV p i.succ=p (i.castSucc+2)-p i.castSucc := by
    fin_cases i <;> unfold stepV <;> ring!
  have triple (i : Fin 5) : stepV p i.castSucc.castSucc + stepV p i.succ.castSucc +
      stepV p i.succ.succ=p (i.castSucc.castSucc+3)-p i.castSucc.castSucc := by
    fin_cases i <;> unfold stepV <;> ring!
  have sum : ∑ i,stepV p i=0 := by simp [stepV,Fin.sum_univ_succ];ring!
  have bound (i : Fin 7) : stepV p i ∈ D n ↔ p i ≤ p (i+1)+n ∧ p (i+1) ≤ p i+n := by
    rw [mem_Icc,stepV];omega
  simp only [A,test,path,mem_filter,Fintype.mem_piFinset,h,bound,pair,triple,sum,sub_ne_zero,true_and]

private def H {m : ℕ} (q : Q) (x : Fin 7 → Fin (m+1)) (i : Fin 7) : ℤ :=
  (m+1:ℤ)*(q i).val + (x i).val - 7*(m+1:ℤ)

private lemma recov {m : ℕ} (q : Q) (x : Fin 7 → Fin (m+1)) (i : Fin 7) : (H q x i + 7*(m+1:ℤ))/(m+1:ℤ) = (q i).val := by
  rw [H,sub_add_cancel,mul_comm,add_comm,Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

private lemma liftH {m : ℕ} (q : Q) (x : Fin 7 → Fin (m+1)) :
    path (m+1) (H q x) ↔ ok q x := by
  have le (i j : Fin 7) : H q x i ≤ H q x j+↑(m+1) ↔
      (q i).val < (q j).val+1 ∨ (q i).val = (q j).val+1 ∧ x i ≤ x j := by
    have e := cmpH (q i) (q j) (x i) (x j) 1
    rw [one_mul] at e
    unfold H
    rw [← e]
    zify
    omega
  have eq (i j) : H q x i = H q x j ↔ q i=q j ∧ x i=x j := by
    constructor
    · intro a
      have e := recov q x i
      rw [a,recov] at e
      unfold H at a
      rw [e] at a
      omega
    rintro ⟨e,b⟩;rw [H,H,e,b]
  have zero : H q x 0=0 ↔ (q 0).val=7 ∧ x 0=0 := by
    constructor
    · intro a
      have e := recov q x 0
      rw [a,zero_add,Int.mul_ediv_cancel _ (show (m+1:ℤ) ≠ 0 by omega)] at e
      unfold H at a
      rw [← e] at a
      rw [mul_comm] at a
      rw [← Fin.val_eq_zero_iff]
      omega
    rintro ⟨e,b⟩
    simp [H,e,b,mul_comm]
  rw [path,zero]
  simp only [le,ne_eq,eq,ok,and_assoc]

private lemma counts (m : ℕ) : (a (m+1):ℤ)=∑ q : Q,(b q m:ℤ) := by
  let U : Q → Finset (Fin 7 → Fin (m+1)) := fun q => {x | ok q x}
  have mem (y : Σ _ : Q, Fin 7 → Fin (m+1)) :
      y ∈ univ.sigma U ↔ path (m+1) (H y.1 y.2) := by simp [U,liftH]
  rw [cardA,← Nat.cast_sum,Nat.cast_inj]
  change _ = ∑ q : Q, #(U q)
  rw [← card_sigma]
  symm
  refine card_bij (fun y _ => stepV (H y.1 y.2)) ?_ ?_ ?_
  · intro y hy
    have h := (mem _).mp hy
    exact (legal _ _ h.1).mpr h
  · rintro ⟨q,x⟩ ha ⟨r,y⟩ hb e
    have z := congrArg pref e
    rw [forwardV _ ((mem _).mp ha).1,forwardV _ ((mem _).mp hb).1] at z
    change H q x=H r y at z
    have qr : q=r := by
      funext i
      have w := recov q x i
      rw [z,recov] at w
      omega
    subst r
    have xy : x=y := by
      funext i
      have w := congrFun z i
      unfold H at w
      omega
    rw [xy]
  intro w hw
  have h := mem_filter.mp hw
  have eq := back w h.2.1
  have p := (legal (m+1) (pref w) rfl).mp (by rw [eq];exact hw)
  let t (i) := pref w i+7*(m+1:ℤ)
  have ht (i) : 0 ≤ t i ∧ t i < 15*(m+1:ℤ) := by
    have hb := Fintype.mem_piFinset.mp h.1
    simp [D,Fin.forall_fin_succ] at hb
    fin_cases i <;> simp [t,pref] <;> omega
  let q : Q := fun i => ⟨(t i/(m+1:ℤ)).toNat,by
    have := (Int.ediv_lt_iff_lt_mul (show (0:ℤ) < m+1 by omega)).mpr (ht i).2
    omega⟩
  let x : Fin 7 → Fin (m+1) := fun i => ⟨(t i%(m+1:ℤ)).toNat,by
    have := Int.emod_lt_of_pos (t i) (show (0:ℤ) < m+1 by omega)
    omega⟩
  have z : H q x=pref w := by
    funext i
    simp only [H,q,x,Int.toNat_of_nonneg (Int.ediv_nonneg (ht i).1 (by omega : (0:ℤ) ≤ m+1)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (m+1:ℤ) ≠ 0))]
    have := Int.emod_add_mul_ediv (t i) (m+1:ℤ)
    unfold t at *
    omega
  refine ⟨⟨q,x⟩,(mem _).mpr ?_,?_⟩
  · exact z.symm ▸ p
  change stepV (H q x)=w
  rw [z,eq]

-- In the finite checks, remember just the sum and last two letters.
private def forceZ (s : ℤ) (f : ℤ → ℕ) : ℕ :=
  match s with
  | .ofNat k => Nat.casesOn k (f 0) (fun i => f (.ofNat (i+1)))
  | .negSucc k => Nat.casesOn k (f (-1)) (fun i => f (.negSucc (i+1)))
private lemma forceZ_eq (s : ℤ) (f : ℤ → ℕ) : forceZ s f = f s := by
  cases s with
  | ofNat k | negSucc k => cases k <;> rfl

-- With two letters left, the sum determines the last letter.
-- The penultimate ranges through an interval with two exclusions.
private def finish (n : ℕ) (s u v : ℤ) : ℕ :=
  let l := max (-(n:ℤ)) (-s-n)
  let r := min (n:ℤ) ((n:ℤ)-s)
  let c := (r+1-l).toNat
  let b := if l ≤ -v ∧ -v ≤ r then c-1 else c
  if s ≠ 0 ∧ v ≠ s then
    if -(u+v) ≠ -v ∧ l ≤ -(u+v) ∧ -(u+v) ≤ r then b-1 else b
  else 0

private lemma finish_eq (n : ℕ) (s u v : ℤ) :
    finish n s u v = ∑ z ∈ D n,if v+z ≠ 0 ∧ u+v+z ≠ 0 then
      ∑ t ∈ D n,if z+t ≠ 0 ∧ v+z+t ≠ 0 then (if s+z+t=0 then 1 else 0) else 0
    else 0 := by
  let F := {z ∈ D n | v+z ≠ 0 ∧ u+v+z ≠ 0 ∧ -s-z ∈ D n ∧ s ≠ 0 ∧ v ≠ s}
  refine Eq.trans (b:=#F) ?_ ?_
  · let I := Icc (max (-(n:ℤ)) (-s-n)) (min (n:ℤ) ((n:ℤ)-s))
    have e : F = if s ≠ 0 ∧ v ≠ s then (I.erase (-v)).erase (-(u+v)) else ∅ := by
      ext z
      split <;> simp [F,D,I] <;> omega
    rw [e]
    unfold finish
    split <;> simp only [card_erase_eq_ite,mem_erase,I,mem_Icc,Int.card_Icc,card_empty]
  rw [card_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : v+z ≠ 0 ∧ u+v+z ≠ 0
  · rw [if_pos h]
    by_cases hz : -s-z ∈ D n
    · rw [sum_eq_single_of_mem (-s-z) hz]
      · simp only [hz,true_and]
        split_ifs <;> omega
      intro t _ ht
      split_ifs <;> omega
    rw [if_neg (by tauto)]
    symm
    refine sum_eq_zero fun t ht => ?_
    have ne : t ≠ -s-z := by rintro rfl;exact hz ht
    split_ifs <;> omega
  rw [if_neg h]
  split <;> omega
private noncomputable def W (n : ℕ) : ℕ → ℤ → ℤ → ℤ → ℕ
  | 0,s,u,v => finish n s u v
  | k+1,s,u,v => ∑ z ∈ D n, if v+z ≠ 0 ∧ u+v+z ≠ 0 then
      forceZ (s+z) (fun t => W n k t v z) else 0
private noncomputable def T (n : ℕ) :=
  ∑ u ∈ D n,∑ v ∈ D n,if u+v ≠ 0 then W n 3 (u+v) u v else 0

set_option maxHeartbeats 2000000 in
private lemma countT (n : ℕ) : a n=T n := by
  let L (k : ℕ) := Fintype.piFinset (fun _ : Fin k => D n)
  have split {k : ℕ} (f : (Fin (k+1) → ℤ) → ℕ) :
      ∑ x ∈ L (k+1),f x=∑ u ∈ D n,∑ y ∈ L k,f (Fin.cons u y) := by
    rw [← sum_product']
    symm
    refine sum_equiv (Fin.consEquiv (fun _ => ℤ)) ?_ (fun _ _ => rfl)
    rintro ⟨u,y⟩
    simp [L,Fintype.mem_piFinset,Fin.forall_fin_succ]
  have emp : L 0 = {0} := by ext x; simp only [L,Fintype.mem_piFinset,IsEmpty.forall_iff,mem_singleton,Subsingleton.elim x 0]
  rw [cardA,A,card_filter]
  change (∑ x ∈ L 7,if test x then 1 else 0)=_
  simp (config := {maxSteps := 300000}) only [split,emp,sum_singleton,test,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Fin.castSucc_zero,Fin.castSucc_succ,T,W,finish_eq,forceZ_eq,ite_sum_zero]
  iterate 7 refine sum_congr rfl fun _ _ => ?_
  simp only [Fintype.sum_empty,IsEmpty.forall_iff,and_true,add_zero,
    ← add_assoc,← ite_and]
  exact if_congr (by grind only) rfl rfl

set_option maxHeartbeats 30000000 in
private lemma vals : a 1=0 ∧ a 2=594 ∧ a 3=9898 ∧ a 4=67852 ∧ a 5=293464 ∧
    a 6=955602 ∧ a 7=2567334 := by
  simp only [countT]
  decide +kernel

private lemma recA (n : ℕ) (hn : 7 < n) : (a n:ℤ) = 7*a (n-1) - 21*a (n-2) +
    35*a (n-3) - 35*a (n-4) + 21*a (n-5) - 7*a (n-6) + a (n-7) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+8 := ⟨n-8,by omega⟩
  have z : Δ_[1] ^[7] (fun i => (a (i+1):ℤ)) m=0 := by
    have e : (fun i => (a (i+1):ℤ))=∑ q : Q,(fun i => (b q i:ℤ)) := by
      funext i
      rw [Finset.sum_apply,counts]
    rw [e,fwdDiff_iter_finsetSum,Finset.sum_apply]
    exact sum_eq_zero fun q _ => vanish q m
  rw [fwdDiff_iter_eq_sum_shift] at z
  norm_num [sum_range_succ,Nat.choose,smul_eq_mul] at z
  simp (disch:=omega) [Nat.add_sub_assoc]
  linear_combination z

set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200434.main := by
  refine ⟨?_,?_,recA⟩
  · intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : n ≤ 7
      · interval_cases n <;> norm_num [vals]
      have r := recA n (by omega)
      qify at r
      simp (disch:=omega) [ih,Nat.cast_sub] at r
      linear_combination r
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℤ) :
      coeff n (φ*ofNat(k))=coeff n φ*ofNat(k) := by rw [← map_ofNat C,coeff_mul_C]
  have x (n : ℕ) (φ : PowerSeries ℤ) : coeff n (φ*X)=if 1 ≤ n then coeff (n-1) φ else 0 := by
    simpa using coeff_mul_X_pow' φ 1 n
  ring_nf
  ext n
  simp only [map_sub,map_add,e,x,coeff_mul_X_pow',coeff_mk,coeff_X_pow]
  by_cases h : n ≤ 7
  · interval_cases n <;> norm_num [vals]
  simp (disch:=omega) only [if_pos,if_neg]
  linarith only [recA n (by omega)]
