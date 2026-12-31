import OMAStatements.S_oeis_a241967

open OMA.S_oeis_a241967 PowerSeries Finset

-- Divide each prefix sum by n. Comparing two prefixes up to an
-- integer multiple of n uses only the order of their remainders.
private abbrev Q := Fin 8 → Fin 8
private abbrev ok {m : ℕ} (q : Q) (x : Fin 8 → Fin (m+1)) :=
  let le (i j : Fin 8) (d : ℕ) := (q i).val < (q j).val+d ∨
    (q i).val = (q j).val+d ∧ x i ≤ x j
  q 0 = 0 ∧ x 0 = 0 ∧
    (∀ i : Fin 7, le i.castSucc i.succ 0 ∧ le i.succ i.castSucc 1) ∧
    ∀ j : Fin 4, le ⟨j.val+4,by omega⟩ ⟨j.val,by omega⟩ 2

private def b (q : Q) (m : ℕ) := #{x : Fin 8 → Fin (m+1) | ok q x}
private def ranks (q : Q) (j : ℕ) := #{x : Fin 8 → Fin (j+1) | ok q x ∧ Function.Surjective x}

-- The image always contains zero. Rank the remaining elements
-- consecutively, in order, starting at one.
private lemma byImage (q : Q) (m : ℕ) (s : Finset (Fin (m+1))) (hs : 0 ∉ s) :
    #{x ∈ {x : Fin 8 → Fin (m+1) | ok q x} | (univ.image x).erase 0 = s} = ranks q #s := by
  let e := (insert 0 s).orderIsoOfFin (card_insert_of_notMem hs)
  let f : Fin (#s+1) → Fin (m+1) := fun i => e i
  have hf : StrictMono f := fun _ _ h => e.strictMono h
  have h0 : f 0 = 0 := by
    obtain ⟨i,hi⟩ := e.surjective ⟨0,mem_insert_self _ _⟩
    apply le_antisymm _ (Fin.zero_le _)
    exact (hf.monotone (Fin.zero_le i)).trans (by simp [f,hi])
  have preserve (x : Fin 8 → Fin (#s+1)) : ok q (f ∘ x) ↔ ok q x := by
    simp only [ok,Function.comp_apply,hf.le_iff_le,← h0,hf.injective.eq_iff]
  have image (x : Fin 8 → Fin (m+1)) (h : ok q x) :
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

private lemma decomp (q : Q) (m : ℕ) : b q m = ∑ j ∈ range 8, m.choose j * ranks q j := by
  let T : Finset (Finset (Fin (m+1))) := {s | 0 ∉ s ∧ #s < 8}
  have h : ∀ s ∈ T,#s ∈ range 8 := fun s hs => mem_range.mpr (mem_filter.mp hs).2.2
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
  have hle : #(univ.image x) ≤ 8 := card_image_le.trans (by simp)
  omega

open fwdDiff Function
private lemma vanish (q : Q) (u : ℕ) : Δ_[1] ^[8] (fun n => (b q n:ℤ)) u=0 := by
  have eq : (fun n => (b q n:ℤ))=∑ j ∈ range 8,
      (ranks q j:ℤ) • (fun n => (n.choose j:ℤ)) := by
    funext n
    rw [decomp,Nat.cast_sum,Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_mul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eq,fwdDiff_iter_finsetSum,Finset.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hj)
  rw [fwdDiff_iter_const_smul,show 8=k+1+j by omega,iterate_add_apply,
    show Δ_[1] ^[j] (fun n => (n.choose j:ℤ))=(fun _ => 1) by
      simpa using fwdDiff_iter_choose 0 j,iterate_succ_apply,fwdDiff_const]
  simp [fwdDiff_iter_eq_sum_shift]


private def H {m : ℕ} (q : Q) (x : Fin 8 → Fin (m+1)) (i : Fin 8) :=
  (m+1)*(q i).val + (x i).val

private lemma cmpH {m : ℕ} (a b : Fin 8) (u v : Fin (m+1)) (d : ℕ) :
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

private abbrev path (n : ℕ) (p : Fin 8 → ℕ) :=
  p 0 = 0 ∧ (∀ i : Fin 7,p i.castSucc ≤ p i.succ + 0*n ∧ p i.succ ≤ p i.castSucc+1*n) ∧
    ∀ j : Fin 4,p ⟨j.val+4,by omega⟩ ≤ p ⟨j.val,by omega⟩+2*n

private lemma liftH {m : ℕ} (q : Q) (x : Fin 8 → Fin (m+1)) :
    path (m+1) (H q x) ↔ ok q x := by
  have z : H q x 0=0 ↔ q 0=0 ∧ x 0=0 := by simp [H,Fin.val_eq_zero_iff]
  rw [path,z]
  simp only [ok,H,cmpH,and_assoc]

private def pref {n : ℕ} (w : Fin 7 → Fin (n+1)) (i : Fin 8) :=
  ∑ j ∈ range i.val,OMA.S_oeis_a241967.get w j

private lemma step {n : ℕ} (w : Fin 7 → Fin (n+1)) (i : Fin 7) :
    pref w i.succ=pref w i.castSucc+(w i).val := by
  simp [pref,sum_range_succ,OMA.S_oeis_a241967.get]

private lemma legal {n : ℕ} (w : Fin 7 → Fin (n+1)) : good w=true ↔ path n (pref w) := by
  have bounds (i : Fin 7) : pref w i.castSucc ≤ pref w i.succ + 0*n ∧
      pref w i.succ ≤ pref w i.castSucc+1*n := by rw [step];omega
  simp only [path,bounds,forall_const,true_and,good,decide_eq_true_eq]
  simp [pref,sum_range_add,Fin.forall_iff]

private lemma counts (m : ℕ) : a (m+1)=∑ q : Q,(b q m:ℤ) := by
  let U : Q → Finset (Fin 8 → Fin (m+1)) := fun q : Q => {x : Fin 8 → Fin (m+1) | ok q x}
  let f (w : Fin 7 → Fin (m+2)) : Σ _ : Q, Fin 8 → Fin (m+1) :=
    ⟨fun i => ⟨pref w i/(m+1),by
        have h : pref w i ≤ ∑ _ ∈ range i.val, (m+1) := by
          refine sum_le_sum fun j _ => ?_
          unfold OMA.S_oeis_a241967.get
          split <;> omega
        simp at h
        apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
        exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right i.isLt (by omega))⟩,
      fun i => ⟨pref w i%(m+1),Nat.mod_lt _ (by omega)⟩⟩
  have hf (w) : H (f w).1 (f w).2=pref w := funext fun _ => Nat.div_add_mod _ _
  have mem (y : Σ _ : Q, Fin 8 → Fin (m+1)) :
      y ∈ univ.sigma U ↔ path (m+1) (H y.1 y.2) := by simp [U,liftH]
  rw [a,← Nat.cast_sum]
  apply congrArg (Nat.cast (R:=ℤ))
  change _ = ∑ q : Q, #(U q)
  rw [← card_sigma]
  refine card_bij (fun w _ => f w) (fun w hw => (mem _).mpr (by rw [hf,← legal];exact (mem_filter.mp hw).2)) ?_ ?_
  · intro w _ v _ e
    have z : pref w=pref v := by rw [← hf,e,hf]
    funext i
    have h := step w i
    rw [z,step] at h
    omega
  rintro ⟨q,x⟩ hx
  let p := H q x
  have h : path (m+1) p := (mem _).mp hx
  let w (i : Fin 7) : Fin (m+2) := ⟨p i.succ-p i.castSucc,by have := h.2.1 i;omega⟩
  have z : pref w=p := by
    funext i
    induction i using Fin.induction with
    | zero => simpa [pref] using h.1.symm
    | succ i ih =>
      rw [step,ih]
      exact Nat.add_sub_of_le (by have := h.2.1 i;omega)
  refine ⟨w,mem_filter.mpr ⟨mem_univ _,(legal _).mpr (z.symm ▸ h)⟩,?_⟩
  have div (i : Fin 8) : pref w i/(m+1)=(q i).val := by
    rw [z]
    simp [p,H,add_comm ((m+1)*_),Nat.add_mul_div_left,Nat.div_eq_of_lt (x i).isLt]
  have cut (i : Fin 8) : pref w i%(m+1)=(x i).val := by
    have e := Nat.div_add_mod (pref w i) (m+1)
    rw [div,z] at e
    rw [z]
    exact Nat.add_left_cancel e
  exact congrArg₂ Sigma.mk (funext fun i => Fin.ext (div i)) (funext fun i => Fin.ext (cut i))

-- For initial values keep the last three letters and append one.
private def W {n : ℕ} : ℕ → Fin (n+1) → Fin (n+1) → Fin (n+1) → ℕ
  | 0,_,_,_ => 1
  | k+1,u,v,w => ∑ z,if u.val+v.val+w.val+z.val ≤ 2*n then W k v w z else 0

private lemma countW (n : ℕ) : a n = ↑(∑ x : Fin (n+1),∑ y,∑ z,W 4 x y z) := by
  have split {k : ℕ} (f : (Fin (k+1) → Fin (n+1)) → ℕ) :
      ∑ x,f x=∑ i,∑ w,f (Fin.cons i w) := by
    rw [← (Fin.consEquiv (fun _ => Fin (n+1))).sum_comp,Fintype.sum_prod_type]
    rfl
  have test (w : Fin 7 → Fin (n+1)) : good w=true ↔
      (w 0).val+(w 1).val+(w 2).val+(w 3).val ≤ 2*n ∧
      (w 1).val+(w 2).val+(w 3).val+(w 4).val ≤ 2*n ∧
      (w 2).val+(w 3).val+(w 4).val+(w 5).val ≤ 2*n ∧
      (w 3).val+(w 4).val+(w 5).val+(w 6).val ≤ 2*n := by
    simp only [good,decide_eq_true_eq,Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff]
    norm_num [sum_range_succ,OMA.S_oeis_a241967.get]
    simp only [show (⟨2,by omega⟩:Fin 7)=2 by rfl,
      show (⟨3,by omega⟩:Fin 7)=3 by rfl,
      show (⟨4,by omega⟩:Fin 7)=4 by rfl,
      show (⟨5,by omega⟩:Fin 7)=5 by rfl,
      show (⟨6,by omega⟩:Fin 7)=6 by rfl]
    omega
  rw [a,card_filter]
  simp only [split,Fintype.sum_unique,W,test]
  simp only [ite_and,ite_sum_zero]
  rfl

private lemma recA (n : ℕ) (hn : 9 ≤ n) : (a n : ℚ) =
    8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) +
    56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+9 := ⟨n-9,by omega⟩
  have z : Δ_[1] ^[8] (fun i => a (i+1)) m=0 := by
    have e : (fun i => a (i+1))=∑ q : Q,(fun i => (b q i:ℤ)) := by
      funext i
      rw [Finset.sum_apply,counts]
    rw [e,fwdDiff_iter_finsetSum,Finset.sum_apply]
    exact sum_eq_zero fun q _ => vanish q m
  rw [fwdDiff_iter_eq_sum_shift] at z
  norm_num [sum_range_succ,Nat.choose,smul_eq_mul] at z
  simp (disch:=omega) [Nat.add_sub_assoc]
  qify at z
  linear_combination z

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a241967.main := by
  refine ⟨?_,recA⟩
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n (φ*ofNat(k))=coeff n φ*ofNat(k) := by rw [← map_ofNat C,coeff_mul_C]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (φ*X)=if 1 ≤ n then coeff (n-1) φ else 0 := by
    simpa using coeff_mul_X_pow' φ 1 n
  ring_nf
  ext n
  simp only [map_sub,map_add,e,x,coeff_mul_X_pow',coeff_mk,coeff_X_pow,coeff_X]
  by_cases h : n ≤ 8
  · simp only [countW]
    revert n
    decide +kernel
  simp (disch:=omega) only [if_pos,if_neg]
  linarith only [recA n (by omega)]
