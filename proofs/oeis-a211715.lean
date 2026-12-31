import OMAStatements.S_oeis_a211715

-- Problem: A211715: Number of (n+1) X (n+1) -11..11 symmetric matrices with every 2 X 2 subblock having sum zero and two or four distinct values.
-- Upstream: formal-conjectures statements/oeis-a211715.lean:0 (declaration OMA.S_oeis_a211715.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)

open Finset OMA.S_oeis_a211715 PowerSeries
private abbrev I (n : ℕ) := Fin (n+1)
private abbrev Mat (n : ℕ) := I n → I n → ℤ
private def s {n} (i : Fin n) : ℤ := (-1)^i.val
private def H {n} (M : Mat n) (i j : I n) := s i * s j * M i j
private def diagV {n} (M : Mat n) (i : I n) := M i i
private def fillV {n} (d : I n → ℤ) (i j : I n) := s i * s j * ((d i+d j)/2)

private lemma sign {n} (i : Fin n) : s i=1 ∨ s i= -1 := by
  exact neg_one_pow_eq_or _ _

private lemma signFlip {n} (M : Mat n) (i j : I n) (x : ℤ) :
    H M i j = x ↔ M i j=s i*s j*x := by
  rcases sign i with h|h <;> rcases sign j with k|k <;> simp [H,h,k] <;> omega

private lemma diff {n} (M : Mat n) (i j : Fin n) :
    M i.castSucc j.castSucc+M i.succ j.castSucc+M i.castSucc j.succ+M i.succ j.succ=0 ↔
    H M i.castSucc j.castSucc+H M i.succ j.succ =
    H M i.succ j.castSucc+H M i.castSucc j.succ := by
  have nz : s i * s j ≠ 0 := by simp [s]
  rw [← mul_right_inj' nz,mul_zero]
  simp only [H,s,Fin.val_castSucc,Fin.val_succ,pow_succ]
  constructor <;> intro h <;> linear_combination h

private lemma key {n} (M : Mat n) (hs : ∀ i j,M i j=M j i)
    (hb : ∀ i j : Fin n,M i.castSucc j.castSucc + M i.succ j.castSucc +
      M i.castSucc j.succ + M i.succ j.succ=0) :
    ∀ i j,2 * H M i j = diagV M i + diagV M j := by
  have e (i j : I n) : H M i j + H M 0 0 = H M i 0 + H M 0 j := by
    induction i using Fin.induction generalizing j with
    | zero => ring
    | succ i ih =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j hj =>
        linear_combination (diff M i j).mp (hb i j) + ih j.succ + hj - ih j.castSucc
  have sym (i j) : H M i j=H M j i := by unfold H;rw [hs i j];ring
  have d (i) : H M i i = diagV M i := by rcases sign i with h|h <;> simp [H,diagV,h]
  intro i j
  linear_combination e i j + e j i - e i i - e j j + sym i j + d i + d j

private abbrev block (a b c d : ℤ) := ({a,b,c,d} : Finset ℤ).card ∈ ({2,4} : Finset ℕ)
private abbrev test (x y u v : ℤ) := block (x+u) (-(y+u)) (-(x+v)) (y+v)
private lemma rule {n} (M : Mat n) (d : I n → ℤ) (e : ∀ i j,2*H M i j=d i+d j) (i j : Fin n) :
    block (M i.castSucc j.castSucc) (M i.succ j.castSucc) (M i.castSucc j.succ) (M i.succ j.succ) ↔
    test (d i.castSucc) (d i.succ) (d j.castSucc) (d j.succ) := by
  have nz : 2 * (s i * s j) ≠ 0 := by simp [s]
  unfold test block
  rw [← card_image_of_injective _ (mul_right_injective₀ nz)]
  simp only [image_insert,image_singleton,← e,H,s,Fin.val_castSucc,Fin.val_succ,pow_succ]
  ring_nf
private def fam : Finset (Finset ℤ) :=
  {{-11}, {-10}, {-9}, {-8}, {-7}, {-6}, {-5}, {-4}, {-3}, {-2}, {-1}, {1}, {2}, {3}, {4}, {5},
    {6}, {7}, {8}, {9}, {10}, {11}, {1, -3}, {-1, 3}, {2, -6}, {-2, 6}, {3, -9}, {-3, 9}}

private noncomputable abbrev L := Icc (-11:ℤ) 11

-- A change of diagonal value determines the two allowed values for the whole diagonal.
set_option maxHeartbeats 3000000 in
private lemma dataV :
    (∀ x ∈ L,∀ y ∈ L,test x y x y → {x} ∈ fam ∧ {x,y} ∈ fam) ∧
    (∀ S ∈ fam,∀ x ∈ S,∀ y ∈ S,x ≠ y → ∀ u ∈ S,∀ v ∈ L,
      test x y u v → test u v u v → v ∈ S) ∧
    (∀ S ∈ fam,∀ x ∈ S,∀ y ∈ S, (x ∈ L ∧ x%2=y%2) ∧ ∀ u ∈ S,∀ v ∈ S,test x y u v) ∧
    (∀ S ∈ fam,S.card=1 ∨ S.card=2) ∧
    (fam.filter fun S => S.card=1).card=22 ∧ (fam.filter fun S => S.card≠1).card=6 := by
  decide +kernel

private lemma rangeV {n} (hn : 1 ≤ n) (d : I n → ℤ) (h : ∀ i,d i ∈ L)
    (r : ∀ i j : Fin n,test (d i.castSucc) (d i.succ) (d j.castSucc) (d j.succ)) :
    univ.image d ∈ fam := by
  by_cases a : ∃ i : Fin n,d i.castSucc=d 0 ∧ d i.succ≠d 0
  · obtain ⟨i,x,y⟩ := a
    let S : Finset ℤ := {d i.castSucc,d i.succ}
    have u : S ∈ fam := (dataV.1 _ (h _) _ (h _) (r i i)).2
    have t (j : I n) : d j ∈ S := by
      induction j using Fin.induction with
      | zero => rw [← x];simp [S]
      | succ j ih =>
        exact dataV.2.1 S u _ (by simp [S]) _ (by simp [S]) (fun b => y (b.symm.trans x))
          _ ih _ (h _) (r i j) (r j j)
    have e : univ.image d = S := by
      apply Subset.antisymm (image_subset_iff.mpr fun j _ => t j)
      simp [S,insert_subset_iff]
    rwa [e]
  have t (j : I n) : d j=d 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact by_contra fun z => a ⟨j,ih,z⟩
  let i : Fin n := ⟨0,hn⟩
  have e : univ.image d = {d i.castSucc} := by
    ext x
    simp [t,eq_comm]
  rw [e]
  exact (dataV.1 _ (h _) _ (h _) (r i i)).1

private def fiber (n : ℕ) (S : Finset ℤ) :=
  (Fintype.piFinset (fun _ : I n => S)).filter (fun d => univ.image d = S)
private def D (n : ℕ) := fam.biUnion (fiber n)

private lemma inside {n} {d : I n → ℤ} {S : Finset ℤ} :
    d ∈ fiber n S ↔ univ.image d=S := by
  rw [fiber,mem_filter,Fintype.mem_piFinset,and_iff_right_of_imp]
  rintro rfl i
  simp

private lemma memD {n} {d : I n → ℤ} : d ∈ D n ↔ univ.image d ∈ fam := by
  simp [D,inside]

private lemma sizeD (n : ℕ) (S : Finset ℤ) (h : S ∈ fam) :
    (fiber n S).card = if S.card=1 then 1 else 2^(n+1)-2 := by
  let F := Fintype.piFinset (fun _ : I n => S)
  let K := fun x : ℤ => fun _ : I n => x
  have k : S.image K ⊆ F := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Fintype.mem_piFinset.mpr fun _ => hx
  have b (d : I n → ℤ) (hd : d ∈ F) : univ.image d ⊆ S :=
    image_subset_iff.mpr fun _ _ => Fintype.mem_piFinset.mp hd _
  have c (d : I n → ℤ) : 0 < (univ.image d).card :=
    card_pos.mpr ⟨d 0,by simp⟩
  have f : F.card=S.card^(n+1) := Fintype.card_piFinset_const _ _
  rcases dataV.2.2.2.1 _ h with e|e
  · have t : fiber n S=F := filter_true_of_mem fun d hd =>
      eq_of_subset_of_card_le (b d hd) (e.symm ▸ c d)
    rw [t,f,e];simp
  have t : fiber n S = F \ S.image K := by
    ext d
    rw [fiber,mem_filter,mem_sdiff]
    refine and_congr_right fun hd => ⟨?_,?_⟩
    · intro r o
      obtain ⟨x,_,rfl⟩ := mem_image.mp o
      rw [← r] at e
      have z : univ.image (K x)={x} := by ext;simp [K,eq_comm]
      simp [z] at e
    intro g
    apply eq_of_subset_of_card_le (b d hd)
    by_contra! t
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (univ.image d).card=1 by have := c d;omega)
    have v (i : I n) : d i=x := mem_singleton.mp (hx ▸ mem_image_of_mem d (mem_univ i))
    exact g (mem_image.mpr ⟨x,v 0 ▸ Fintype.mem_piFinset.mp hd 0,(funext v).symm⟩)
  rw [t,card_sdiff_of_subset k,f,card_image_of_injective _ (fun x y h => congrFun h 0),e]
  simp

private lemma countD (n : ℕ) : (D n).card = 10 + 3 * 2 ^ (2+n) := by
  rw [D,card_biUnion]
  · rw [sum_congr rfl (sizeD n),sum_ite,sum_const,sum_const]
    have h := dataV.2.2.2.2
    simp [h,pow_add]
    have t : 0 < 2^n := by positivity
    omega
  exact fun _ _ _ _ h => disjoint_left.mpr fun _ a b => h ((inside.mp a).symm.trans (inside.mp b))

private lemma formula (n : ℕ) (hn : 1 ≤ n) : a n = 10 + 3 * 2 ^ (2+n) := by
  rw [← countD,a]
  symm
  refine card_bij (fun d _ => fillV d) ?_ ?_ ?_
  · intro d hd
    have t (i j) := dataV.2.2.1 _ (memD.mp hd) (d i) (by simp) (d j) (by simp)
    have e (i j) : 2*H (fillV d) i j=d i+d j := by
      have b : H (fillV d) i j = (d i+d j)/2 := (signFlip _ _ _ _).mpr rfl
      have := (t i j).1.2
      omega
    simp only [mem_filter,Fintype.mem_piFinset,mem_Icc]
    refine ⟨?_,?_,?_⟩
    · intro i j
      have p := mem_Icc.mp (t i i).1.1
      have q := mem_Icc.mp (t j j).1.1
      rcases sign i with h|h <;> rcases sign j with g|g <;> simp [fillV,h,g] <;> omega
    · intro i j
      unfold fillV
      rw [add_comm (d i),mul_comm (s i)]
    intro i j
    refine ⟨(diff _ i j).mpr ?_,(rule _ _ e i j).mpr
      ((t _ _).2 _ (by simp) _ (by simp))⟩
    linarith only [e i.castSucc j.castSucc,e i.succ j.succ,e i.succ j.castSucc,e i.castSucc j.succ]
  · intro d _ f _ h
    funext i
    have t := congrFun (congrFun h i) i
    rcases sign i with p|p <;> simp [fillV,p] at t <;> omega
  intro M hm
  simp only [mem_filter,Fintype.mem_piFinset] at hm
  obtain ⟨p,q,r⟩ := hm
  have e := key M q (fun i j => (r i j).1)
  refine ⟨diagV M,memD.mpr (rangeV hn _ (fun i => p i i) (fun i j =>
    (rule _ _ e i j).mp (r i j).2)),?_⟩
  funext i j
  symm
  apply (signFlip M i j _).mp
  have := e i j
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a211715.main := by
  refine ⟨formula,?_⟩
  ring_nf
  ext n
  by_cases t : n ≤ 2
  · interval_cases n <;> simp (disch:=omega) [formula,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  simp (disch:=omega) [formula,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
  ring
