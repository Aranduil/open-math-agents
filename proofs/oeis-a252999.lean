import OMAStatements.S_oeis_a252999

-- Credit: @yongukpark

open OMA.S_oeis_a252999 Finset PowerSeries
private abbrev R := Fin 3 → Fin 6
private abbrev ok (p : R) := 2 ≤ (p 0).val ∧
  ∀ j k : Fin 3,k.val=j.val+1 → step01 (p k) (p j)
private abbrev fits (p q : R) := (∀ j,step01 (p j) (q j)) ∧
  ∀ j k : Fin 3,k.val=j.val+1 → step01 (p j) (q k)
private instance (u v : ℕ) : Decidable (step01 u v) := by unfold step01;infer_instance

private abbrev traceV {n} (y : Fin (n+1) → R) :=
  (∀ i,ok (y i)) ∧ (∀ i k,k.val=i.val+1 → fits (y i) (y k)) ∧
    (y (Fin.last n) 2).val=5
private abbrev pathV {n} (y : Fin (n+1) → R) := (y 0 0).val=2 ∧ traceV y
private def B (n) := univ.filter fun y : Fin (n+1) → R => pathV y

-- Offsets are measured from i+2, a uniform upper bound for row i.
private def decode {n} (y : Fin (n+1) → R) (i : Fin (n+1)) (j : Fin 3) :=
  i.val+2-(y i j).val

private lemma below {n} (y : Fin (n+1) → R) (h : pathV y) (i) (j) :
    (y i j).val ≤ i.val+2 := by
  have e : (y i 0).val ≤ i.val+2 := by
    induction i using Fin.induction with
    | zero => rw [h.1];rfl
    | succ i ih =>
      have := (h.2.2.1 i.castSucc i.succ rfl).1 0
      unfold step01 at this
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ]
      omega
  have a := (h.2.1 i).2 0 1 rfl
  have b := (h.2.1 i).2 1 2 rfl
  unfold step01 at a b
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

private lemma soundV {n} (y : Fin (n+1) → R) (h : pathV y) :
    good (n+1) (decode y) := by
  have e (i j) : decode y i j+(y i j).val=i.val+2 := Nat.sub_add_cancel (below y h i j)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j u v
    rw [Fin.val_eq_zero_iff.mp u,Fin.val_eq_zero_iff.mp v]
    simp [decode,h.1]
  · intro i j u v
    have a : i=Fin.last n := by ext;simp;omega
    have b : j=2 := by omega
    subst i j
    have := e (Fin.last n) 2
    have := h.2.2.2
    omega
  · intro i j
    have := e i j
    omega
  · intro i j k u
    have t := (h.2.1 i).2 j k u
    have := e i j
    have := e i k
    unfold step01 at *
    omega
  · intro i k j u
    have t := (h.2.2.1 i k u).1 j
    have := e i j
    have := e k j
    unfold step01 at *
    omega
  intro i k j l u v
  have t := (h.2.2.1 i k u).2 j l v
  have := e i j
  have := e k l
  unfold step01 at *
  omega

private lemma countV (n : ℕ) : a (n+1)=(B n).card := by
  rw [a,← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun y _ => decode y) (fun y h => soundV _ (mem_filter.mp h).2) ?_ ?_
  · intro y z hy hz e
    funext i j
    have t := congrFun (congrFun e i) j
    have u := below y (mem_filter.mp hy).2 i j
    have v := below z (mem_filter.mp hz).2 i j
    unfold decode at t
    omega
  intro x hx
  change good (n+1) x at hx
  obtain ⟨h0,ht,hb,hh,hv,hd⟩ := hx
  have z (i : Fin (n+1)) : x i 0 ≤ i.val := by
    induction i using Fin.induction with
    | zero => rw [h0 _ _ rfl rfl];rfl
    | succ i ih =>
      have := hv i.castSucc i.succ 0 rfl
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ]
      unfold step01 at this
      omega
  let y (i : Fin (n+1)) (j : Fin 3) : Fin 6 := ⟨i.val+2-x i j, by have := hb i j;omega⟩
  have e (i j) : x i j+(y i j).val=i.val+2 := by
    have u := hh i 0 1 rfl
    have v := hh i 1 2 rfl
    have := z i
    unfold step01 at *
    simp only [y]
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩,?_⟩
  · simp [y,h0 0 0 rfl rfl]
  · intro i
    refine ⟨by have := z i;have := e i 0;omega,?_⟩
    intro j k u
    have t := hh i j k u
    have := e i j
    have := e i k
    unfold step01 at *
    omega
  · intro i k u
    constructor
    · intro j
      have t := hv i k j u
      have := e i j
      have := e k j
      unfold step01 at *
      omega
    intro j l v
    have t := hd i k j l u v
    have := e i j
    have := e k l
    unfold step01 at *
    omega
  · have t := ht (Fin.last n) 2 rfl rfl
    have := e (Fin.last n) 2
    omega
  funext i j
  dsimp only [decode]
  have := e i j
  omega

private def W : ℕ → R → ℕ
  | 0,p => if ok p ∧ (p 2).val=5 then 1 else 0
  | n+1,p => if ok p then ∑ q ∈ univ.filter (fits p),W n q else 0
private def T (n) := ∑ p ∈ univ.filter (fun p : R => (p 0).val=2), W n p

private lemma consV {n} (p q : R) (x : Fin n → R) :
    traceV (Fin.cons p (Fin.cons q x)) ↔ (ok p ∧ fits p q) ∧ traceV (Fin.cons q x) := by
  simp only [traceV,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,
    Fin.cons_succ,Nat.add_right_cancel_iff,Nat.zero_ne_add_one,false_implies,← Fin.succ_last]
  grind

private lemma ways (n) (p : R) :
    W n p=∑ x : Fin n → R,if traceV (Fin.cons p x) then 1 else 0 := by
  induction n generalizing p with
  | zero =>
    rw [W,Fintype.sum_unique]
    simp [traceV,Fin.forall_fin_succ]
  | succ n ih =>
    rw [W,sum_filter,ite_sum_zero,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    change _ = ∑ x : Fin n → R, if traceV (Fin.cons p (Fin.cons q x)) then 1 else 0
    simp only [ih,ite_sum_zero,consV,ite_and]

private lemma total (n) : a (n+1) = T n := by
  rw [countV,B,card_filter,T,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,ways,ite_sum_zero,pathV,Fin.cons_zero,ite_and]

private instance (priority:=high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s,P p) := Finset.decidableDforallFinset

private lemma recW (n) (p : R) (hp : p ∈ univ) :
    W (n+8) p + 6*W (n+6) p + W (n+4) p = 4*W (n+7) p + 4*W (n+5) p := by
  induction n generalizing p with
  | zero =>
    revert p
    decide +kernel
  | succ n ih =>
    have r (k : ℕ) : W k.succ p = if ok p then ∑ q ∈ univ.filter (fits p),W k q else 0 :=
      by rw [W]
    simp only [Nat.succ_add,r]
    split
    · simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun q _ => ih _ (mem_univ _)
    simp

private lemma recA (n) : a (n+9) + 6*a (n+7) + a (n+5) = 4*a (n+8) + 4*a (n+6) := by
  simp only [total,T,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ => recW n p (mem_univ _)

private lemma vals : a 1=0 ∧ a 2=0 ∧ a 3=0 ∧ a 4=1 ∧ a 5=34 ∧ a 6=279 ∧ a 7=1028 ∧ a 8=2601 := by
  simp only [total]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a252999.main := by
  have e (k) := congrArg (Nat.cast (R:=ℤ)) (recA k)
  push_cast at e
  constructor
  · ring_nf
    ext n
    simp only [map_sub,map_add,← map_ofNat C,coeff_mul_C,coeff_X_pow,coeff_mul_X_pow',coeff_mk]
    by_cases h : n ≤ 8
    · interval_cases n <;> norm_num [vals]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    simp (disch:=omega) [Nat.add_sub_assoc]
    linear_combination e k
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
  simp [Nat.add_sub_assoc]
  linear_combination e k
