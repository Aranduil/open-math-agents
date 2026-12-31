import OMAStatements.S_oeis_a252823

open OMA.S_oeis_a252823 PowerSeries Finset
private abbrev R := Fin 3 → Fin 4
private abbrev A (n : ℕ) := Fin (n+1) → Fin 3 → ℕ
private abbrev rise (a b : ℕ) := b = a ∨ b = a+1
private abbrev H (r : Fin 3 → ℕ) :=
  ∀ a b : Fin 3, b.val = a.val+1 → rise (r a) (r b)
private abbrev V (r s : Fin 3 → ℕ) := ∀ j, rise (r j) (s j)
private abbrev path {n : ℕ} (x : A n) :=
  (∀ i, H (x i)) ∧ ∀ i : Fin n, V (x i.castSucc) (x i.succ)
private abbrev good {n : ℕ} (x : A n) := x 0 0 = 0 ∧ path x

-- Complement each entry in its distance from the origin. This
-- interchanges flat and rising steps, so the new entries lie in 0..3.
private def flipA {n : ℕ} (x : A n) : A n := fun i j => i.val+j.val-x i j
private lemma bound {n : ℕ} {x : A n} (h : good x) (i j) : x i j ≤ i.val + j.val := by
  induction i using Fin.induction with
  | zero =>
    induction j using Fin.induction with
    | zero => exact le_of_eq h.1
    | succ j ih =>
      have := h.2.1 0 j.castSucc j.succ rfl
      unfold rise at this
      simp at ih ⊢
      omega
  | succ i ih =>
    have := h.2.2 i j
    unfold rise at this
    simp at ih ⊢
    omega

private lemma comp {n : ℕ} {x : A n} (h : good x) : good (flipA x) ∧ flipA (flipA x) = x := by
  refine ⟨⟨by simp [flipA],fun i a b e => ?_,fun i j => ?_⟩,?_⟩
  · have t := h.2.1 i a b e
    unfold rise at t
    unfold rise flipA
    omega
  · have t := h.2.2 i j
    unfold rise at t
    simp only [rise,flipA,Fin.val_castSucc,Fin.val_succ]
    omega
  funext i j
  exact Nat.sub_sub_self (bound h i j)

private lemma spec {n : ℕ} (x : A n) : Cond x ↔ good x ∧ ∀ i j, flipA x i j < 4 := by
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨⟨a 0 0 rfl rfl,c,fun i j => d _ _ j rfl⟩,fun i j => ?_⟩
    have := b i j
    unfold flipA
    omega
  rintro ⟨h,t⟩
  refine ⟨fun i j a b => ?_,fun i j => ?_,h.2.1,fun i k j e => ?_⟩
  · rw [show i=0 from Fin.ext a,show j=0 from Fin.ext b,h.1]
  · have s := t i j
    have := bound h i j
    unfold flipA at s
    omega
  let l : Fin n := ⟨i,by omega⟩
  rw [show k=l.succ from Fin.ext e]
  exact h.2.2 l j

private abbrev liftR (r : R) := fun j => (r j).val
private abbrev U {n : ℕ} (y : Fin (n+1) → R) : A n := fun i => liftR (y i)
private lemma finiteCard (n : ℕ) : a (n+1) =
    (univ.filter fun y : Fin (n+1) → R => good (U y)).card := by
  rw [a,← Set.ncard_coe_finset,coe_filter]
  simp only [mem_univ,true_and]
  symm
  refine Set.ncard_congr (fun y _ => flipA (U y)) (fun y h => ?_) (fun y z h k e => ?_) ?_
  · apply (spec _).mpr
    exact ⟨(comp h).1,by rw [(comp h).2];exact fun i j => (y i j).isLt⟩
  · have w := congrArg flipA e
    rw [(comp h).2,(comp k).2] at w
    exact funext fun i => funext fun j => Fin.ext (congrFun (congrFun w i) j)
  intro x h
  obtain ⟨g,t⟩ := (spec x).mp h
  exact ⟨fun i j => ⟨_,t i j⟩,(comp g).1,(comp g).2⟩

private abbrev pre {n : ℕ} (r : R) (x : Fin n → R) : Fin (n+1) → R := Fin.cons r x
private abbrev nextR (r s : R) := H (liftR r) ∧ V (liftR r) (liftR s)
private def t : ℕ → R → ℤ
  | 0,r => if H (liftR r) then 1 else 0
  | n+1,r => ∑ s ∈ univ.filter (nextR r), t n s

private lemma ways (n : ℕ) (r : R) :
    t n r = ∑ x : Fin n → R, if path (U (pre r x)) then 1 else 0 := by
  induction n generalizing r with
  | zero => simp [t,path,U,pre,Fin.forall_fin_succ]
  | succ n ih =>
    rw [t,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    change _ = ∑ x : Fin n → R, if path (U (pre r (pre s x))) then 1 else 0
    have e (x : Fin n → R) : path (U (pre r (pre s x))) ↔ nextR r s ∧ path (U (pre s x)) := by
      simp only [path,U,pre,nextR,Fin.forall_fin_succ,Fin.castSucc_zero,Fin.castSucc_succ,
        Fin.cons_zero,Fin.cons_succ]
      exact and_and_and_comm
    by_cases h : nextR r s
    · simp only [e,ih,eq_true h,true_and,if_true]
    simp only [e,eq_false h,false_and,if_false,sum_const_zero]

private def T (n : ℕ) := ∑ r ∈ univ.filter (fun r : R => (r 0).val = 0), t n r
private lemma total (n : ℕ) : (a (n+1):ℤ) = T n := by
  rw [finiteCard,card_filter,Nat.cast_sum,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,T,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [ways,ite_sum_zero]
  simp only [good,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_and]
  rfl

-- The tenth difference vanishes even with the initial row fixed.
set_option maxHeartbeats 10000000 in
private lemma recT (k : ℕ) (x : R) :
    t (k+10) x = 10*t (k+9) x - 45*t (k+8) x + 120*t (k+7) x -
      210*t (k+6) x + 252*t (k+5) x - 210*t (k+4) x +
      120*t (k+3) x - 45*t (k+2) x + 10*t (k+1) x - t k x := by
  induction k generalizing x with
  | zero => revert x;decide +kernel
  | succ k ih =>
    have step (i : ℕ) : t i.succ x = ∑ y ∈ univ.filter (nextR x),t i y := by rw [t]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => ih y

set_option maxHeartbeats 10000000 in
private lemma vals : a 1=4 ∧ a 2=18 ∧ a 3=81 ∧ a 4=340 ∧ a 5=1238 ∧ a 6=3891 ∧
    a 7=10761 ∧ a 8=26764 ∧ a 9=60988 ∧ a 10=129236 := by
  have h : T 0=4 ∧ T 1=18 ∧ T 2=81 ∧ T 3=340 ∧ T 4=1238 ∧ T 5=3891 ∧
      T 6=10761 ∧ T 7=26764 ∧ T 8=60988 ∧ T 9=129236 := by decide +kernel
  simp only [← total] at h
  exact_mod_cast h

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a252823.main := by
  have r (k : ℕ) : T (k+10) = 10*T (k+9) - 45*T (k+8) + 120*T (k+7) -
      210*T (k+6) + 252*T (k+5) - 210*T (k+4) + 120*T (k+3) - 45*T (k+2) + 10*T (k+1) - T k := by
    simp only [T,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => recT k x
  simp only [← total] at r
  constructor
  · ring_nf
    ext n
    by_cases h : n ≤ 10
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+11 := ⟨n-11,by omega⟩
    simp (disch := omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have h' := congrArg (Int.cast (R:=ℚ)) (r k)
    push_cast at h'
    linear_combination h'
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+11 := ⟨n-11,by omega⟩
  simpa [Nat.add_sub_assoc] using r k
