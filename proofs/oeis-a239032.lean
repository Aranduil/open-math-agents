import OMAStatements.S_oeis_a239032

open OMA.S_oeis_a239032 Finset PowerSeries

private abbrev R := Fin 5 → Fin 3
private abbrev vert (v : R) := ∀ i, (v i).val ≠ (1 + ∑ j ∈ Iio i, (v j).val) % 3
private abbrev horiz (x v : R) := ∀ i, v i ≠ x i
private def cols := univ.filter vert

-- Of the 243 possible row sums only 30 occur. Apart from the
-- initial zero, the first coordinate is 2.
-- The bit mask records the remaining four coordinates in base three.
private abbrev live (x : R) :=
  x = 0 ∨ x 0 = 2 ∧ (2417568740024349909582305 : ℕ).testBit
    (27*(x 1).val + 9*(x 2).val + 3*(x 3).val + (x 4).val) = true

-- Check the small filtered sets directly.
private instance (priority := high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset

private def states := univ.filter live
private def steps (x : R) := states.filter fun y => horiz x (y-x) ∧ vert (y-x)
private def Q : ℕ → R → ℤ
  | 0,_ => 1
  | n+1,x => ∑ y ∈ steps x, Q n y

set_option maxHeartbeats 12000000 in
private lemma stays : ∀ x ∈ states, ∀ v ∈ cols, horiz x v → live (v+x) := by
  decide +kernel

private lemma pushQ (n : ℕ) (x : R) (h : x ∈ states) :
    Q (n+1) x = ∑ v, if vert v ∧ horiz x v then Q n (v+x) else 0 := by
  rw [Q,← sum_filter]
  refine sum_bij' (fun y _ => y-x) (fun v _ => v+x) ?_ ?_ (by simp) (by simp) (by simp)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.symm⟩
  intro v hv
  have z := (mem_filter.mp hv).2
  apply mem_filter.mpr
  rw [add_sub_cancel_right]
  exact ⟨mem_filter.mpr ⟨mem_univ _,stays x h v (mem_filter.mpr ⟨mem_univ _,z.1⟩) z.2⟩,z.symm⟩

-- Accumulate horizontal sums in Fin 3 while reading the columns.
private abbrev legal {n : ℕ} (x : R) (g : Fin n → R) :=
  ∀ t, vert (g t) ∧ ∀ s, (g t s).val ≠ ((x s).val + ∑ j ∈ Iio t, (g j s).val) % 3

private lemma sumIio {m : ℕ} (j : Fin m) (f : Fin m → ℕ) :
    ∑ i ∈ Iio j, f i = ∑ i, if i < j then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp

private lemma peel {n : ℕ} (x v : R) (g : Fin n → R) :
    legal x (Fin.cons v g : Fin (n+1) → R) ↔ (vert v ∧ horiz x v) ∧ legal (v+x) g := by
  unfold legal
  rw [Fin.forall_fin_succ]
  simp only [sumIio,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.succ_pos,if_true,
    Fin.succ_lt_succ_iff,Fin.not_lt_zero,if_false,sum_const_zero,add_zero,
    Nat.mod_eq_of_lt (Fin.isLt _),Fin.val_ne_iff,horiz,Pi.add_apply,Fin.val_add]
  congr! 5
  all_goals omega

private lemma ways (n : ℕ) (x : R) (h : x ∈ states) :
    Q n x = ∑ g : Fin n → R, if legal x g then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [Q,legal]
  | succ n ih =>
    rw [pushQ n x h,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    change _ = ∑ g : Fin n → R, if legal x (Fin.cons v g : Fin (n+1) → R) then 1 else 0
    by_cases a : vert v ∧ horiz x v
    · have hv := stays x h v (mem_filter.mpr ⟨mem_univ _,a.1⟩) a.2
      rw [if_pos a,ih _ (mem_filter.mpr ⟨mem_univ _,hv⟩)]
      simp only [peel,eq_true a,true_and]
    simp only [peel,eq_false a,false_and,if_false,sum_const_zero]

private lemma initial : (0 : R) ∈ states := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
private lemma total (n : ℕ) : (a n : ℤ) = Q n 0 := by
  rw [ways n 0 initial,a,card_filter,Nat.cast_sum]
  let E : (Fin 5 → Fin n → Fin 3) ≃ (Fin n → R) :=
    ⟨Function.swap,Function.swap,fun _ => rfl,fun _ => rfl⟩
  refine Fintype.sum_equiv E _ _ fun f => ?_
  have e : good f ↔ legal 0 (E f) := by
    unfold good legal vert
    rw [forall_comm]
    simp only [Pi.zero_apply,Fin.val_zero,zero_add,← forall_and]
    exact forall_congr' fun _ => forall_congr' fun _ => and_comm
  simp only [e]
  split <;> simp_all

-- The seventh difference vanishes simultaneously at all reachable states.
-- Advancing a column preserves this identity by linearity.
set_option maxHeartbeats 18000000 in
private lemma recQ (k : ℕ) (x : R) (h : x ∈ states) :
    Q (k+9) x = 7*Q (k+8) x - 21*Q (k+7) x + 35*Q (k+6) x -
      35*Q (k+5) x + 21*Q (k+4) x - 7*Q (k+3) x + Q (k+2) x := by
  induction k generalizing x with
  | zero =>
    revert x
    decide +kernel
  | succ k ih =>
    have step (i : ℕ) : Q i.succ x = ∑ y ∈ steps x, Q i y := by rw [Q]
    simp only [Nat.succ_add,step,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun y hy => ih y (mem_filter.mp hy).1

set_option maxHeartbeats 12000000 in
private lemma vals : Q 1 0=4 ∧ Q 2 0=16 ∧ Q 3 0=54 ∧ Q 4 0=149 ∧
    Q 5 0=354 ∧ Q 6 0=757 ∧ Q 7 0=1495 ∧ Q 8 0=2773 := by
  decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239032.main := by
  constructor
  · have t (n : ℕ) : (a n : ℚ) = (Q n 0 : ℚ) := by rw [← total]; simp
    ring_nf
    ext n
    by_cases h : n ≤ 8
    · interval_cases n <;> simp [t,vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
    simp (disch := omega) [t,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have r := congrArg (Int.cast (R:=ℚ)) (recQ k 0 initial)
    push_cast at r
    linear_combination r
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+9 := ⟨n-9,by omega⟩
  simp (disch := omega) only [total,Nat.add_sub_assoc]
  exact recQ k 0 initial
